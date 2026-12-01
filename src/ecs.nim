import std/[tables, macros, strutils, algorithm, sequtils, hashes, macrocache, sets]
import std/typetraits
export tables.hasKey, tables.`[]`

template ecsStatic*() {.pragma.}

type
  TypeId* = distinct int
    ## stable hash of the component type name; 0 is reserved for EntityId

  Archetype* {.shallow.} = seq[TypeId]
    ## a set of types

  EntityRecord* = object
    archetype*: Archetype
    index*: int32    ## position of entity components in archetype component arrays
    generation*: int32  ## current generation; matches EntityId.generation while alive

  EntityId* = distinct int64
    ## packed (index: int32, generation: int16) handle to an entity

  ComponentRecord* = object
    data*: pointer     ## raw element buffer; cap*elementSize bytes allocated
    len*: int          ## element count
    cap*: int          ## allocated capacity in elements (1 for {.ecsStatic.} components)
    elementSize*: int  ## sizeof(T)
    typ*: TypeId
    baseTyp*: TypeId   ## 0 for normal components; base typeid(T) for {.ecsStatic.} components
    trace*: proc(rec: ptr ComponentRecord, env: pointer) {.nimcall.}
    destroy*: proc(rec: ptr ComponentRecord) {.nimcall.}
    remove*: proc(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.}
    moveOut*: proc(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.}
    copy*: proc(rec: ptr ComponentRecord, srcIdx: int, dst: ptr ComponentRecord) {.nimcall.}

  ArchetypeRecord* = object
    components*: seq[ComponentRecord]
    tombstoneCount*: int
    # todo: optimize for zero-sized components (flags)

  ComponentsQueries* = seq[ComponentsQuery]
  ComponentsQuery* = seq[ptr ComponentRecord]
    ## len is same as count of types in archetype, order is based on component type ids.

  World* = ref object
    entities*: seq[EntityRecord]
    archetypes*: Table[Archetype, ArchetypeRecord]
    systems*: Table[int, seq[pointer]]
    freeList*: seq[int]
    iterDepth*: int


  SystemDef*[Run] = object
    name*: string
    before*: seq[string]
    after*: seq[string]
    run*: Run



var typeIds* {.compileTime.}: seq[string]
var typeIdSignatureHashes {.compileTime.}: seq[string]
var typeIdValues {.compileTime.}: seq[int]


# =====================
# --- macros utils ----
# =====================

proc getRuntimeTypeInst(typ: NimNode): NimNode =
  result = typ.getTypeInst
  while true:
    if result.kind == nnkBracketExpr and result[0].kind in {nnkIdent, nnkSym} and result[0].strVal.eqIdent("typedesc"):
      result = result[1]
    if result.kind == nnkVarTy and result.len == 1:
      result = result[0]
    else:
      break


proc isTypeDescNode(x: NimNode): bool =
  let ti = x.getTypeInst
  ti.kind == nnkBracketExpr and ti.len >= 2 and
    ti[0].kind in {nnkIdent, nnkSym} and ti[0].strVal.eqIdent("typedesc")


proc isEcsStaticType(typNode: NimNode): bool =
  var sym = typNode
  if sym.kind == nnkBracketExpr and sym.len > 0:
    sym = sym[0]
  if sym.kind != nnkSym:
    return false
  let impl = sym.getImpl
  if impl.kind == nnkTypeDef and impl[0].kind == nnkPragmaExpr:
    let pragmas = impl[0][1]
    for p in pragmas:
      if p.kind in {nnkSym, nnkIdent} and p.strVal.eqIdent("ecsStatic"):
        return true
      elif p.kind == nnkDotExpr and p.len == 2 and
           p[1].kind in {nnkSym, nnkIdent} and p[1].strVal.eqIdent("ecsStatic"):
        return true
  false


proc isEcsStaticValue(x: NimNode): bool =
  not isTypeDescNode(x) and isEcsStaticType(x.getRuntimeTypeInst)


proc eqIdent(x: NimNode, idents: varargs[string]): bool =
  result = false
  for ident in idents:
    if macros.eqIdent(x, ident):
      return true


macro quoteWithoutLineInfo(body: untyped): NimNode =
  proc aux(body: NimNode): NimNode =
    if body.kind == nnkAccQuoted and body.len == 1:
      result = body[0]
    elif body.kind == nnkNilLit:
      result = newCall(bindSym("newNilLit"))
    elif body.kind in nnkLiterals:
      result = newCall(bindSym("newLit"), body)
    elif body.kind == nnkEmpty:
      result = newCall(bindSym("newEmptyNode"))
    elif body.kind == nnkIdent:
      result = nnkWhenStmt.newTree(
        nnkElifBranch.newTree(
          nnkCall.newTree(
            newIdentNode("compiles"),
            newCall(bindSym("bindSym"), newLit(body.strVal))
          ),
          newCall(bindSym("bindSym"), newLit(body.strVal))
        ),
        nnkElse.newTree(
          newCall(bindSym("ident"), newLit(body.strVal))
        )
      )
    else:
      result = newCall(bindSym("newTree"), newLit(body.kind))
      for x in body:
        result.add aux(x)
  result = aux(body)



# ===============
# --- typeid ----
# ===============

proc simpleHash(s: string): int =
  ## simple deterministic FNV-1a hash.
  var h = 0xcbf29ce484222325'u64
  for c in s:
    h = (h xor uint64(uint8(c))) * 0x100000001b3'u64
  int(h and 0x3FFFFFFFFFFFFFFF'u64) + 1


proc typeidFromSym(typSym: NimNode): int =
  let typ = typSym.getRuntimeTypeInst
  let typHash = if typ.kind == nnkSym: typ.signatureHash else: "0"
  let typename = typ.repr

  let i = typeIds.find(typename)
  if i == -1:
    typeIds.add typename
    typeIdSignatureHashes.add typHash
    if typename == "EntityId":
      typeIdValues.add 0
    else:
      typeIdValues.add simpleHash(typename)
    typeIdValues[^1]
  else:
    if typeIdSignatureHashes[i] == "":
      typeIdSignatureHashes[i] = typHash
    elif typeIdSignatureHashes[i] != typHash:
      error("Unable to register diffirent types with same name: " & typ.repr, typSym)
    typeIdValues[i]

proc mixStaticHash(baseTid: TypeId, valHash: Hash): TypeId {.inline.} =
  ## produces a deterministic positive TypeId in [0x4000000000000001 .. 0x7FFFFFFFFFFFFFFF],
  ## strictly disjoint from EntityId (0) and all normal type hashes ([1 .. 0x4000000000000000]).
  var h = (uint64(baseTid.int) * 0x9e3779b97f4a7c15'u64) xor (uint64(valHash) + 0x517cc1b727220a95'u64)
  h = (h xor (h shr 30)) * 0xbf58476d1ce4e5b9'u64
  h = (h xor (h shr 27)) * 0x94d049bb133111eb'u64
  h = h xor (h shr 31)
  TypeId(int((h and 0x3FFFFFFFFFFFFFFE'u64) or 0x4000000000000001'u64))

proc ecsStaticHash*[T](x: T): Hash {.inline.} =
  mixin hash
  when compiles(hash(x)):
    hash(x)
  elif T is distinct:
    ecsStaticHash(distinctBase(x))
  elif T is ref:
    hash(cast[pointer](x))
  else:
    {.error: "ecsStatic type `" & $T & "` must support `hash`".}

proc ecsStaticTypeIdImpl*[T](baseTid: TypeId, val: T): TypeId {.inline.} =
  mixStaticHash(baseTid, ecsStaticHash(val))


macro typeid*(x: typed): TypeId =
  if isTypeDescNode(x):
    newCall(bindSym("TypeId"), newLit(typeidFromSym(x)))
  elif isEcsStaticValue(x):
    let baseTid = newCall(bindSym("TypeId"), newLit(typeidFromSym(x)))
    newCall(bindSym("ecsStaticTypeIdImpl"), baseTid, x)
  else:
    error("typeid expects a type or an {.ecsStatic.} value, got " & x.repr, x)


proc `==`*(a, b: TypeId): bool {.borrow.}

proc `$`*(x: TypeId): string =
  for i in 0..<typeIdValues.len:
    if typeIdValues[i] == x.int:
      return typeIds[i]
  "TypeId(" & $x.int & ")"


proc contains*(subarh, arh: Archetype): bool =
  subarh.allIt(it in arh)


const entityId_typeid {.used.} = typeid(EntityId)



proc archetypeFromSym(typs: openArray[NimNode]): Archetype =
  for typ in typs:
    result.add TypeId(typeidFromSym(typ))
  result = result.sortedByIt(it.int).deduplicate(isSorted = true)


proc buildRuntimeArchetype*(tids: openArray[TypeId]): Archetype =
  result = @tids
  result.sort(proc(a, b: TypeId): int = cmp(a.int, b.int))
  result = result.deduplicate(isSorted = true)


proc newLit(x: TypeId): NimNode =
  newCall(bindSym("TypeId"), newLit(x.int))

macro archetype*(typs: varargs[typed]): Archetype =
  var hasRuntime = false
  for typ in typs:
    if isTypeDescNode(typ):
      if isEcsStaticType(typ.getRuntimeTypeInst):
        error("cannot use bare {.ecsStatic.} type `" & typ.getRuntimeTypeInst.repr & "` in archetype; pass a value", typ)
    elif isEcsStaticValue(typ):
      hasRuntime = true
    else:
      error("archetype expects types or {.ecsStatic.} values, got " & typ.repr, typ)

  if not hasRuntime:
    newLit(archetypeFromSym(typs[0..^1]))
  else:
    var arr = nnkBracket.newTree()
    for typ in typs:
      if isEcsStaticValue(typ):
        let baseTid = newCall(bindSym("TypeId"), newLit(typeidFromSym(typ)))
        arr.add newCall(bindSym("ecsStaticTypeIdImpl"), baseTid, typ)
      else:
        arr.add newCall(bindSym("TypeId"), newLit(typeidFromSym(typ)))
    newCall(bindSym("buildRuntimeArchetype"), arr)



proc `==`*(a, b: EntityId): bool {.borrow.}

const idxMask: int64 = 0xFFFFFFFF

proc entityIndex*(eid: EntityId): int =
  int(eid.int64 and idxMask)

proc entityGeneration*(eid: EntityId): int32 =
  int32((eid.int64 shr 32) and 0xFFFF)

proc makeEntityId*(index: int, generation: int32): EntityId =
  EntityId((int64(generation) shl 32) or int64(index))

const noEntity* = EntityId(-1'i64)

proc isNoEntity*(eid: EntityId): bool =
  eid.int64 == -1

proc isAlive*(w: World, eid: EntityId): bool =
  let i = entityIndex(eid)
  not isNoEntity(eid) and i < w.entities.len and
  w.entities[i].generation == entityGeneration(eid) and
  w.entities[i].archetype.len > 0


proc storeTypeIds*(filename: string) {.compileTime.} =
  ## saves current allocated type ids to a file, so them can be retained later
  writeFile filename, typeIds.join("\n")

proc retainTypeIds*(filename: string) {.compileTime.} =
  ## loads type names from a file, can be used to ensure ABI-compatibility.
  ## TypeIds are hash-based and stable across compilations on their own,
  ## so this only pre-populates the name registry.
  let newTypeIds = readFile(filename).splitLines
  for name in newTypeIds:
    if typeIds.find(name) == -1:
      typeIds.add name
      typeIdSignatureHashes.add ""  # unknown yet
      if name == "EntityId":
        typeIdValues.add 0
      else:
        typeIdValues.add simpleHash(name)



# ==========================
# --- Queries (forEach) ----
# ==========================

proc componentOrderRemap(typs: seq[int]): seq[int] =
  let ordered = typs.deduplicate.sorted
  for x in typs:
    result.add ordered.find(x)



proc `=trace`(x: var ComponentRecord, env: pointer) =
  if x.trace != nil: x.trace(x.addr, env)

proc `=destroy`(x: ComponentRecord) {.raises: [Exception].} =
  if x.destroy != nil:
    x.destroy(x.addr)
  elif x.data != nil:
    dealloc(x.data)

proc `=copy`(dst: var ComponentRecord, src: ComponentRecord) =
  if dst.addr == src.addr: return
  if dst.data != nil:
    `=destroy`(dst)
  dst.elementSize = src.elementSize
  dst.typ = src.typ
  dst.baseTyp = src.baseTyp
  dst.trace = src.trace; dst.destroy = src.destroy
  dst.remove = src.remove; dst.moveOut = src.moveOut
  dst.copy = src.copy
  dst.data = nil; dst.len = 0; dst.cap = 0
  if src.baseTyp != TypeId(0):
    if src.cap > 0:
      assert src.trace == nil, "=copy of non-trivially copyable ComponentRecord not supported"
      dst.data = alloc0(max(src.elementSize, 1))
      if src.elementSize > 0:
        copyMem(dst.data, src.data, src.elementSize)
      dst.len = src.len; dst.cap = 1
  elif src.len > 0:
    assert src.trace == nil, "=copy of non-trivially copyable ComponentRecord not supported"
    dst.data = alloc(src.len * src.elementSize)
    copyMem(dst.data, src.data, src.len * src.elementSize)
    dst.len = src.len; dst.cap = src.len


proc componentQueryAll*(w: World, tc: Archetype): ComponentsQueries =
  for k, v in w.archetypes.mpairs:
    if tc in k:
      var query: ComponentsQuery
      for comp in v.components.mitems:
        if comp.typ in tc:
          query.add comp.addr
      result.add query


proc componentQueryAllWithOptional*(w: World, cond: proc(arh: Archetype): bool, tc: Archetype): ComponentsQueries =
  for k, v in w.archetypes.mpairs:
    if cond(k):
      var query: ComponentsQuery
      for typ in tc:
        block find:
          for comp in v.components.mitems:
            if comp.typ == typ:
              query.add comp.addr
              break find
          # else
          query.add nil
      result.add query


proc queryHas_impl(q: ComponentsQuery, qarh: static Archetype, tid: static TypeId): bool =
  const i = qarh.find(tid)
  return i != -1 and q[i] != nil

proc queryHas_rt*(q: ComponentsQuery, qarh: Archetype, tid: TypeId): bool {.inline.} =
  let i = qarh.find(tid)
  return i != -1 and q[i] != nil

proc queryThe_impl[T](q: ComponentsQuery, qarh: static Archetype, tid: static TypeId, entIdx: int): var T =
  const i = qarh.find(tid)
  return cast[ptr UncheckedArray[T]](q[i][].data)[][entIdx]

proc queryColumnData*(q: ComponentsQuery, qarh: Archetype, tid: TypeId): pointer {.inline.} =
  let i = qarh.find(tid)
  assert i != -1 and q[i] != nil, "component not found in query"
  q[i][].data


macro queryHasDispatch*(q: ComponentsQuery, qarh: Archetype, isStaticArh: static bool, x: typed): bool =
  if isTypeDescNode(x):
    let rt = x.getRuntimeTypeInst
    if isEcsStaticType(rt):
      error("cannot use bare {.ecsStatic.} type `" & rt.repr & "` in `has`; pass a value", x)
    let tid = newCall(bindSym("TypeId"), newLit(typeidFromSym(x)))
    if isStaticArh:
      newCall(bindSym("queryHas_rt"), q, qarh, tid)
    else:
      newCall(bindSym("queryHas_impl"), q, qarh, tid)
  elif isEcsStaticValue(x):
    let baseTid = newCall(bindSym("TypeId"), newLit(typeidFromSym(x)))
    let tid = newCall(bindSym("ecsStaticTypeIdImpl"), baseTid, x)
    newCall(bindSym("queryHas_rt"), q, qarh, tid)
  else:
    error("`has` expects a component type or `{.ecsStatic.}` value, got " & x.repr, x)


macro queryTheDispatch*(q: ComponentsQuery, qarh: Archetype, isStaticArh: static bool, entIdx: int, x: typed): untyped =
  if isTypeDescNode(x):
    let rt = x.getRuntimeTypeInst
    if isEcsStaticType(rt):
      error("cannot use bare {.ecsStatic.} type `" & rt.repr & "` in `the`; pass a value", x)
    let tid = newCall(bindSym("TypeId"), newLit(typeidFromSym(x)))
    if isStaticArh:
      quote do:
        cast[ptr UncheckedArray[`rt`]](queryColumnData(`q`, `qarh`, `tid`))[][`entIdx`]
    else:
      quote do:
        queryThe_impl[`rt`](`q`, `qarh`, `tid`, `entIdx`)
  elif isEcsStaticValue(x):
    let rt = x.getRuntimeTypeInst
    let baseTid = newCall(bindSym("TypeId"), newLit(typeidFromSym(x)))
    let tid = newCall(bindSym("ecsStaticTypeIdImpl"), baseTid, x)
    let tmp = genSym(nskLet, "staticVal")
    quote do:
      (block:
        let `tmp`: `rt` = cast[ptr UncheckedArray[`rt`]](queryColumnData(`q`, `qarh`, `tid`))[][0]
        `tmp`)
  else:
    error("`the` expects a component type or `{.ecsStatic.}` value, got " & x.repr, x)


proc queryItemCount(q: ComponentsQuery): int =
  for arr in q:
    if arr != nil:
      return arr[].len


proc collectQueryLeaves(n: NimNode, leaves: var seq[NimNode]) {.compileTime.} =
  if (
    n.kind == nnkInfix and n.len == 3 and n[0].kind in {nnkIdent, nnkSym} and
    n[0].eqIdent("or", "|", "and", "&", "xor")
  ):
    collectQueryLeaves(n[1], leaves)
    collectQueryLeaves(n[2], leaves)
  elif n.kind in {nnkTupleConstr, nnkPar, nnkStmtList}:
    for x in n:
      collectQueryLeaves(x, leaves)
  elif n.kind == nnkExprColonExpr and n.len == 2 and n[0].kind == nnkIdent:
    var queryPart = n[1]
    if queryPart.kind == nnkInfix and queryPart.len == 3 and queryPart[0].eqIdent("||"):
      queryPart = queryPart[1]
    collectQueryLeaves(queryPart, leaves)
  elif n.kind in {nnkCommand, nnkCall, nnkBracketExpr, nnkPrefix} and n.len == 2 and n[0].eqIdent("opt", "?"):
    collectQueryLeaves(n[1], leaves)
  elif n.kind in {nnkCommand, nnkCall, nnkBracketExpr, nnkPrefix} and n.len == 2 and n[0].eqIdent("not", "!"):
    collectQueryLeaves(n[1], leaves)
  else:
    if n.kind == nnkVarTy and n.len == 1:
      leaves.add n[0]
    else:
      leaves.add n


type
  QueryLeafInfo = object
    rt: NimNode
    tidExpr: NimNode
    isStatic: bool
    isVar: bool

  PendingQueryBinding = object
    name: string
    nameN: NimNode
    node: NimNode
    orLeaves: seq[QueryLeafInfo]
    hasDefaultValue: bool
    defaultValue: NimNode


macro forEachTyped*(w: World, query: untyped, body: untyped, leaves: varargs[typed]) =
  result = newStmtList()

  var staticPrelude = newStmtList()
  var outCond = newEmptyNode()
  var outArchetypeLeaves: seq[QueryLeafInfo]
  var pendingBindings: seq[PendingQueryBinding]
  var seenBindNames: HashSet[string]
  var leafCursor = 0

  let arh = ident("arh")
  let cqueries = nskLet.gensym("queries")
  let cquery = nskForVar.gensym("query")
  let idx = genSym(nskLet, "idx")
  let outerIdx = genSym(nskVar, "outerIdx")

  proc trQuery(
    n: NimNode,
    outCond: var NimNode,
    visitedLeaves: var seq[QueryLeafInfo],
    flag_opt: bool,
    flag_not: bool,
  ) =
    # (...) or (...)
    # (...) and (...)
    # (...) xor (...)
    if (
      n.kind == nnkInfix and n.len == 3 and n[0].kind in {nnkIdent, nnkSym} and
      n[0].eqIdent("or", "|", "and", "&", "xor")
    ):
      var lhsCond = newEmptyNode()
      var rhsCond = newEmptyNode()
      trQuery(n[1], lhsCond, visitedLeaves, flag_opt, flag_not)
      trQuery(n[2], rhsCond, visitedLeaves, flag_opt, flag_not)

      if lhsCond.kind == nnkEmpty:
        outCond = rhsCond
      elif rhsCond.kind == nnkEmpty:
        outCond = lhsCond
      elif n[0].eqIdent("or", "|"):
        outCond = nnkInfix.newTree(bindSym("or"), lhsCond, rhsCond)
      elif n[0].eqIdent("and", "&"):
        outCond = nnkInfix.newTree(bindSym("and"), lhsCond, rhsCond)
      elif n[0].eqIdent("xor"):
        outCond = nnkInfix.newTree(bindSym("xor"), lhsCond, rhsCond)
      else:
        error("forgot to add handling for this operator", n[0])

    # (Component1, x: Component2, (...), ...)
    elif n.kind in {nnkTupleConstr, nnkPar, nnkStmtList}:
      for x in n:
        var cond = newEmptyNode()
        trQuery(x, cond, visitedLeaves, flag_opt, flag_not)
        if cond.kind != nnkEmpty:
          if outCond.kind == nnkEmpty:
            outCond = cond
          else:
            outCond = nnkInfix.newTree(bindSym("and"), outCond, cond)

    # name: ComponentType
    # name: ComponentType || defaultValue
    elif n.kind == nnkExprColonExpr and n.len == 2 and n[0].kind == nnkIdent:
      var defaultValue = newEmptyNode()
      var queryPart = n[1]
      var hasDefaultValue = false
      if queryPart.kind == nnkInfix and queryPart.len == 3 and queryPart[0].eqIdent("||"):
        hasDefaultValue = true
        queryPart = queryPart[1]
        defaultValue = n[1][2]

      var subLeaves: seq[QueryLeafInfo]
      if hasDefaultValue:
        trQuery(queryPart, outCond, subLeaves, flag_opt = true, flag_not = flag_not)
      else:
        trQuery(queryPart, outCond, subLeaves, flag_opt = flag_opt, flag_not = flag_not)

      for lf in subLeaves:
        visitedLeaves.add lf

      let name = n[0].strVal.nimIdentNormalize
      if name notin seenBindNames:
        seenBindNames.incl name
        pendingBindings.add PendingQueryBinding(
          name: name,
          nameN: n[0],
          node: n,
          orLeaves: subLeaves,
          hasDefaultValue: hasDefaultValue,
          defaultValue: defaultValue,
        )

    # opt Typ
    # ? Typ
    elif n.kind in {nnkCommand, nnkCall, nnkBracketExpr, nnkPrefix} and n.len == 2 and n[0].eqIdent("opt", "?"):
      trQuery(n[1], outCond, visitedLeaves, flag_opt = true, flag_not = flag_not)

    # not Typ
    # ! Typ
    elif n.kind in {nnkCommand, nnkCall, nnkBracketExpr, nnkPrefix} and n.len == 2 and n[0].eqIdent("not", "!"):
      trQuery(n[1], outCond, visitedLeaves, flag_opt = flag_opt, flag_not = not flag_not)

    # ComponentType or {.ecsStatic.} value
    else:
      let isVar = n.kind == nnkVarTy and n.len == 1
      let leaf = leaves[leafCursor]
      inc leafCursor

      let rt = leaf.getRuntimeTypeInst
      var leafInfo: QueryLeafInfo

      if isTypeDescNode(leaf):
        if isEcsStaticType(rt):
          error("cannot query bare {.ecsStatic.} type `" & rt.repr & "`; pass a value or iterate with `world.everyUnique(" & rt.repr & ")`", n)
        leafInfo = QueryLeafInfo(
          rt: rt,
          tidExpr: newCall(bindSym("TypeId"), newLit(typeidFromSym(leaf))),
          isStatic: false,
          isVar: isVar,
        )
      elif isEcsStaticValue(leaf):
        if isVar:
          error("cannot bind `{.ecsStatic.}` component as `var`; use `update` to change it", n)
        let baseTid = newCall(bindSym("TypeId"), newLit(typeidFromSym(leaf)))
        let tidSym = genSym(nskLet, "staticTid")
        staticPrelude.add quote do:
          let `tidSym` = ecsStaticTypeIdImpl(`baseTid`, `leaf`)
        leafInfo = QueryLeafInfo(
          rt: rt,
          tidExpr: tidSym,
          isStatic: true,
          isVar: false,
        )
      else:
        error("expected component type or `{.ecsStatic.}` value in query, got `" & n.repr & "` of type `" & rt.repr & "`", n)

      if not flag_not:
        outArchetypeLeaves.add leafInfo
        visitedLeaves.add leafInfo

      if not flag_opt:
        if flag_not:
          outCond = newCall(bindSym("notin"), leafInfo.tidExpr, arh)
        else:
          outCond = newCall(bindSym("contains"), arh, leafInfo.tidExpr)

  var topVisited: seq[QueryLeafInfo]
  trQuery(query, outCond, topVisited, flag_opt = false, flag_not = false)

  if outCond.kind == nnkEmpty:
    outCond = bindSym("true")

  # Always include EntityId in carh so cquery[0] is always the EntityId array pointer
  var hasEntityId = false
  for lf in outArchetypeLeaves:
    if not lf.isStatic and lf.rt.kind in {nnkSym, nnkIdent} and lf.rt.strVal.eqIdent("EntityId"):
      hasEntityId = true
      break
  if not hasEntityId:
    outArchetypeLeaves.add QueryLeafInfo(
      rt: bindSym("EntityId"),
      tidExpr: newCall(bindSym("TypeId"), newLit(0)),
      isStatic: false,
      isVar: false,
    )

  let hasStaticInArh = outArchetypeLeaves.anyIt(it.isStatic)
  let carh =
    if hasStaticInArh: genSym(nskLet, "arh")
    else: genSym(nskConst, "arh")
  let hasStaticInArhLit = newLit(hasStaticInArh)

  var preLoopStmts = newStmtList()
  var vars = newStmtList()

  proc makeColIdx(lf: QueryLeafInfo): NimNode =
    if hasStaticInArh:
      let colSym = genSym(nskLet, "colIdx")
      let tidExpr = lf.tidExpr
      preLoopStmts.add quote do:
        let `colSym` = find(`carh`, `tidExpr`)
      colSym
    else:
      let tidExpr = lf.tidExpr
      quote do: static(find(`carh`, `tidExpr`))

  proc makeReadExpr(lf: QueryLeafInfo, colIdxExpr: NimNode): NimNode =
    let seqType = lf.rt
    if lf.isStatic:
      quote do: cast[ptr UncheckedArray[`seqType`]](`cquery`[`colIdxExpr`][].data)[][0]
    else:
      quote do: cast[ptr UncheckedArray[`seqType`]](`cquery`[`colIdxExpr`][].data)[][`idx`]

  for b in pendingBindings:
    if b.orLeaves.len == 0:
      error("expected component type", b.node)
    let nameN = b.nameN

    if b.orLeaves.len > 1:
      for lf in b.orLeaves:
        if lf.isVar:
          error("union component bindings do not support `var` components", b.node)
      let firstType = b.orLeaves[0].rt
      var chainExpr =
        if b.hasDefaultValue: b.defaultValue
        else: quote do: default(`firstType`)
      for i in countdown(b.orLeaves.high, 0):
        let lf = b.orLeaves[i]
        let colIdxExpr = makeColIdx(lf)
        let readExpr = makeReadExpr(lf, colIdxExpr)
        let prevChain = chainExpr
        chainExpr = quote do:
          (if `colIdxExpr` != -1 and `cquery`[`colIdxExpr`] != nil:
            block:
              let converted {.used.}: `firstType` = `readExpr`
              converted
          else: `prevChain`)
      vars.add quoteWithoutLineInfo do:
        let `nameN`: `firstType` = `chainExpr`
    else:
      let lf = b.orLeaves[0]
      if b.hasDefaultValue and lf.isVar:
        error("defaulted component bindings do not support `var` components", b.node)
      let rt = lf.rt
      let colIdxExpr = makeColIdx(lf)
      let readExpr = makeReadExpr(lf, colIdxExpr)

      if b.hasDefaultValue:
        let defVal = b.defaultValue
        let condExpr = quote do: (`colIdxExpr` != -1 and `cquery`[`colIdxExpr`] != nil)
        vars.add quoteWithoutLineInfo do:
          let `nameN`: `rt` =
            if `condExpr`:
              `readExpr`
            else:
              `defVal`
      elif lf.isStatic:
        let tmp = genSym(nskLet, "staticBind")
        vars.add quote do:
          template `nameN`: `rt` {.used.} =
            (block:
              let `tmp`: `rt` = `readExpr`
              `tmp`)
      else:
        let varType = if lf.isVar: nnkVarTy.newTree(rt) else: rt
        vars.add quote do:
          template `nameN`: `varType` {.used.} = `readExpr`

  let hasTemplate = quote do:
    template has(t: untyped): bool {.used.} = queryHasDispatch(`cquery`, `carh`, `hasStaticInArhLit`, t)
  let theTemplate = quote do:
    template the(t: untyped): auto {.used.} = queryTheDispatch(`cquery`, `carh`, `hasStaticInArhLit`, `idx`, t)

  if staticPrelude.len > 0:
    result.add staticPrelude

  if not hasStaticInArh:
    var symList: seq[NimNode]
    for lf in outArchetypeLeaves:
      symList.add lf.rt
    let tc = newLit(archetypeFromSym(symList))
    result.add quote do:
      const `carh` = `tc`
  else:
    var tidArr = nnkBracket.newTree()
    for lf in outArchetypeLeaves:
      tidArr.add lf.tidExpr
    result.add quote do:
      let `carh` = buildRuntimeArchetype(`tidArr`)

  if preLoopStmts.len > 0:
    result.add preLoopStmts

  result.add quote do:
    let `cqueries` = componentQueryAllWithOptional(
      `w`,
      proc(`arh`: Archetype): bool = `outCond`,
      `carh`
    )

  result.add quote do:
    inc `w`.iterDepth
    try:
      for `cquery` in `cqueries`:
        `hasTemplate`
        `theTemplate`
        var `outerIdx` = 0
        while `outerIdx` < queryItemCount(`cquery`):
          let `idx` = `outerIdx`
          inc `outerIdx`
          if isNoEntity(cast[ptr UncheckedArray[EntityId]](`cquery`[0][].data)[][`idx`]): continue
          `vars`
          block:
            `body`
    finally:
      dec `w`.iterDepth
      if `w`.iterDepth == 0:
        compactAllTombstones(`w`)


macro forEach*(w: World, query: untyped, body: untyped) =
  var leaves: seq[NimNode]
  collectQueryLeaves(query, leaves)
  result = newCall(bindSym("forEachTyped"), w, query, body)
  for leaf in leaves:
    result.add leaf



# ==================================
# --- spawn / respawn / destroy ----
# ==================================

template getOrCreateArchetypeRecord(w: World, archetype: Archetype, orCreate: ArchetypeRecord): ptr ArchetypeRecord =
  if archetype.len != 0:
    let pt = w.archetypes.mgetOrPut(archetype, ArchetypeRecord()).addr
    if pt[].components.len == 0:
      pt[] = orCreate
    pt
  else:
    nil


proc doTraceElem[T](x: var T, env: pointer) {.inline.} =
  `=trace`(x, env)

proc doDestroyElem[T](x: var T) {.inline.} =
  `=destroy`(x)

proc compRecEnsureCap(r: ptr ComponentRecord, newLen: int) =
  if newLen > r.cap:
    let newCap = max(newLen, max(r.cap * 2, 4))
    r.data = realloc0(r.data, r.cap * r.elementSize, newCap * r.elementSize)
    r.cap = newCap

proc genericRemove(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.} =
  let src = rec
  let es = src.elementSize
  if src.baseTyp != TypeId(0):
    if moveTo != nil:
      if moveTo.cap == 0:
        moveTo.data = alloc0(max(es, 1))
        if es > 0: copyMem(moveTo.data, src.data, es)
        moveTo.cap = 1
      moveTo.len += 1
    src.len -= 1
    return
  if moveTo != nil:
    let dst = moveTo
    compRecEnsureCap(dst, dst.len + 1)
    copyMem(cast[pointer](cast[int](dst.data) + dst.len * es),
            cast[pointer](cast[int](src.data) + i * es), es)
    dst.len += 1
  if i != src.len - 1:
    copyMem(cast[pointer](cast[int](src.data) + i * es),
            cast[pointer](cast[int](src.data) + (src.len - 1) * es), es)
  src.len -= 1

proc genericMoveOut(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.} =
  let src = rec
  let es = src.elementSize
  if src.baseTyp != TypeId(0):
    if moveTo != nil:
      if moveTo.cap == 0:
        moveTo.data = alloc0(max(es, 1))
        if es > 0: copyMem(moveTo.data, src.data, es)
        moveTo.cap = 1
      moveTo.len += 1
    return
  if moveTo != nil:
    let dst = moveTo
    compRecEnsureCap(dst, dst.len + 1)
    copyMem(cast[pointer](cast[int](dst.data) + dst.len * es),
            cast[pointer](cast[int](src.data) + i * es), es)
    dst.len += 1

proc callRemove(comp: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.inline.} =
  if comp.remove != nil: comp.remove(comp, i, moveTo)
  else: genericRemove(comp, i, moveTo)

proc callMoveOut(comp: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.inline.} =
  if comp.moveOut != nil: comp.moveOut(comp, i, moveTo)
  else: genericMoveOut(comp, i, moveTo)

proc genericCopy(rec: ptr ComponentRecord, srcIdx: int, dst: ptr ComponentRecord) {.nimcall.} =
  let es = rec.elementSize
  if rec.baseTyp != TypeId(0):
    if dst.cap == 0:
      dst.data = alloc0(max(es, 1))
      if es > 0: copyMem(dst.data, rec.data, es)
      dst.cap = 1
    dst.len += 1
    return
  compRecEnsureCap(dst, dst.len + 1)
  copyMem(cast[pointer](cast[int](dst.data) + dst.len * es),
          cast[pointer](cast[int](rec.data) + srcIdx * es), es)
  dst.len += 1

proc callCopy(comp: ptr ComponentRecord, srcIdx: int, dst: ptr ComponentRecord) {.inline.} =
  if comp.copy != nil: comp.copy(comp, srcIdx, dst)
  else: genericCopy(comp, srcIdx, dst)


proc genComponentRecordObj(typ: NimNode, tid: NimNode, baseTid: int, isStatic: bool): NimNode {.compileTime.} =
  if not isStatic:
    let trivialBranch = nnkObjConstr.newTree(
      bindSym("ComponentRecord"),
      nnkExprColonExpr.newTree(ident("elementSize"), newCall(bindSym("sizeof"), typ)),
      nnkExprColonExpr.newTree(ident("typ"), tid),
    )

    let fullBranch = nnkObjConstr.newTree(
      bindSym("ComponentRecord"),
      nnkExprColonExpr.newTree(ident("elementSize"), newCall(bindSym("sizeof"), typ)),
      nnkExprColonExpr.newTree(ident("typ"), tid),

      # trace*: proc(rec: ptr ComponentRecord, env: pointer) {.nimcall.}
      nnkExprColonExpr.newTree(
        ident("trace"), (quote do:
          proc(rec: ptr ComponentRecord, env: pointer) {.nimcall.} =
            let srcArr = cast[ptr UncheckedArray[`typ`]](rec.data)
            var i = 0
            while i < rec.len:
              doTraceElem(srcArr[][i], env)
              inc i
        )
      ),
      # destroy*: proc(rec: ptr ComponentRecord) {.nimcall.}
      nnkExprColonExpr.newTree(
        ident("destroy"), (quote do:
          proc(rec: ptr ComponentRecord) {.nimcall.} =
            let srcArr = cast[ptr UncheckedArray[`typ`]](rec.data)
            var i = 0
            while i < rec.len:
              doDestroyElem(srcArr[][i])
              inc i
            if rec.data != nil: dealloc(rec.data)
            rec.data = nil; rec.len = 0; rec.cap = 0
        )
      ),
      # remove*: proc(rec: ptr ComponentRecord, i: int, dst: ptr ComponentRecord) {.nimcall.}
      nnkExprColonExpr.newTree(
        ident("remove"), (quote do:
          proc(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.} =
            let srcArr = cast[ptr UncheckedArray[`typ`]](rec.data)
            if moveTo != nil:
              let dst = moveTo
              compRecEnsureCap(dst, dst.len + 1)
              cast[ptr UncheckedArray[`typ`]](dst.data)[][dst.len] = move srcArr[][i]
              dst.len += 1
            if i != rec.len - 1: srcArr[][i] = move srcArr[][rec.len - 1]
            doDestroyElem(srcArr[][rec.len - 1])
            rec.len -= 1
        )
      ),
      # moveOut*: proc(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.}
      nnkExprColonExpr.newTree(
        ident("moveOut"), (quote do:
          proc(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.} =
            let srcArr = cast[ptr UncheckedArray[`typ`]](rec.data)
            if moveTo != nil:
              let dst = moveTo
              compRecEnsureCap(dst, dst.len + 1)
              cast[ptr UncheckedArray[`typ`]](dst.data)[][dst.len] = move srcArr[][i]
              dst.len += 1
        )
      ),
      # copy*: proc(rec: ptr ComponentRecord, i: int, dst: ptr ComponentRecord) {.nimcall.}
      nnkExprColonExpr.newTree(
        ident("copy"), (quote do:
          proc(rec: ptr ComponentRecord, srcIdx: int, dst: ptr ComponentRecord) {.nimcall.} =
            compRecEnsureCap(dst, dst.len + 1)
            cast[ptr UncheckedArray[`typ`]](dst.data)[][dst.len] =
              cast[ptr UncheckedArray[`typ`]](rec.data)[][srcIdx]
            dst.len += 1
        )
      ),
    )

    let trivialCond = newCall(bindSym("supportsCopyMem"), nnkBracketExpr.newTree(ident("typedesc"), typ))
    result = nnkWhenStmt.newTree(
      nnkElifBranch.newTree(trivialCond, trivialBranch),
      nnkElse.newTree(fullBranch)
    )
  else:
    let baseTidNode = newCall(bindSym("TypeId"), newLit(baseTid))
    let trivialBranch = nnkObjConstr.newTree(
      bindSym("ComponentRecord"),
      nnkExprColonExpr.newTree(ident("elementSize"), newCall(bindSym("sizeof"), typ)),
      nnkExprColonExpr.newTree(ident("typ"), tid),
      nnkExprColonExpr.newTree(ident("baseTyp"), baseTidNode),
    )

    let fullBranch = nnkObjConstr.newTree(
      bindSym("ComponentRecord"),
      nnkExprColonExpr.newTree(ident("elementSize"), newCall(bindSym("sizeof"), typ)),
      nnkExprColonExpr.newTree(ident("typ"), tid),
      nnkExprColonExpr.newTree(ident("baseTyp"), baseTidNode),

      nnkExprColonExpr.newTree(
        ident("trace"), (quote do:
          proc(rec: ptr ComponentRecord, env: pointer) {.nimcall.} =
            if rec.cap > 0 and rec.data != nil:
              let srcArr = cast[ptr UncheckedArray[`typ`]](rec.data)
              doTraceElem(srcArr[][0], env)
        )
      ),
      nnkExprColonExpr.newTree(
        ident("destroy"), (quote do:
          proc(rec: ptr ComponentRecord) {.nimcall.} =
            if rec.cap > 0 and rec.data != nil:
              let srcArr = cast[ptr UncheckedArray[`typ`]](rec.data)
              doDestroyElem(srcArr[][0])
            if rec.data != nil: dealloc(rec.data)
            rec.data = nil; rec.len = 0; rec.cap = 0
        )
      ),
      nnkExprColonExpr.newTree(
        ident("remove"), (quote do:
          proc(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.} =
            if moveTo != nil:
              if moveTo.cap == 0:
                moveTo.data = alloc0(max(sizeof(`typ`), 1))
                cast[ptr UncheckedArray[`typ`]](moveTo.data)[][0] =
                  cast[ptr UncheckedArray[`typ`]](rec.data)[][0]
                moveTo.cap = 1
              moveTo.len += 1
            rec.len -= 1
        )
      ),
      nnkExprColonExpr.newTree(
        ident("moveOut"), (quote do:
          proc(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.} =
            if moveTo != nil:
              if moveTo.cap == 0:
                moveTo.data = alloc0(max(sizeof(`typ`), 1))
                cast[ptr UncheckedArray[`typ`]](moveTo.data)[][0] =
                  cast[ptr UncheckedArray[`typ`]](rec.data)[][0]
                moveTo.cap = 1
              moveTo.len += 1
        )
      ),
      nnkExprColonExpr.newTree(
        ident("copy"), (quote do:
          proc(rec: ptr ComponentRecord, srcIdx: int, dst: ptr ComponentRecord) {.nimcall.} =
            if dst.cap == 0:
              dst.data = alloc0(max(sizeof(`typ`), 1))
              cast[ptr UncheckedArray[`typ`]](dst.data)[][0] =
                cast[ptr UncheckedArray[`typ`]](rec.data)[][0]
              dst.cap = 1
            dst.len += 1
        )
      ),
    )

    let trivialCond = newCall(bindSym("supportsCopyMem"), nnkBracketExpr.newTree(ident("typedesc"), typ))
    result = nnkWhenStmt.newTree(
      nnkElifBranch.newTree(trivialCond, trivialBranch),
      nnkElse.newTree(fullBranch)
    )


macro componentRecordConstructorFromSym(x: typed): ComponentRecord =
  let typ = x.getRuntimeTypeInst
  let tid = newCall(bindSym("TypeId"), newLit(typeidFromSym(x)))
  genComponentRecordObj(typ, tid, 0, false)


macro componentRecordFactoryFromSym(x: typed): untyped =
  let typ = x.getRuntimeTypeInst
  let baseTid = typeidFromSym(x)
  let isStatic = isEcsStaticType(typ)
  let tidParam = genSym(nskParam, "tid")
  let body = genComponentRecordObj(typ, tidParam, baseTid, isStatic)
  nnkLambda.newTree(
    newEmptyNode(),
    newEmptyNode(),
    newEmptyNode(),
    nnkFormalParams.newTree(
      bindSym("ComponentRecord"),
      nnkIdentDefs.newTree(tidParam, bindSym("TypeId"), newEmptyNode())
    ),
    nnkPragma.newTree(ident("nimcall")),
    newEmptyNode(),
    body
  )


proc addToRecord*[T](wc: var ComponentRecord, val: T) =
  if wc.baseTyp != TypeId(0):
    if wc.cap == 0:
      wc.data = alloc0(max(sizeof(T), 1))
      cast[ptr UncheckedArray[T]](wc.data)[][0] = val
      wc.cap = 1
    wc.len += 1
  else:
    compRecEnsureCap(wc.addr, wc.len + 1)
    cast[ptr T](cast[int](wc.data) + wc.len * sizeof(T))[] = val
    wc.len += 1


proc archetypeRecordGetter(w: NimNode, components: seq[NimNode]): NimNode =
  ## assumes there are no duplicates in components
  let archetype = archetypeFromSym(components[0..^1])
  let componentsSorted = components.toSeq.sortedByIt(it.typeidFromSym)
  var orCreate = nnkBracket.newTree()
  for x in componentsSorted:
    orCreate.add newCall(bindSym("componentRecordConstructorFromSym"), x.getRuntimeTypeInst)
  
  newCall(
    bindSym("getOrCreateArchetypeRecord"),
    w,
    newCall(bindSym("Archetype"), newLit(archetype)),
    nnkObjConstr.newTree(
      bindSym("ArchetypeRecord"),
      nnkExprColonExpr.newTree(
        ident("components"), nnkPrefix.newTree(ident("@"), orCreate)
      )
    )
  )


proc genAssignComponents(w: NimNode, types: seq[NimNode], values: seq[NimNode], entityId: NimNode, entityComponents: NimNode, res: var NimNode) =
  let orderRemap = componentOrderRemap(types.map(typeidFromSym))
  for i, typ in types:
    let val = values[i]
    res.add nnkCall.newTree(
      nnkDotExpr.newTree(
        nnkBracketExpr.newTree(
          nnkDotExpr.newTree(
            nnkBracketExpr.newTree(
              entityComponents
            ),
            ident("components")
          ),
          newLit(orderRemap[i])
        ),
        bindSym("addToRecord")
      ),
      (
        if typ.kind in {nnkSym, nnkIdent} and typ.strVal.eqIdent("EntityId"):
          entityId
        else:
          val
      )
    )


proc genEntityCtor(entityComponents: NimNode, archetype: Archetype, generationExpr: NimNode): NimNode =
  static: assert typeid(EntityId).int == 0
  assert archetype[0] == typeid(EntityId)

  nnkObjConstr.newTree(
      bindSym("EntityRecord"),
      nnkExprColonExpr.newTree(
        ident("archetype"),
        newCall(bindSym("Archetype"), newLit(archetype))
      ),
      nnkExprColonExpr.newTree(
        ident("index"),
        newCall(bindSym("int32"),
          nnkDotExpr.newTree(
            nnkBracketExpr.newTree(
              nnkDotExpr.newTree(
                nnkBracketExpr.newTree(
                  entityComponents
                ),
                ident("components")
              ),
              newLit(0)
            ),
            ident("len")
          )
        )
      ),
      nnkExprColonExpr.newTree(
        ident("generation"),
        generationExpr
      )
    )


proc allocEntitySlot(w: World): tuple[index: int, generation: int32] =
  if w.freeList.len > 0:
    let idx = w.freeList.pop()
    result = (idx, w.entities[idx].generation)
  else:
    result = (w.entities.len, 1'i32)
    w.entities.setLen(w.entities.len + 1)


type
  RuntimeCompSpec* = object
    tid*: TypeId
    groupId*: int
    origIdx*: int
    factory*: proc(tid: TypeId): ComponentRecord {.nimcall.}

proc resolveRuntimeArchetype*(
  w: World,
  specs: openArray[RuntimeCompSpec],
  outArh: var Archetype,
  outSlots: var seq[int],
): ptr ArchetypeRecord =
  var active: seq[RuntimeCompSpec]
  outSlots = newSeq[int](specs.len)
  for i in 0..<outSlots.len:
    outSlots[i] = -1

  for s in specs:
    var found = -1
    for j in 0..<active.len:
      if active[j].tid == s.tid:
        found = j
        break
    if found != -1:
      if active[found].groupId == s.groupId:
        raise ValueError.newException("component of this type has already been listed")
      else:
        active[found] = s
    else:
      active.add s

  active.sort(proc(a, b: RuntimeCompSpec): int = cmp(a.tid.int, b.tid.int))

  outArh = newSeq[TypeId](active.len)
  for colIdx, s in active:
    outArh[colIdx] = s.tid
    outSlots[s.origIdx] = colIdx

  let pt = w.archetypes.mgetOrPut(outArh, ArchetypeRecord()).addr
  if pt[].components.len == 0:
    pt[].components = newSeq[ComponentRecord](active.len)
    for colIdx, s in active:
      pt[].components[colIdx] = s.factory(s.tid)
  pt


type
  ParsedSpawnItem = object
    typ: NimNode
    val: NimNode
    groupId: int
    isStatic: bool

proc collectSpawnItems(components: openArray[NimNode], scope: NimNode): tuple[items: seq[ParsedSpawnItem], hasStatic: bool] =
  var lastGroupId = 0

  proc pushItem(typNode, valNode: NimNode, groupId: int, items: var seq[ParsedSpawnItem], hasStatic: var bool, scope: NimNode) =
    if typNode.typeidFromSym == typeid(EntityId).int:
      error("unable to add EntityId as a component for Entity", typNode)
    let rt = typNode.getRuntimeTypeInst
    let isStatic = isEcsStaticType(rt)
    var boundVal = valNode
    if isStatic:
      hasStatic = true
      if valNode.kind != nnkBracketExpr:
        let tmp = genSym(nskLet, "staticComp")
        scope.add nnkLetSection.newTree(
          nnkIdentDefs.newTree(tmp, newEmptyNode(), valNode)
        )
        boundVal = tmp
    items.add ParsedSpawnItem(typ: typNode, val: boundVal, groupId: groupId, isStatic: isStatic)

  for comp in components[0..^1]:
    if isTypeDescNode(comp):
      error("expected component value, got type " & comp.repr, comp)
    let ti = comp.getTypeInst()
    if ti.kind == nnkTupleConstr:
      inc lastGroupId
      let tmp = genSym(nskLet, "tupleComps")
      scope.add nnkLetSection.newTree(
        nnkIdentDefs.newTree(tmp, newEmptyNode(), comp)
      )
      for i in 0..<ti.len:
        pushItem(ti[i], nnkBracketExpr.newTree(tmp, newLit(i)), lastGroupId, result.items, result.hasStatic, scope)
    else:
      pushItem(comp, comp, 0, result.items, result.hasStatic, scope)


proc parseComponentsForSpawn(items: seq[ParsedSpawnItem]): tuple[types: seq[NimNode], values: seq[NimNode]] =
  var exists: Table[int, tuple[groupId: int, idx: int]]  # typeId -> groupId
  for item in items:
    let tid = item.typ.typeidFromSym
    if tid in exists:
      if exists[tid].groupId == item.groupId:
        error("component of this type has already been listed", item.typ)
      else:
        result.types[exists[tid].idx] = item.typ
        result.values[exists[tid].idx] = item.val
        exists[tid].groupId = item.groupId
    else:
      result.types.add item.typ
      result.values.add item.val
      exists[tid] = (item.groupId, result.types.high)


proc genRuntimeSpawnSetup(
  w: NimNode,
  items: seq[ParsedSpawnItem],
  outArhSym, outSlotsSym, entityComponentsSym: NimNode,
  scope: var NimNode,
) =
  # Compile-time duplicate check for non-static components in the same group
  var nonStaticSeen: Table[int, int]
  for item in items:
    if not item.isStatic:
      let tid = item.typ.typeidFromSym
      if tid in nonStaticSeen and nonStaticSeen[tid] == item.groupId:
        error("component of this type has already been listed", item.typ)
      nonStaticSeen[tid] = item.groupId

  let specsBracket = nnkBracket.newTree()
  # Index 0 is always EntityId
  specsBracket.add nnkObjConstr.newTree(
    bindSym("RuntimeCompSpec"),
    nnkExprColonExpr.newTree(ident("tid"), newCall(bindSym("TypeId"), newLit(0))),
    nnkExprColonExpr.newTree(ident("groupId"), newLit(-1)),
    nnkExprColonExpr.newTree(ident("origIdx"), newLit(0)),
    nnkExprColonExpr.newTree(ident("factory"), newCall(bindSym("componentRecordFactoryFromSym"), bindSym("EntityId"))),
  )

  for i, item in items:
    let rt = item.typ.getRuntimeTypeInst
    let tidExpr =
      if item.isStatic:
        let baseTid = newCall(bindSym("TypeId"), newLit(item.typ.typeidFromSym))
        newCall(bindSym("ecsStaticTypeIdImpl"), baseTid, item.val)
      else:
        newCall(bindSym("TypeId"), newLit(item.typ.typeidFromSym))
    specsBracket.add nnkObjConstr.newTree(
      bindSym("RuntimeCompSpec"),
      nnkExprColonExpr.newTree(ident("tid"), tidExpr),
      nnkExprColonExpr.newTree(ident("groupId"), newLit(item.groupId)),
      nnkExprColonExpr.newTree(ident("origIdx"), newLit(i + 1)),
      nnkExprColonExpr.newTree(ident("factory"), newCall(bindSym("componentRecordFactoryFromSym"), rt)),
    )

  scope.add quote do:
    var `outArhSym`: Archetype
    var `outSlotsSym`: seq[int]
    let `entityComponentsSym` = resolveRuntimeArchetype(`w`, `specsBracket`, `outArhSym`, `outSlotsSym`)


proc genRuntimeAssignComponents(
  items: seq[ParsedSpawnItem],
  entityId, entityComponentsSym, outSlotsSym: NimNode,
  scope: var NimNode,
) =
  scope.add quote do:
    `entityComponentsSym`[].components[`outSlotsSym`[0]].addToRecord(`entityId`)
  for i, item in items:
    let slotIdxLit = newLit(i + 1)
    let val = item.val
    scope.add quote do:
      if `outSlotsSym`[`slotIdxLit`] != -1:
        `entityComponentsSym`[].components[`outSlotsSym`[`slotIdxLit`]].addToRecord(`val`)


macro spawnImpl*(w: World, components: varargs[typed]): EntityId =
  result = newStmtList()

  let (items, hasStatic) = collectSpawnItems(components[0..^1], result)
  let entityComponents = genSym(nskLet, "entityComponents")
  let eidSlot = genSym(nskLet, "eidSlot")

  if not hasStatic:
    let (expandedTypes, expandedValues) = parseComponentsForSpawn(items)
    let compTypes = bindSym("EntityId") & expandedTypes
    let compValues = bindSym("EntityId") & expandedValues
    let archetype = archetypeFromSym(compTypes)

    result.add nnkLetSection.newTree(
      nnkIdentDefs.newTree(
        entityComponents,
        newEmptyNode(),
        archetypeRecordGetter(w, compTypes),
      )
    )

    result.add nnkLetSection.newTree(
      nnkIdentDefs.newTree(
        eidSlot,
        newEmptyNode(),
        newCall(bindSym("allocEntitySlot"), w),
      )
    )

    let generationExpr = nnkDotExpr.newTree(eidSlot, ident("generation"))
    let indexExpr = nnkDotExpr.newTree(eidSlot, ident("index"))
    let entityId = newCall(bindSym("makeEntityId"), indexExpr, generationExpr)

    result.add nnkAsgn.newTree(
      nnkBracketExpr.newTree(nnkDotExpr.newTree(w, ident("entities")), indexExpr),
      genEntityCtor(entityComponents, archetype, generationExpr)
    )

    genAssignComponents(w, compTypes, compValues, entityId, entityComponents, result)
    result.add entityId
  else:
    let outArh = genSym(nskVar, "arh")
    let outSlots = genSym(nskVar, "slots")
    genRuntimeSpawnSetup(w, items, outArh, outSlots, entityComponents, result)

    result.add nnkLetSection.newTree(
      nnkIdentDefs.newTree(
        eidSlot,
        newEmptyNode(),
        newCall(bindSym("allocEntitySlot"), w),
      )
    )

    let generationExpr = nnkDotExpr.newTree(eidSlot, ident("generation"))
    let indexExpr = nnkDotExpr.newTree(eidSlot, ident("index"))
    let entityIdSym = genSym(nskLet, "entityId")

    result.add quote do:
      let `entityIdSym` = makeEntityId(`indexExpr`, `generationExpr`)
      `w`.entities[`indexExpr`] = EntityRecord(
        archetype: `outArh`,
        index: int32(`entityComponents`[].components[0].len),
        generation: `generationExpr`,
      )

    genRuntimeAssignComponents(items, entityIdSym, entityComponents, outSlots, result)
    result.add entityIdSym


proc preRemoveEntity(w: World, entity: EntityId) =
  static: assert typeid(EntityId).int == 0

  let ent = w.entities[entityIndex(entity)]
  let oldComponents = w.archetypes[ent.archetype].addr

  if w.iterDepth > 0:
    for comp in oldComponents[].components.mitems:
      callMoveOut(comp.addr, int(ent.index), nil)
    cast[ptr UncheckedArray[EntityId]](oldComponents[].components[0].data)[][int(ent.index)] = noEntity
    inc oldComponents[].tombstoneCount
  else:
    for comp in oldComponents[].components.mitems:
      callRemove(comp.addr, int(ent.index), nil)
    let eids = cast[ptr UncheckedArray[EntityId]](oldComponents[].components[0].data)
    if int(ent.index) < oldComponents[].components[0].len:
      w.entities[entityIndex(eids[int(ent.index)])].index = ent.index


proc clone*(w: World, entity: EntityId): EntityId =
  assert w.isAlive(entity)
  let srcRecord = w.entities[entityIndex(entity)]
  let archetype = srcRecord.archetype
  let compIdx = int(srcRecord.index)

  let eidSlot = allocEntitySlot(w)
  let newEntityId = makeEntityId(eidSlot.index, eidSlot.generation)

  let arcRec = w.archetypes[archetype].addr
  let newCompIdx = arcRec[].components[0].len

  w.entities[eidSlot.index] = EntityRecord(
    archetype: archetype,
    index: int32(newCompIdx),
    generation: eidSlot.generation,
  )

  arcRec[].components[0].addToRecord(newEntityId)
  for i in 1..<arcRec[].components.len:
    callCopy(arcRec[].components[i].addr, compIdx, arcRec[].components[i].addr)

  newEntityId


proc teleportClone*(dest, src: World, entity: EntityId): EntityId =
  ## copies an entity, with all of its components, from the `src` world into the `dest` world,
  ## returning the new entity's id in `dest`. `src` is left unchanged.
  assert src.isAlive(entity)
  let srcRecord = src.entities[entityIndex(entity)]
  let archetype = srcRecord.archetype
  let srcCompIdx = int(srcRecord.index)
  let srcArc = src.archetypes[archetype].addr

  # ensure `dest` has an archetype record matching `src`'s; the component function
  let destArc = dest.archetypes.mgetOrPut(archetype, ArchetypeRecord()).addr
  if destArc[].components.len == 0:
    for c in srcArc[].components:
      destArc[].components.add ComponentRecord(
        elementSize: c.elementSize,
        typ: c.typ,
        baseTyp: c.baseTyp,
        trace: c.trace,
        destroy: c.destroy,
        remove: c.remove,
        moveOut: c.moveOut,
        copy: c.copy,
      )

  let eidSlot = allocEntitySlot(dest)
  let newEntityId = makeEntityId(eidSlot.index, eidSlot.generation)
  let newCompIdx = destArc[].components[0].len

  dest.entities[eidSlot.index] = EntityRecord(
    archetype: archetype,
    index: int32(newCompIdx),
    generation: eidSlot.generation,
  )

  destArc[].components[0].addToRecord(newEntityId)
  for i in 1..<srcArc[].components.len:
    callCopy(srcArc[].components[i].addr, srcCompIdx, destArc[].components[i].addr)

  newEntityId


macro respawn*(w: World, entity: EntityId, components: varargs[typed]) =
  result = newStmtList()

  let (items, hasStatic) = collectSpawnItems(components[0..^1], result)
  let entityComponents = genSym(nskLet, "entityComponents")
  let entityId = genSym(nskLet, "entityId")
  let savedGen = genSym(nskLet, "savedGen")

  if not hasStatic:
    let (expandedTypes, expandedValues) = parseComponentsForSpawn(items)
    let compTypes = bindSym("EntityId") & expandedTypes
    let compValues = bindSym("EntityId") & expandedValues
    let archetype = archetypeFromSym(compTypes)

    result.add nnkLetSection.newTree(
      nnkIdentDefs.newTree(
        entityComponents,
        newEmptyNode(),
        archetypeRecordGetter(w, compTypes),
      ),
      nnkIdentDefs.newTree(
        entityId,
        newEmptyNode(),
        entity,
      )
    )

    let generationExpr = savedGen
    let ctor = genEntityCtor(entityComponents, archetype, generationExpr)
    result.add quote do:
      let `savedGen` = `w`.entities[entityIndex(`entityId`)].generation
      preRemoveEntity(`w`, `entityId`)
      `w`.entities[entityIndex(`entityId`)] = `ctor`

    genAssignComponents(w, compTypes, compValues, entityId, entityComponents, result)
  else:
    let outArh = genSym(nskVar, "arh")
    let outSlots = genSym(nskVar, "slots")
    genRuntimeSpawnSetup(w, items, outArh, outSlots, entityComponents, result)

    result.add quote do:
      let `entityId` = `entity`
      let `savedGen` = `w`.entities[entityIndex(`entityId`)].generation
      preRemoveEntity(`w`, `entityId`)
      `w`.entities[entityIndex(`entityId`)] = EntityRecord(
        archetype: `outArh`,
        index: int32(`entityComponents`[].components[0].len),
        generation: `savedGen`,
      )

    genRuntimeAssignComponents(items, entityId, entityComponents, outSlots, result)


proc despawn*(w: World, entity: EntityId) =
  assert w.isAlive(entity), "despawn called on dead entity"
  let idx = entityIndex(entity)
  preRemoveEntity(w, entity)
  w.entities[idx].generation = int32((int(w.entities[idx].generation) mod 0xFFFF) + 1)
  w.entities[idx].archetype = @[]
  w.freeList.add idx


proc compactTombstones(w: World, arh: Archetype) =
  let rec = w.archetypes[arh].addr
  if rec[].tombstoneCount == 0: return
  var i = 0
  while i < rec[].components[0].len:
    let eids = cast[ptr UncheckedArray[EntityId]](rec[].components[0].data)
    if isNoEntity(eids[i]):
      for comp in rec[].components.mitems:
        callRemove(comp.addr, i, nil)
      if i < rec[].components[0].len and not isNoEntity(cast[ptr UncheckedArray[EntityId]](rec[].components[0].data)[i]):
        w.entities[entityIndex(cast[ptr UncheckedArray[EntityId]](rec[].components[0].data)[i])].index = int32(i)
    else:
      inc i
  rec[].tombstoneCount = 0


proc compactAllTombstones*(w: World) =
  for arh in w.archetypes.keys:
    compactTombstones(w, arh)


proc componentIndexOf(ar: ArchetypeRecord, tid: TypeId): int =
  for i, comp in ar.components:
    if comp.typ == tid:
      return i
  -1



# ===============
# --- update ----
# ===============

type
  UpdateCompFactory* = tuple
    tid: TypeId
    factory: proc(tid: TypeId): ComponentRecord {.nimcall.}

proc ensureArchetypeRecordForUpdate(
  w: World,
  oldArh: Archetype,
  newArh: Archetype,
  addArh: Archetype,
  addRecords: seq[UpdateCompFactory],
): ptr ArchetypeRecord =
  let outAr = w.archetypes.mgetOrPut(newArh, ArchetypeRecord()).addr
  if outAr[].components.len != 0:
    return outAr

  # without intermediate let to .addr, it makes a copy, be careful
  # todo: this is probably a nim compiler bug, should be reported
  let oldComponents = w.archetypes[oldArh].components.addr
  for oldComp in oldComponents[]:
    if oldComp.typ in newArh:
      outAr[].components.add ComponentRecord(
        elementSize: oldComp.elementSize,
        typ: oldComp.typ,
        baseTyp: oldComp.baseTyp,
        trace: oldComp.trace,
        destroy: oldComp.destroy,
        remove: oldComp.remove,
        moveOut: oldComp.moveOut,
        copy: oldComp.copy,
      )

  for addComp in addArh:
    if addComp in newArh and componentIndexOf(outAr[], addComp) == -1:
      for af in addRecords:
        if af.tid == addComp:
          outAr[].components.add af.factory(addComp)
          break

  sort(outAr[].components, proc(a, b: ComponentRecord): int = cmp(a.typ.int, b.typ.int))
  outAr


proc updateEntityArchetype*(
  w: World,
  entity: EntityId,
  addArh: Archetype,
  removeArh: Archetype,
  addRecords: seq[UpdateCompFactory],
): EntityRecord =
  let oldEnt = w.entities[entityIndex(entity)]
  let oldArh = oldEnt.archetype
  let newArh = ((oldArh.toHashSet - removeArh.toHashSet) + addArh.toHashSet).toSeq.sortedByIt(it.int)
  if newArh == oldArh:
    return oldEnt

  let oldComponents = w.archetypes[oldArh].addr
  let newComponents = ensureArchetypeRecordForUpdate(w, oldArh, newArh, addArh, addRecords)
  let oldIndex = int(oldEnt.index)
  let newIndex = newComponents[].components[0].len

  if w.iterDepth > 0:
    for oldComp in oldComponents[].components.mitems:
      let moveTo =
        if oldComp.typ in newArh:
          let i = componentIndexOf(newComponents[], oldComp.typ)
          assert i != -1
          newComponents[].components[i].addr
        else: nil
      callMoveOut(oldComp.addr, oldIndex, moveTo)
    cast[ptr UncheckedArray[EntityId]](oldComponents[].components[0].data)[][oldIndex] = noEntity
    inc oldComponents[].tombstoneCount
  else:
    for oldComp in oldComponents[].components.mitems:
      let moveTo =
        if oldComp.typ in newArh:
          let i = componentIndexOf(newComponents[], oldComp.typ)
          assert i != -1
          newComponents[].components[i].addr
        else: nil
      callRemove(oldComp.addr, oldIndex, moveTo)
    let eids = cast[ptr UncheckedArray[EntityId]](oldComponents[].components[0].data)
    if oldIndex < oldComponents[].components[0].len:
      w.entities[entityIndex(eids[oldIndex])].index = int32(oldIndex)

  let savedGen = w.entities[entityIndex(entity)].generation
  w.entities[entityIndex(entity)] = EntityRecord(
    archetype: newArh,
    index: int32(newIndex),
    generation: savedGen,
  )
  w.entities[entityIndex(entity)]


proc setOrInsertComponent*[T](ar: var ArchetypeRecord, idx: int, tid: TypeId, value: sink T) =
  let i = componentIndexOf(ar, tid)
  assert i != -1, "component was not found in destination archetype"

  let comp = ar.components[i].addr
  if comp.len == idx:
    comp[].addToRecord(value)
  elif idx < comp.len:
    if comp.baseTyp == TypeId(0):
      cast[ptr UncheckedArray[T]](comp.data)[][idx] = value
  else:
    assert false, "component array is out of sync with entity indices"


macro updateTyped*(w: World, entity: EntityId, addCount: static int, items: varargs[typed]) =
  result = newStmtList()

  var addValSyms: seq[NimNode]
  var addTidExprs: seq[NimNode]
  var addFactoryTuples = nnkBracket.newTree()
  var addHasRuntime = false

  for i in 0..<addCount:
    let item = items[i]
    if isTypeDescNode(item):
      error("expected component value to add, got type " & item.repr, item)
    let rt = item.getRuntimeTypeInst
    if rt.kind in {nnkIdent, nnkSym} and rt.strVal.eqIdent("EntityId"):
      error("unable to add EntityId as a component for Entity", item)

    let valSym = genSym(nskLet, "addVal")
    result.add nnkLetSection.newTree(
      nnkIdentDefs.newTree(valSym, newEmptyNode(), item)
    )
    addValSyms.add valSym

    var tidExpr: NimNode
    if isEcsStaticType(rt):
      addHasRuntime = true
      let baseTid = newCall(bindSym("TypeId"), newLit(typeidFromSym(item)))
      let tidSym = genSym(nskLet, "addTid")
      result.add quote do:
        let `tidSym` = ecsStaticTypeIdImpl(`baseTid`, `valSym`)
      tidExpr = tidSym
    else:
      tidExpr = newCall(bindSym("TypeId"), newLit(typeidFromSym(item)))

    addTidExprs.add tidExpr
    let factoryExpr = newCall(bindSym("componentRecordFactoryFromSym"), rt)
    addFactoryTuples.add nnkTupleConstr.newTree(
      nnkExprColonExpr.newTree(ident("tid"), tidExpr),
      nnkExprColonExpr.newTree(ident("factory"), factoryExpr),
    )

  var removeTidExprs: seq[NimNode]
  var removeHasRuntime = false

  for i in addCount..<items.len:
    let item = items[i]
    let rt = item.getRuntimeTypeInst
    if rt.kind in {nnkIdent, nnkSym} and rt.strVal.eqIdent("EntityId"):
      error("EntityId cannot be removed from entity archetype", item)

    if isTypeDescNode(item):
      if isEcsStaticType(rt):
        error("cannot remove bare {.ecsStatic.} type `" & rt.repr & "`; specify a value", item)
      removeTidExprs.add newCall(bindSym("TypeId"), newLit(typeidFromSym(item)))
    elif isEcsStaticValue(item):
      removeHasRuntime = true
      let baseTid = newCall(bindSym("TypeId"), newLit(typeidFromSym(item)))
      let tidSym = genSym(nskLet, "remTid")
      result.add quote do:
        let `tidSym` = ecsStaticTypeIdImpl(`baseTid`, `item`)
      removeTidExprs.add tidSym
    else:
      removeTidExprs.add newCall(bindSym("TypeId"), newLit(typeidFromSym(item)))

  let addArh =
    if addTidExprs.len == 0:
      newLit(Archetype @[])
    elif not addHasRuntime:
      var addTypes: seq[NimNode]
      for i in 0..<addCount:
        addTypes.add items[i]
      newLit(archetypeFromSym(addTypes))
    else:
      var arr = nnkBracket.newTree()
      for t in addTidExprs: arr.add t
      newCall(bindSym("buildRuntimeArchetype"), arr)

  let removeArh =
    if removeTidExprs.len == 0:
      newLit(Archetype @[])
    elif not removeHasRuntime:
      var remTypes: seq[NimNode]
      for i in addCount..<items.len:
        remTypes.add items[i]
      newLit(archetypeFromSym(remTypes))
    else:
      var arr = nnkBracket.newTree()
      for t in removeTidExprs: arr.add t
      newCall(bindSym("buildRuntimeArchetype"), arr)

  let addRecordsSeq =
    if addCount == 0:
      quote do: newSeq[UpdateCompFactory]()
    else:
      nnkPrefix.newTree(ident("@"), addFactoryTuples)

  let ent = genSym(nskLet, "ent")
  let components = genSym(nskLet, "components")

  result.add quote do:
    let `ent` = updateEntityArchetype(`w`, `entity`, `addArh`, `removeArh`, `addRecordsSeq`)
    let `components` = `w`.archetypes[`ent`.archetype].addr

  for i in 0..<addCount:
    let valSym = addValSyms[i]
    let tidExpr = addTidExprs[i]
    result.add quote do:
      setOrInsertComponent(`components`[], int(`ent`.index), `tidExpr`, `valSym`)


macro update*(w: World, entity: EntityId, bodies: varargs[untyped]) =
  proc flatten(n: NimNode, outNodes: var seq[NimNode]) =
    if n.kind in {nnkStmtList, nnkPar, nnkTupleConstr}:
      for x in n:
        flatten(x, outNodes)
    else:
      outNodes.add n

  var addBodies: seq[NimNode]
  var removeBodies: seq[NimNode]

  for body in bodies:
    var topLevel: seq[NimNode]
    flatten(body, topLevel)

    for node in topLevel:
      if node.kind in {nnkCall, nnkCommand} and node.len == 2 and node[0].eqIdent("add", "remove"):
        if node[0].eqIdent("add"):
          flatten(node[1], addBodies)
        elif node[0].eqIdent("remove"):
          flatten(node[1], removeBodies)
        else: raise Defect.newException("forgot to update if stmt")
      else:
        addBodies.add node

  result = newCall(bindSym("updateTyped"), w, entity, newLit(addBodies.len))
  for x in addBodies:
    result.add x
  for x in removeBodies:
    result.add x


proc addBodyToCall(call: NimNode, body: NimNode) =
  if body.kind == nnkTupleConstr:
    for elem in body: call.add elem
  elif body.kind == nnkStmtList:
    for x in body: call.addBodyToCall(x)
  else:
    call.add body

macro spawn*(w: World, bodies: varargs[untyped]): EntityId =
  result = newCall(bindSym("spawnImpl"), w)
  for body in bodies: result.addBodyToCall(body)

macro makeEntity*(w: World, bodies: varargs[untyped]): EntityId =
  result = newCall(bindSym("spawnImpl"), w)
  for body in bodies: result.addBodyToCall(body)

macro add*(w: World, bodies: varargs[untyped]) =
  result = newCall(bindSym("spawnImpl"), w)
  for body in bodies: result.addBodyToCall(body)
  result = nnkDiscardStmt.newTree(result)


macro componentQueryKey(comp: typed): untyped =
  if isTypeDescNode(comp) or isEcsStaticValue(comp):
    comp
  else:
    comp.getRuntimeTypeInst

template appendComponentIf*(w: World, comp, cond) =
  var entities: seq[EntityId]
  w.forEach (id: EntityId, cond, not componentQueryKey(comp)):
    entities.add id
  for ent in entities:
    w.update ent: add comp

template removeComponentIf*(w: World, comp, cond) =
  var entities: seq[EntityId]
  w.forEach (id: EntityId, cond, componentQueryKey(comp)):
    entities.add id
  for ent in entities:
    w.update ent: remove comp


proc everyUniquePtrs*(w: World, baseTid: TypeId): seq[pointer] =
  var seen: HashSet[TypeId]
  for _, v in w.archetypes.mpairs:
    if v.components.len == 0 or v.components[0].len <= v.tombstoneCount:
      continue
    for comp in v.components.mitems:
      if comp.baseTyp == baseTid and comp.cap > 0 and comp.typ notin seen:
        seen.incl comp.typ
        result.add comp.data


macro everyUnique*(w: World, typ: typedesc): untyped =
  let rt = typ.getRuntimeTypeInst
  if not isEcsStaticType(rt):
    error("everyUnique expects a type annotated with {.ecsStatic.}, got " & rt.repr, typ)
  let baseTid = newCall(bindSym("TypeId"), newLit(typeidFromSym(typ)))
  let ptrsSym = genSym(nskLet, "ptrs")
  let resSym = genSym(nskVar, "res")
  let iSym = genSym(nskForVar, "i")
  let pSym = genSym(nskForVar, "p")
  quote do:
    block:
      let `ptrsSym` = everyUniquePtrs(`w`, `baseTid`)
      var `resSym`: seq[`rt`]
      `resSym`.setLen(`ptrsSym`.len)
      for `iSym`, `pSym` in `ptrsSym`:
        `resSym`[`iSym`] = cast[ptr UncheckedArray[`rt`]](`pSym`)[][0]
      `resSym`


proc getComponentPtr*(w: World, ent: EntityId, componentTypeId: TypeId, sizeof: int): pointer =
  ## note: this proc is slow
  let entRec = w.entities[entityIndex(ent)]
  if componentTypeId notin entRec.archetype: raise ValueError.newException("Component not found")
  let i = entRec.archetype.find(componentTypeId)
  let comp = w.archetypes[entRec.archetype].components[i].addr
  if comp.baseTyp != TypeId(0):
    return comp.data
  return cast[pointer](cast[int](comp.data) + sizeof * int(entRec.index))

proc hasComponentImpl*(w: World, ent: EntityId, componentTypeId: TypeId): bool =
  entityIndex(ent) < w.entities.len and componentTypeId in w.entities[entityIndex(ent)].archetype


macro `[]`*(w: World, ent: EntityId, comp: typed): untyped =
  let rt = comp.getRuntimeTypeInst
  if isTypeDescNode(comp):
    if isEcsStaticType(rt):
      error("cannot index bare {.ecsStatic.} type `" & rt.repr & "`; pass a value", comp)
    let tid = newCall(bindSym("TypeId"), newLit(typeidFromSym(comp)))
    quote do:
      cast[ptr `rt`](getComponentPtr(`w`, `ent`, `tid`, sizeof(`rt`)))[]
  elif isEcsStaticValue(comp):
    let baseTid = newCall(bindSym("TypeId"), newLit(typeidFromSym(comp)))
    let tid = newCall(bindSym("ecsStaticTypeIdImpl"), baseTid, comp)
    let tmp = genSym(nskLet, "staticCompVal")
    quote do:
      (block:
        let `tmp`: `rt` = cast[ptr UncheckedArray[`rt`]](getComponentPtr(`w`, `ent`, `tid`, sizeof(`rt`)))[][0]
        `tmp`)
  else:
    error("expected component type or `{.ecsStatic.}` value, got " & comp.repr, comp)

macro `[]=`*(w: World, ent: EntityId, comp: typed, v: untyped): untyped =
  let rt = comp.getRuntimeTypeInst
  if isTypeDescNode(comp):
    if isEcsStaticType(rt):
      error("cannot mutate `{.ecsStatic.}` component `" & rt.repr & "` in-place; use `update`", comp)
    let tid = newCall(bindSym("TypeId"), newLit(typeidFromSym(comp)))
    quote do:
      cast[ptr `rt`](getComponentPtr(`w`, `ent`, `tid`, sizeof(`rt`)))[] = `v`
  elif isEcsStaticValue(comp):
    error("cannot mutate `{.ecsStatic.}` component in-place; use `update`", comp)
  else:
    error("expected component type, got " & comp.repr, comp)

macro hasComponent*(w: World, ent: EntityId, comp: typed): bool =
  let rt = comp.getRuntimeTypeInst
  if isTypeDescNode(comp):
    if isEcsStaticType(rt):
      error("cannot check bare {.ecsStatic.} type `" & rt.repr & "` in `hasComponent`; pass a value", comp)
    let tid = newCall(bindSym("TypeId"), newLit(typeidFromSym(comp)))
    newCall(bindSym("hasComponentImpl"), w, ent, tid)
  elif isEcsStaticValue(comp):
    let baseTid = newCall(bindSym("TypeId"), newLit(typeidFromSym(comp)))
    let tid = newCall(bindSym("ecsStaticTypeIdImpl"), baseTid, comp)
    newCall(bindSym("hasComponentImpl"), w, ent, tid)
  else:
    error("`hasComponent` expects a component type or `{.ecsStatic.}` value, got " & comp.repr, comp)



# ===============
# --- systems ---
# ===============

proc resolveSystemOrder[Run](defs: seq[Run]): seq[pointer] =
  ## stable topological order for systems with before/after constraints
  let n = defs.len
  var orderIdxs: seq[int]
  if n == 0:
    return

  var nameToIdx = initTable[string, int]()
  for i, d in defs:
    if d.name.len > 0 and not nameToIdx.hasKey(d.name):
      nameToIdx[d.name] = i

  var edges = newSeq[seq[int]](n)
  var indeg = newSeq[int](n)

  for i, d in defs:
    for b in d.before:
      if nameToIdx.hasKey(b):
        let j = nameToIdx[b]
        edges[i].add j
        inc indeg[j]
    for a in d.after:
      if nameToIdx.hasKey(a):
        let j = nameToIdx[a]
        edges[j].add i
        inc indeg[i]

  var queue: seq[int]
  for i in 0..<n:
    if indeg[i] == 0:
      queue.add i

  var used = newSeq[bool](n)
  var qi = 0
  while qi < queue.len:
    let v = queue[qi]
    inc qi
    used[v] = true
    orderIdxs.add v
    for u in edges[v]:
      dec indeg[u]
      if indeg[u] == 0:
        queue.add u

  if orderIdxs.len < n:
    for i in 0..<n:
      if not used[i]:
        orderIdxs.add i

  result.setLen(orderIdxs.len)
  for i, idx in orderIdxs:
    result[i] = cast[pointer](defs[idx].run)


proc formalParamsFromSignature(signature: NimNode, rettype: NimNode): NimNode =
  result = nnkFormalParams.newTree(rettype)
  signature.expectKind {nnkCall, nnkObjConstr}

  for x in signature[1..^1]:
    # argname: argtype == argdefaultvalue
    if x.kind == nnkExprColonExpr and x.len == 2 and x[1].kind == nnkInfix and x[1].len == 3 and x[1][0].eqIdent("=="):
      result.add nnkIdentDefs.newTree(x[0], x[1][1], x[1][2])
    
    # argname: argtype
    elif x.kind == nnkExprColonExpr and x.len == 2:
      result.add nnkIdentDefs.newTree(x[0], x[1], newEmptyNode())
    
    # argname == argdefaultvalue
    elif x.kind == nnkInfix and x.len == 3 and x[0].eqIdent("=="):
      result.add nnkIdentDefs.newTree(x[1], newEmptyNode(), x[2])
    
    # argname = argdefaultvalue
    elif x.kind == nnkExprEqExpr and x.len == 2:
      result.add nnkIdentDefs.newTree(x[0], newEmptyNode(), x[1])
    
    else:
      error("unexpected syntax", x)


proc declare_ecs_system_impl(signature, rettype: NimNode): NimNode =
  let systemName = signature.repr
  if CacheTable("ecs systems").hasKey(systemName):
    error("The system with this signature was already declared", signature)
  
  let systemId = CacheTable("ecs systems").len
  let suffix = signature[0].strVal & "_" & $systemId

  let runType = ident("RunType_" & suffix)
  let systemDefs = ident("systemDefs_" & suffix)
  let w = ident("w")
  let runPtr = ident("runPtr")

  CacheTable("ecs systems")[systemName] = nnkPar.newTree(runType, systemDefs, rettype)

  let params = formalParamsFromSignature(signature, rettype)
  params.insert 1, nnkIdentDefs.newTree(w, bindSym("World"), newEmptyNode())
  var procParams = copy(params)

  if rettype.kind != nnkEmpty:
    procParams.add nnkIdentDefs.newTree(ident("result"), nnkVarTy.newTree(rettype), newEmptyNode())
    procParams[0] = newEmptyNode()

  let systemCall = newCall(
    nnkCast.newTree(runType, runPtr),
    procParams[1..^1].mapIt(it[0])
  )

  let proctype = nnkProcTy.newTree(
    procParams,
    nnkPragma.newTree(
      newIdentNode("nimcall")
    )
  )

  let procdef = nnkProcDef.newTree(
    nnkPostfix.newTree(
      ident("*"),
      signature[0]
    ),
    newEmptyNode(),
    newEmptyNode(),
    params,
    nnkPragma.newTree(
      newIdentNode("nimcall")
    ),
    newEmptyNode(),
    quote do:
      if not hasKey(`w`.systems, `systemId`):
        `w`.systems[`systemId`] = resolveSystemOrder(`systemDefs`)
      for `runPtr` in items(`w`.systems[`systemId`]):
        `systemCall`
  )

  quote do:
    type
      `runType`* = `proctype`
    var `systemDefs`*: seq[SystemDef[`runType`]] = @[]
    `procdef`

macro declare_ecs_system*(signature: untyped) =
  declare_ecs_system_impl(signature, newEmptyNode())

macro declare_ecs_system*(signature: untyped, rettype: untyped) =
  declare_ecs_system_impl(signature, rettype)


proc ecs_system_impl(signature, args, body: NimNode): NimNode =
  proc processBody(body: NimNode, before, after: var seq[string]): NimNode =
    result = newStmtList()
    for x in body:
      # before procId
      if x.kind in CallNodes and x.len == 2 and x[0].eqIdent("before"):
        before.add x[1].repr
      
      # after procId
      elif x.kind in CallNodes and x.len == 2 and x[0].eqIdent("after"):
        after.add x[1].repr
      
      else:
        result.add x
  
  result = newStmtList()

  let systemName = signature.repr
  if not CacheTable("ecs systems").hasKey(systemName):
    error("The system with this signature was not declared", signature)
  
  let info = CacheTable("ecs systems")[systemName]
  let runType = info[0]
  let systemDefs = info[1]
  let rettype = info[2]

  let procName = genSym(nskProc, "system_" & signature[0].strVal)
  
  let procId =
    # procId
    if args.kind == nnkIdent:
      args.strVal
    # (x: ComponentType).procId
    elif args.kind == nnkDotExpr and args.len == 2 and args[1].kind == nnkIdent:
      args[1].strVal
    # (x: ComponentType)
    else:
      args.repr

  let forEachArgs =
    # procId
    if args.kind == nnkIdent:
      newEmptyNode()
    # (x: ComponentType).procId
    elif args.kind == nnkDotExpr and args.len == 2 and args[1].kind == nnkIdent:
      args[0]
    # (x: ComponentType)
    else:
      args

  let params = formalParamsFromSignature(signature, newEmptyNode())
  params.insert 1, nnkIdentDefs.newTree(ident("w"), bindSym("World"), newEmptyNode())

  if rettype.kind != nnkEmpty:
    params.add nnkIdentDefs.newTree(ident("result"), nnkVarTy.newTree(rettype), newEmptyNode())

  var before, after: seq[string]

  var procBody = processBody(body, before, after)
  if forEachArgs.kind != nnkEmpty:
    procBody = newCall(bindSym("forEach"), ident("w"), forEachArgs, procBody)

  result.add nnkProcDef.newTree(
    procName,
    newEmptyNode(),
    newEmptyNode(),
    params,
    nnkPragma.newTree(
      newIdentNode("nimcall")
    ),
    newEmptyNode(),
    procBody
  )

  result.add quote do:
    add(`systemDefs`, SystemDef[`runType`](name: `procId`, before: `before`, after: `after`, run: `procName`))


macro ecs_system*(signature, body: untyped) =
  ecs_system_impl(signature, ident("anonimus"), body)

macro ecs_system*(signature, args, body: untyped) =
  ecs_system_impl(signature, args, body)

