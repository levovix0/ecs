## Iterating over entities with the `forEach` macro and the component queries it is
## built on.
import std/[macros, tables, sequtils, sets, strutils]
import ./core
import ./macro_utils
import ./typeid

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

  ComponentsQueries* = seq[ComponentsQuery]
  ComponentsQuery* = seq[ptr ComponentRecord]
    ## len is same as count of types in archetype, order is based on component type ids.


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


# ==========================
# --- Queries (forEach) ----
# ==========================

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
      block:
        let `tmp`: `rt` = cast[ptr UncheckedArray[`rt`]](queryColumnData(`q`, `qarh`, `tid`))[][0]
        `tmp`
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
      # note: `default(`firstType`)` breaks nim 2.4.2 compiler here, should probably report it
      var chainExpr =
        if b.hasDefaultValue: b.defaultValue
        else: quote do:
          (block:
            var defaultVal: `firstType`
            defaultVal)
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
