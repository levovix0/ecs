## Entity lifecycle in a `World`: archetype records, spawn/add/respawn, despawn, clone.
import std/[macros, tables, algorithm, sequtils]
import ./core
import ./macro_utils
import ./typeid
import ./component

type
  RuntimeCompSpec* = object
    tid*: TypeId
    groupId*: int
    origIdx*: int
    factory*: proc(tid: TypeId): ComponentRecord {.nimcall.}

  ParsedSpawnItem = object
    typ: NimNode
    val: NimNode
    groupId: int
    isStatic: bool

  ## a factory that cannot raise: otherwise every `spawn` would be inferred as raising,
  ## which makes the compiler emit exception-path cleanups at the call site
  SpawnFactory = proc(tid: TypeId): ComponentRecord {.nimcall, raises: [].}


proc allocEntitySlot(w: World): tuple[index: int, generation: int32] =
  if w.freeList.len > 0:
    let idx = w.freeList.pop()
    result = (idx, w.entities[idx].generation)
  else:
    result = (w.entities.len, 1'i32)
    w.entities.setLen(w.entities.len + 1)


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


proc newEntityRecord(w: World, entity: EntityId, isRespawn: static bool, rec: ptr ArchetypeRecord, arh: Archetype): EntityId =
  ## takes an entity slot (`entity`'s own one for `isRespawn`, a fresh one otherwise) and points it at the next row of `rec`
  when isRespawn:
    let savedGen = w.entities[entityIndex(entity)].generation
    preRemoveEntity(w, entity)
    result = entity
    w.entities[entityIndex(entity)] = EntityRecord(
      archetype: arh,
      index: int32(rec[].components[0].len),
      generation: savedGen,
    )
  else:
    let eidSlot = allocEntitySlot(w)
    result = makeEntityId(eidSlot.index, eidSlot.generation)
    w.entities[eidSlot.index] = EntityRecord(
      archetype: arh,
      index: int32(rec[].components[0].len),
      generation: eidSlot.generation,
    )


proc archetypeRecord(w: World, arh: Archetype): ptr ArchetypeRecord =
  ## the record for `arh`, inserted empty (`components.len == 0`) if the archetype is new
  # without intermediate let to .addr, it makes a copy, be careful
  result = w.archetypes.mgetOrPut(arh, ArchetypeRecord()).addr


proc fillArchetypeRecord(rec: ptr ArchetypeRecord, arh: openArray[TypeId], factories: openArray[SpawnFactory]) =
  ## fills a fresh record: `factories[k]` builds the one for `arh[k]`
  var comps = newSeq[ComponentRecord](arh.len)
  for k, factory in factories:
    comps[k] = factory(arh[k])
  rec[] = ArchetypeRecord(components: comps)


proc spawnInto[Values: tuple; N, M: static int](
  w: World,
  entity: EntityId,              ## entity to rebuild; `noEntity` when spawning a new one
  isRespawn: static bool,
  arh: static array[N, TypeId],  ## sorted unique type ids, `EntityId` (0) always first
  slots: static array[M, int],   ## for every value: its column in `arh`
  values: Values,
): EntityId =
  ## `slots` is only indexed here: a zero-length `static array` cannot be passed on to another generic (`cannot instantiate: 'M'`),
  ## nor read as an `openArray` (garbage instead of emptiness) on Nim 2.4.2
  const carh: Archetype = Archetype(@arh)
  let pt = w.archetypeRecord(carh)
  if pt[].components.len == 0:
    var factories: array[N, SpawnFactory]
    factories[0] = componentRecordFor[EntityId]
    # `fieldPairs` is used for the precise type of every value; its key is a name, hence the counter
    var i = 0
    for _, f in values.fieldPairs:
      factories[slots[i]] = componentRecordFor[typeof(f)]
      inc i
    fillArchetypeRecord(pt, arh, factories)

  result = newEntityRecord(w, entity, isRespawn, pt, carh)
  pt[].components[0].addToRecord(result)
  var i = 0
  for _, f in values.fieldPairs:
    pt[].components[slots[i]].addToRecord(f)
    inc i


proc spawnRuntimeInto[Values: tuple; N: static int](
  w: World,
  entity: EntityId,
  isRespawn: static bool,
  specs: array[N, RuntimeCompSpec],  ## `EntityId` first, then one per value
  values: Values,
): EntityId =
  ## same as `spawnInto`, for component sets with `{.ecsStatic.}` values:
  ## their type ids are hashes of the values, so the archetype is only resolved at runtime
  var arh: Archetype
  var slots: seq[int]
  let pt = resolveRuntimeArchetype(w, specs, arh, slots)

  result = newEntityRecord(w, entity, isRespawn, pt, arh)
  pt[].components[slots[0]].addToRecord(result)
  var i = 0
  for _, f in values.fieldPairs:
    if slots[i + 1] != -1:  # overridden by a later value of the same type
      pt[].components[slots[i + 1]].addToRecord(f)
    inc i


proc componentOrderRemap(typs: seq[int]): seq[int] =
  let ordered = typs.deduplicate.sorted
  for x in typs:
    result.add ordered.find(x)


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


proc valuesTuple(values: seq[NimNode]): NimNode =
  ## `(v0, v1, ...)`; a 1-tuple has to be spelled with a field name, plain `(v0)` is just `v0`
  if values.len == 1:
    nnkTupleConstr.newTree(nnkExprColonExpr.newTree(genSym(nskField, "Field0"), values[0]))
  else:
    nnkTupleConstr.newTree(values)


proc genSpawnCall(w, entity: NimNode, items: seq[ParsedSpawnItem], isRespawn: bool): NimNode =
  ## a single `spawnInto` call, which is instantiated once per set of component types
  let (expandedTypes, expandedValues) = parseComponentsForSpawn(items)
  let compTypes = bindSym("EntityId") & expandedTypes
  let archetype = archetypeFromSym(compTypes)
  doAssert archetype[0] == typeid(EntityId)

  var arh = nnkBracket.newTree()
  for tid in archetype:
    arh.add newLit(tid)
  var slots = nnkBracket.newTree()
  for slot in componentOrderRemap(compTypes.map(typeidFromSym))[1..^1]:
    slots.add newLit(slot)

  newCall(
    bindSym("spawnInto"),
    w, entity, newLit(isRespawn), arh, slots, valuesTuple(expandedValues)
  )


proc genRuntimeSpawnCall(w, entity: NimNode, items: seq[ParsedSpawnItem], isRespawn: bool): NimNode =
  ## a single `spawnRuntimeInto` call, with the component specs evaluated at the call site
  # Compile-time duplicate check for non-static components in the same group
  var nonStaticSeen: Table[int, int]
  for item in items:
    if not item.isStatic:
      let tid = item.typ.typeidFromSym
      if tid in nonStaticSeen and nonStaticSeen[tid] == item.groupId:
        error("component of this type has already been listed", item.typ)
      nonStaticSeen[tid] = item.groupId

  var specs = nnkBracket.newTree()
  template spec(tid, groupId, origIdx, typ: NimNode): NimNode =
    nnkObjConstr.newTree(
      bindSym("RuntimeCompSpec"),
      nnkExprColonExpr.newTree(ident("tid"), tid),
      nnkExprColonExpr.newTree(ident("groupId"), groupId),
      nnkExprColonExpr.newTree(ident("origIdx"), origIdx),
      nnkExprColonExpr.newTree(ident("factory"), newCall(bindSym("componentRecordFactoryFromSym"), typ)),
    )

  # index 0 is always EntityId
  specs.add spec(newCall(bindSym("TypeId"), newLit(0)), newLit(-1), newLit(0), bindSym("EntityId"))
  for i, item in items:
    let tid =
      if item.isStatic:
        newCall(bindSym("ecsStaticTypeIdImpl"), newCall(bindSym("TypeId"), newLit(item.typ.typeidFromSym)), item.val)
      else:
        newCall(bindSym("TypeId"), newLit(item.typ.typeidFromSym))
    specs.add spec(tid, newLit(item.groupId), newLit(i + 1), item.typ.getRuntimeTypeInst)

  var values: seq[NimNode]
  for item in items: values.add item.val
  newCall(bindSym("spawnRuntimeInto"), w, entity, newLit(isRespawn), specs, valuesTuple(values))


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


macro spawnImpl*(w: World, components: varargs[typed]): EntityId =
  result = newStmtList()

  let (items, hasStatic) = collectSpawnItems(components[0..^1], result)

  if not hasStatic:
    result.add genSpawnCall(w, bindSym("noEntity"), items, isRespawn = false)
  else:
    result.add genRuntimeSpawnCall(w, bindSym("noEntity"), items, isRespawn = false)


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

  if not hasStatic:
    result.add nnkDiscardStmt.newTree(genSpawnCall(w, entity, items, isRespawn = true))
  else:
    result.add nnkDiscardStmt.newTree(genRuntimeSpawnCall(w, entity, items, isRespawn = true))


proc despawn*(w: World, entity: EntityId) =
  assert w.isAlive(entity), "despawn called on dead entity"
  let idx = entityIndex(entity)
  preRemoveEntity(w, entity)
  w.entities[idx].generation = int32((int(w.entities[idx].generation) mod 0xFFFF) + 1)
  w.entities[idx].archetype = @[]
  w.freeList.add idx
