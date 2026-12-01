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


template getOrCreateArchetypeRecord(w: World, archetype: Archetype, orCreate: ArchetypeRecord): ptr ArchetypeRecord =
  if archetype.len != 0:
    let pt = w.archetypes.mgetOrPut(archetype, ArchetypeRecord()).addr
    if pt[].components.len == 0:
      pt[] = orCreate
    pt
  else:
    nil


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


proc componentOrderRemap(typs: seq[int]): seq[int] =
  let ordered = typs.deduplicate.sorted
  for x in typs:
    result.add ordered.find(x)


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
