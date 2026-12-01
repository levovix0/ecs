## Adding and removing components of existing entities with the `update` macro.
import std/[macros, tables, algorithm, sets, sequtils]
import ./core
import ./macro_utils
import ./typeid
import ./component
import ./query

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
