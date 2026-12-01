## Random access to components of individual entities (`w[e, T]`, `w[e, T] = v`, `w.hasComponent`) and {.ecsStatic.} enumeration.
import std/[macros, tables, sets]
import ./core
import ./macro_utils
import ./typeid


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
  ## enumerates {.ecsStatic.} values of present in a world
  ## returns a seq[typ]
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
