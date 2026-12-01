## Core data model of the ECS.
## Holds the types, the `ComponentRecord` memory hooks and type-erased storage primitives;
## none of them know anything about concrete component types.
import std/tables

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

  World* = ref object
    entities*: seq[EntityRecord]
    archetypes*: Table[Archetype, ArchetypeRecord]
    systems*: Table[int, seq[pointer]]
    freeList*: seq[int]
    iterDepth*: int


proc `==`*(a, b: TypeId): bool {.borrow.}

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


# ==========================================
# --- ComponentRecord memory management ----
# ==========================================

proc `=trace`*(x: var ComponentRecord, env: pointer) =
  if x.trace != nil: x.trace(x.addr, env)

proc `=destroy`*(x: ComponentRecord) {.raises: [Exception].} =
  if x.destroy != nil:
    x.destroy(x.addr)
  elif x.data != nil:
    dealloc(x.data)

proc `=copy`*(dst: var ComponentRecord, src: ComponentRecord) =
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


# ========================================
# --- type-erased ComponentRecord ops ----
# ========================================

proc compRecEnsureCap*(r: ptr ComponentRecord, newLen: int) =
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

proc callRemove*(comp: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.inline.} =
  if comp.remove != nil: comp.remove(comp, i, moveTo)
  else: genericRemove(comp, i, moveTo)

proc callMoveOut*(comp: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.inline.} =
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

proc callCopy*(comp: ptr ComponentRecord, srcIdx: int, dst: ptr ComponentRecord) {.inline.} =
  if comp.copy != nil: comp.copy(comp, srcIdx, dst)
  else: genericCopy(comp, srcIdx, dst)


proc componentIndexOf*(ar: ArchetypeRecord, tid: TypeId): int =
  for i, comp in ar.components:
    if comp.typ == tid:
      return i
  -1


# ===================
# --- tombstones ----
# ===================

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
