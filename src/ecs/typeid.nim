## Compile-time identification of component types and values.
import std/[macros, strutils, algorithm, sequtils, hashes, typetraits]
import ./core
import ./macro_utils


template ecsStatic*() {.pragma.}

var typeIds* {.compileTime.}: seq[string]
var typeIdSignatureHashes {.compileTime.}: seq[string]
var typeIdValues {.compileTime.}: seq[int]


# ===============
# --- typeid ----
# ===============

proc simpleHash(s: string): int =
  ## simple deterministic FNV-1a hash.
  var h = 0xcbf29ce484222325'u64
  for c in s:
    h = (h xor uint64(uint8(c))) * 0x100000001b3'u64
  int(h and 0x3FFFFFFFFFFFFFFF'u64) + 1


proc typeidFromSym*(typSym: NimNode): int =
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


proc `$`*(x: TypeId): string =
  for i in 0..<typeIdValues.len:
    if typeIdValues[i] == x.int:
      return typeIds[i]
  "TypeId(" & $x.int & ")"


proc contains*(subarh, arh: Archetype): bool =
  subarh.allIt(it in arh)


const entityId_typeid {.used.} = typeid(EntityId)


# ==================
# --- archetype ----
# ==================

proc archetypeFromSym*(typs: openArray[NimNode]): Archetype =
  for typ in typs:
    result.add TypeId(typeidFromSym(typ))
  result = result.sortedByIt(it.int).deduplicate(isSorted = true)


proc buildRuntimeArchetype*(tids: openArray[TypeId]): Archetype =
  result = @tids
  result.sort(proc(a, b: TypeId): int = cmp(a.int, b.int))
  result = result.deduplicate(isSorted = true)


proc newLit*(x: TypeId): NimNode =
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


# ======================
# --- type ids file ----
# ======================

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
