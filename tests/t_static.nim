import std/[unittest, algorithm, hashes]
import ecs


type
  Layer {.ecsStatic.} = int
  LayerA {.ecsStatic.} = int
  LayerB {.ecsStatic.} = int
  Tag {.ecsStatic.} = string
  RichTag {.ecsStatic.} = object
    group: string
    priority: int
  DistLayer {.ecsStatic.} = distinct int
  Mode {.ecsStatic.} = enum
    mNormal, mDebug, mHidden
  GenTag[T] {.ecsStatic.} = object
    val: T
  CustomHashTag {.ecsStatic.} = object
    id: int
    note: string
  RefTag {.ecsStatic.} = ref object
    name: string
  EmptyStatic {.ecsStatic.} = object

proc `==`(a, b: DistLayer): bool {.borrow.}
proc `$`(a: DistLayer): string {.borrow.}

var trackedDestroys = 0

type
  TrackedStatic {.ecsStatic.} = object
    id: int
    payload: string

proc `=destroy`(x: TrackedStatic) =
  if x.payload.len > 0:
    inc trackedDestroys
  `=destroy`(x.payload)

proc `=copy`(dst: var TrackedStatic, src: TrackedStatic) =
  dst.id = src.id
  dst.payload = src.payload

proc hash(x: TrackedStatic): Hash =
  hash(x.id) !& hash(x.payload)

proc hash(x: CustomHashTag): Hash =
  hash(x.id)

declare_ecs_system collectOnLayer(target: Layer): seq[string]

ecs_system collectOnLayer(target: Layer), (Layer target, s: string):
  result.add s


test "prompt example — Layer and everyUnique":
  var world = World()

  world.add Layer 1, "Object1"
  world.add Layer 999, "Object2"

  var layer1Objs: seq[string]
  world.forEach (Layer 1, string):
    layer1Objs.add the string
  check layer1Objs == @["Object1"]

  var layer2Objs: seq[string]
  world.forEach (Layer 2, string):
    layer2Objs.add the string
  check layer2Objs.len == 0

  var allByLayer: seq[(Layer, string)]
  for layer in world.everyUnique(Layer):
    world.forEach (Layer layer, string):
      allByLayer.add (layer, the string)

  check allByLayer.len == 2
  check (Layer 1, "Object1") in allByLayer
  check (Layer 999, "Object2") in allByLayer

  # And after `.sorted` with explicit `Layer layer`
  var allSorted: seq[(Layer, string)]
  for layer in world.everyUnique(Layer).sorted:
    world.forEach (Layer layer, string):
      allSorted.add (Layer layer, the string)
  check allSorted == @[(Layer 1, "Object1"), (Layer 999, "Object2")]

  # Querying non-existent Layer 2 must not pollute everyUnique
  check world.everyUnique(Layer).sorted == @[Layer 1, Layer 999]


test "deduplication across multiple entities and archetypes":
  var w = World()
  w.add Layer 1, "a"
  w.add Layer 1, "b"
  w.add Layer 1, 42
  w.add Layer 1, "c", 100
  w.add Layer 5, "d"

  check w.everyUnique(Layer).sorted == @[Layer 1, Layer 5]

  var l1Strings: seq[string]
  w.forEach (Layer 1, s: string):
    l1Strings.add s
  check l1Strings.sorted == @["a", "b", "c"]


test "different ecsStatic aliases of same underlying type do not collide":
  var w = World()

  check typeid(LayerA 1) != typeid(LayerB 1)
  check typeid(LayerA 1) != typeid(LayerA 2)
  check typeid(LayerA 1) == typeid(LayerA 1)
  check typeid(LayerA 1) != typeid(int)
  check typeid(LayerA 1) != typeid(LayerA)

  let e = w.spawn(LayerA 1, LayerB 1, 1, "shared")
  w.add LayerA 2, "onlyA2"
  w.add LayerB 3, "onlyB3"

  check w.hasComponent(e, LayerA 1)
  check w.hasComponent(e, LayerB 1)
  check w.hasComponent(e, int)
  check w[e, LayerA 1] == LayerA 1
  check w[e, LayerB 1] == LayerB 1
  check w[e, int] == 1

  check w.everyUnique(LayerA).sorted == @[LayerA 1, LayerA 2]
  check w.everyUnique(LayerB).sorted == @[LayerB 1, LayerB 3]

  # Iterating LayerA and LayerB yields only their respective values
  var seenA: seq[string]
  for a in w.everyUnique(LayerA):
    w.forEach (LayerA a, s: string):
      seenA.add s
  check seenA.sorted == @["onlyA2", "shared"]

  var seenB: seq[string]
  for b in w.everyUnique(LayerB):
    w.forEach (LayerB b, s: string):
      seenB.add s
  check seenB.sorted == @["onlyB3", "shared"]


test "multiple values of same ecsStatic type on single entity":
  var w = World()
  let e = w.spawn(Layer 1, Layer 2, "multi")

  check w.hasComponent(e, Layer 1)
  check w.hasComponent(e, Layer 2)
  check not w.hasComponent(e, Layer 3)

  var hit1, hit2, hitBoth, hit3 = 0
  w.forEach (Layer 1, string): inc hit1
  w.forEach (Layer 2, string): inc hit2
  w.forEach (Layer 1, Layer 2, string): inc hitBoth
  w.forEach (Layer 3, string): inc hit3
  check hit1 == 1
  check hit2 == 1
  check hitBoth == 1
  check hit3 == 0

  # Duplicate identical static value in same spawn raises ValueError
  expect ValueError:
    discard w.spawn(Layer 1, Layer 1, "dup")


test "managed, distinct, enum, object, generic, ref, and custom-hash ecsStatic types":
  var w = World()

  # Managed string static type
  w.add Tag "enemy", "goblin"
  w.add Tag "enemy", "orc"
  w.add Tag "ally", "knight"
  check w.everyUnique(Tag).sorted == @[Tag "ally", Tag "enemy"]

  var enemies: seq[string]
  w.forEach (Tag "enemy", s: string):
    enemies.add s
  check enemies.sorted == @["goblin", "orc"]

  # Rich object with string field — direct iteration without wrapping type
  let r1 = RichTag(group: "ui", priority: 10)
  let r2 = RichTag(group: "world", priority: 1)
  w.add r1, "button"
  w.add r2, "tree"
  var uiItems: seq[string]
  w.forEach (RichTag(group: "ui", priority: 10), s: string):
    uiItems.add s
  check uiItems == @["button"]
  check w.everyUnique(RichTag).len == 2
  check r1 in w.everyUnique(RichTag)
  check r2 in w.everyUnique(RichTag)

  var richDirect: seq[(string, string)]
  for rt in w.everyUnique(RichTag):
    w.forEach (rt, s: string):
      richDirect.add (rt.group, s)
  check richDirect.len == 2
  check ("ui", "button") in richDirect
  check ("world", "tree") in richDirect

  # Distinct int — direct iteration without wrapping type
  w.add DistLayer 7, "d7"
  w.add DistLayer 8, "d8"
  var d7: seq[string]
  w.forEach (DistLayer 7, s: string):
    d7.add s
  check d7 == @["d7"]
  check w.everyUnique(DistLayer).len == 2
  check DistLayer(7) in w.everyUnique(DistLayer)
  check $(DistLayer 7) == "7"
  var distDirect: seq[string]
  for dl in w.everyUnique(DistLayer):
    w.forEach (dl, s: string):
      distDirect.add s
  check distDirect.sorted == @["d7", "d8"]

  # Enum
  w.add mDebug, "dbgItem"
  w.add mNormal, "normItem"
  var dbg: seq[string]
  w.forEach (mDebug, s: string):
    dbg.add s
  check dbg == @["dbgItem"]
  check w.everyUnique(Mode).len == 2

  # Generic static type
  w.add GenTag[int](val: 10), "gi10"
  w.add GenTag[string](val: "ten"), "gs10"
  var gi: seq[string]
  w.forEach (GenTag[int](val: 10), s: string):
    gi.add s
  check gi == @["gi10"]
  check w.everyUnique(GenTag[int]) == @[GenTag[int](val: 10)]
  check w.everyUnique(GenTag[string]) == @[GenTag[string](val: "ten")]

  # Custom hash (uses only id, ignores note)
  w.add CustomHashTag(id: 5, note: "first"), "ch1"
  var chFound: seq[string]
  w.forEach (CustomHashTag(id: 5, note: "different note"), s: string):
    chFound.add s
  check chFound == @["ch1"]

  # Ref object (pointer identity)
  let refA = RefTag(name: "same")
  let refB = RefTag(name: "same")
  w.add refA, "onA"
  w.add refB, "onB"
  var onA: seq[string]
  w.forEach (refA, s: string):
    onA.add s
  check onA == @["onA"]
  check w.everyUnique(RefTag).len == 2

  # Zero-sized / empty static object
  w.add EmptyStatic(), "empty"
  var emptyHits = 0
  w.forEach (EmptyStatic(), string):
    inc emptyHits
  check emptyHits == 1
  check w.everyUnique(EmptyStatic).len == 1


test "forEach queries — bindings, var, not, opt, has, the, or, defaults, side effects":
  var w = World()
  let e1 = w.spawn(Layer 1, "one")
  let e2 = w.spawn(Layer 2, "two")
  let e3 = w.spawn("none")
  discard (e1, e2, e3)

  # Named binding + mutable normal component + `the` on static value
  w.forEach (l: Layer 1, s: var string):
    check l == Layer 1
    check the(Layer 1) == Layer 1
    s = s & "!"
  check w[e1, string] == "one!"

  # Static-only query
  var staticOnlyCount = 0
  w.forEach (Layer 1):
    inc staticOnlyCount
  check staticOnlyCount == 1

  # `not` and `!`
  var notL1: seq[string]
  w.forEach (not Layer 1, s: string):
    notL1.add s
  check notL1.sorted == @["none", "two"]

  var bangL2: seq[string]
  w.forEach (!Layer 2, s: string):
    bangL2.add s
  check bangL2.sorted == @["none", "one!"]

  # `opt` + `has` + named optional binding
  var optRes: seq[(bool, Layer, string)]
  w.forEach (l: opt Layer 1, s: string):
    if has(Layer 1):
      optRes.add (true, l, s)
    else:
      optRes.add (false, Layer 0, s)
  check optRes.len == 3
  check (true, Layer 1, "one!") in optRes
  check (false, Layer 0, "two") in optRes
  check (false, Layer 0, "none") in optRes

  # Defaulted static binding
  var defRes: seq[(Layer, string)]
  w.forEach (l: (Layer 1) || Layer(-1), s: string):
    defRes.add (l, s)
  check defRes.len == 3
  check (Layer 1, "one!") in defRes
  check (Layer(-1), "two") in defRes
  check (Layer(-1), "none") in defRes

  # `or` / `|` union query and union binding with default
  var orStrings: seq[string]
  w.forEach ((Layer 1) or (Layer 2), s: string):
    orStrings.add s
  check orStrings.sorted == @["one!", "two"]

  var unionRes: seq[(Layer, string)]
  w.forEach (l: (Layer(1) | Layer(2)) || Layer(-1), s: string):
    unionRes.add (l, s)
  check unionRes.len == 3
  check (Layer 1, "one!") in unionRes
  check (Layer 2, "two") in unionRes
  check (Layer(-1), "none") in unionRes

  # Side-effecting static expression evaluated once per forEach
  var evalCount = 0
  proc getLayer1(): Layer =
    inc evalCount
    Layer 1
  w.forEach (getLayer1(), string):
    discard
  check evalCount == 1

  # Command syntax `has Layer 1` and `the Layer 1` without parens
  var cmdSyntaxHits = 0
  w.forEach (opt Layer 1, string):
    if has Layer 1:
      check (the Layer 1) == Layer 1
      inc cmdSyntaxHits
  check cmdSyntaxHits == 1

  # All-optional query and negated-only query
  var optAllCount = 0
  w.forEach (opt Layer 1):
    inc optAllCount
  check optAllCount == 3

  var notOnlyCount = 0
  w.forEach (not Layer 1):
    inc notOnlyCount
  check notOnlyCount == 2

  # Normal query `(string)` sees entities regardless of static components
  var allStrings: seq[string]
  w.forEach (s: string):
    allStrings.add s
  check allStrings.sorted == @["none", "one!", "two"]

  # Runtime duplicate static value in same query
  let a = 1
  let b = 1
  var dupQueryHits = 0
  w.forEach (Layer a, Layer b, string):
    inc dupQueryHits
  check dupQueryHits == 1

  # Block syntax `w.add:`
  w.add:
    Layer 44
    "blockAdded"
  var blockRes: seq[string]
  w.forEach (Layer 44, s: string):
    blockRes.add s
  check blockRes == @["blockAdded"]


test "update, respawn, despawn, tombstones, and everyUnique lifecycle":
  var w = World()
  let e1 = w.spawn(Layer 1, Tag "alpha", "e1")
  let e2 = w.spawn(Layer 1, Tag "beta", "e2")
  let e3 = w.spawn(Layer 2, Tag "alpha", "e3")

  check w.everyUnique(Layer).sorted == @[Layer 1, Layer 2]
  check w.everyUnique(Tag).sorted == @[Tag "alpha", Tag "beta"]

  # Move e1 from Layer 1 to Layer 3 and add int component
  w.update e1:
    remove Layer 1
    add Layer 3
    add 777

  check not w.hasComponent(e1, Layer 1)
  check w.hasComponent(e1, Layer 3)
  check w.hasComponent(e1, Tag "alpha")
  check w[e1, int] == 777
  check w[e1, string] == "e1"
  check w.everyUnique(Layer).sorted == @[Layer 1, Layer 2, Layer 3]

  # Idempotent add of existing static component
  w.update e1:
    add Layer 3
  check w.hasComponent(e1, Layer 3)
  check w[e1, string] == "e1"

  # Remove Layer 1 from e2 -> Layer 1 now has 0 live entities
  w.update e2:
    remove Layer 1
  check w.everyUnique(Layer).sorted == @[Layer 2, Layer 3]

  # Respawn e3 onto Layer 1 again (reusing empty archetype!)
  w.respawn(e3, Layer 1, Tag "gamma", "e3_new")
  check w.everyUnique(Layer).sorted == @[Layer 1, Layer 3]
  check w.everyUnique(Tag).sorted == @[Tag "alpha", Tag "beta", Tag "gamma"]
  check w[e3, string] == "e3_new"

  # Despawn during forEach (tombstone path) + everyUnique inside forEach
  var layersDuringLoop: seq[Layer]
  w.forEach (id: EntityId, Layer 3, string):
    w.despawn id
    layersDuringLoop = w.everyUnique(Layer).sorted
  check layersDuringLoop == @[Layer 1]
  check not w.isAlive(e1)
  check w.everyUnique(Layer) == @[Layer 1]

  # Update during forEach (tombstone moveOut path) with managed Tag
  w.forEach (id: EntityId, Layer 1, Tag "gamma"):
    w.update id:
      remove Layer 1
      add Layer 9
  check w.everyUnique(Layer) == @[Layer 9]
  check w.hasComponent(e3, Tag "gamma")
  check w[e3, Tag "gamma"] == Tag "gamma"

  # Safe mutation during `for layer in world.everyUnique(Layer)`
  w.add Layer 10, "ten"
  for layer in w.everyUnique(Layer):
    w.add Layer(int(layer) + 100), "spawned"
  check w.everyUnique(Layer).sorted == @[Layer 9, Layer 10, Layer 109, Layer 110]

  # Moving layer to the SAME layer at runtime (`remove oldL; add newL` where oldL == newL)
  let sameOld = Layer 9
  let sameNew = Layer 9
  w.update e3:
    remove sameOld
    add sameNew
  check w.hasComponent(e3, Layer 9)
  check w[e3, string] == "e3_new"

  # Removing a static value the entity does not have is a clean no-op
  w.update e3:
    remove Layer 99999
  check w.hasComponent(e3, Layer 9)

  # Respawn into the exact same archetype (outside and inside forEach)
  w.respawn(e3, Layer 9, Tag "gamma", "e3_same_arh")
  check w[e3, string] == "e3_same_arh"
  check w.hasComponent(e3, Layer 9)
  var didRespawn = false
  w.forEach (id: EntityId, Layer 9, Tag "gamma"):
    if id == e3 and not didRespawn:
      didRespawn = true
      w.respawn(id, Layer 9, Tag "gamma", "e3_inside_foreach")
  check w[e3, string] == "e3_inside_foreach"
  check w.everyUnique(Layer).sorted == @[Layer 9, Layer 10, Layer 109, Layer 110]


test "clone and teleportClone with trivial and managed ecsStatic":
  var w1 = World()
  var w2 = World()

  let src = w1.spawn(Layer 42, Tag "hero", "alice")
  # Also test clone after update (verifies copy proc preserved across update)
  w1.update src:
    add 99
  let c = w1.clone(src)

  check w1.isAlive(c)
  check c != src
  check w1.hasComponent(c, Layer 42)
  check w1.hasComponent(c, Tag "hero")
  check w1[c, string] == "alice"
  check w1[c, int] == 99

  w1.despawn src
  check w1.isAlive(c)
  check w1.everyUnique(Layer) == @[Layer 42]
  check w1.everyUnique(Tag) == @[Tag "hero"]

  let tele = w2.teleportClone(w1, c)
  check w2.isAlive(tele)
  check w2.hasComponent(tele, Layer 42)
  check w2.hasComponent(tele, Tag "hero")
  check w2[tele, string] == "alice"
  check w2[tele, int] == 99
  check w2.everyUnique(Layer) == @[Layer 42]
  check w2.everyUnique(Tag) == @[Tag "hero"]

  # Despawning in w1 does not affect w2
  w1.despawn c
  check w1.everyUnique(Layer).len == 0
  check w2.everyUnique(Layer) == @[Layer 42]
  check w2.everyUnique(Tag) == @[Tag "hero"]


test "anonymous tuple unpacking with ecsStatic":
  var w = World()
  let tup = (Layer 1, "base")

  let e1 = w.spawn tup
  check w.hasComponent(e1, Layer 1)
  check w[e1, string] == "base"

  # Adding different static value alongside tuple keeps BOTH
  let e2 = w.spawn(tup, Layer 2)
  check w.hasComponent(e2, Layer 1)
  check w.hasComponent(e2, Layer 2)
  check w[e2, string] == "base"

  # Overriding string component while keeping static from tuple
  let e3 = w.spawn(tup, "override")
  check w.hasComponent(e3, Layer 1)
  check w[e3, string] == "override"

  # Overriding identical static value from another group succeeds
  let e4 = w.spawn(tup, Layer 1)
  check w.hasComponent(e4, Layer 1)
  check w[e4, string] == "base"


test "appendComponentIf, removeComponentIf, archetype, and ecs_system":
  var w = World()
  let e1 = w.spawn("a")
  let e2 = w.spawn(Layer 7, "b")
  let e3 = w.spawn(123)

  w.appendComponentIf(Layer 7, string)
  check w.hasComponent(e1, Layer 7)
  check w.hasComponent(e2, Layer 7)
  check not w.hasComponent(e3, Layer 7)

  check w.collectOnLayer(Layer 7).sorted == @["a", "b"]
  check w.collectOnLayer(Layer 8).len == 0

  w.removeComponentIf(Layer 7, string)
  check not w.hasComponent(e1, Layer 7)
  check not w.hasComponent(e2, Layer 7)
  check w.everyUnique(Layer).len == 0

  let a1 = archetype(Layer 1, string)
  let a2 = archetype(string, Layer 1)
  let a3 = archetype(Layer 2, string)
  check a1 == a2
  check a1 != a3


test "compile-time safety checks for ecsStatic":
  var w = World()
  let e = w.spawn(Layer 1, "x")

  let bareQuery = compiles:
    w.forEach (Layer, string):
      discard
  check not bareQuery

  let varStatic = compiles:
    w.forEach (l: var Layer 1, string):
      discard
  check not varStatic

  let mutThe = compiles:
    w.forEach (Layer 1, string):
      the(Layer 1) = Layer 2
  check not mutThe

  let mutBind = compiles:
    w.forEach (l: Layer 1, string):
      l = Layer 2
  check not mutBind

  check not compiles(w[e, Layer 1] = Layer 2)
  check not compiles(w[e, Layer])
  check not compiles(w.hasComponent(e, Layer))

  let bareRemove = compiles:
    w.update e:
      remove Layer
  check not bareRemove

  check not compiles(w.everyUnique(int))
  check not compiles(archetype(Layer, string))


test "singleton storage and ORC destructor cleanup for managed ecsStatic":
  trackedDestroys = 0
  block:
    var w = World()
    var w2 = World()
    let tag = TrackedStatic(id: 1, payload: "shared-static")
    var ids: seq[EntityId]
    for i in 0..<50:
      ids.add w.spawn(tag, i)

    # Only 1 singleton copy stored in the archetype (not 50)
    let arh = w.entities[entityIndex(ids[0])].archetype
    var staticCap = -1
    for comp in w.archetypes[arh].components.mitems:
      if comp.baseTyp == typeid(TrackedStatic):
        staticCap = comp.cap
        check comp.len == 50
    check staticCap == 1

    # Clone, update, teleportClone, despawn
    let c = w.clone(ids[0])
    w.update c:
      add "extra"
    let tele = w2.teleportClone(w, c)
    check w2[tele, TrackedStatic(id: 1, payload: "shared-static")].payload == "shared-static"

    for id in ids:
      w.despawn id
    w.despawn c
    w2.despawn tele
    check w.everyUnique(TrackedStatic).len == 0
    check w2.everyUnique(TrackedStatic).len == 0

  # After block exits, all singleton records across the 3 archetypes (w base, w+extra, w2+extra)
  # plus local `tag` were destroyed cleanly
  check trackedDestroys >= 4
