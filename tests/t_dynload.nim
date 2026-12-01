import unittest, ecs
import std/[dynlib, os]

const soPath = currentSourcePath().parentDir() / "plugin_trivial.so"

type
  TrivialyCopyable* = object
    x*, y*: int32
  PluginLayer* {.ecsStatic.} = int


test ".so unload safe for trivially copyable components":
  var w = World()

  let lib = loadLib(soPath)
  doAssert lib != nil, "plugin_trivial.so not found at " & soPath & "; build via 'nimble test'"

  let pluginSpawn = cast[proc(w: World): EntityId {.nimcall.}](symAddr(lib, "pluginSpawn"))
  let pluginSpawnStatic = cast[proc(w: World): EntityId {.nimcall.}](symAddr(lib, "pluginSpawnStatic"))
  doAssert pluginSpawn != nil
  doAssert pluginSpawnStatic != nil

  let eid = pluginSpawn(w)
  let eidStatic = pluginSpawnStatic(w)
  check w.isAlive(eid)
  check w.isAlive(eidStatic)
  check w[eid, TrivialyCopyable] == TrivialyCopyable(x: 10, y: 20)
  check w.hasComponent(eidStatic, PluginLayer 5)
  check w[eidStatic, TrivialyCopyable] == TrivialyCopyable(x: 30, y: 40)

  unloadLib(lib)
  check w[eid, TrivialyCopyable] == TrivialyCopyable(x: 10, y: 20)
  check w.everyUnique(PluginLayer) == @[PluginLayer 5]
  var seen = 0
  w.forEach (PluginLayer 5, tc: TrivialyCopyable):
    check tc == TrivialyCopyable(x: 30, y: 40)
    inc seen
  check seen == 1

  let cloned = w.clone(eidStatic)
  check w.hasComponent(cloned, PluginLayer 5)

  w.despawn(eid)
  w.despawn(eidStatic)
  w.despawn(cloned)
  compactAllTombstones(w)
  check not w.isAlive(eid)
  check not w.isAlive(eidStatic)
  check not w.isAlive(cloned)
  check w.everyUnique(PluginLayer).len == 0
