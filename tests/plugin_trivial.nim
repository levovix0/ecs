import ecs

type
  TrivialyCopyable* = object
    x*, y*: int32
  PluginLayer* {.ecsStatic.} = int

proc pluginSpawn*(w: World): EntityId {.exportc, dynlib.} =
  w.spawn(TrivialyCopyable(x: 10, y: 20))

proc pluginSpawnStatic*(w: World): EntityId {.exportc, dynlib.} =
  w.spawn(PluginLayer 5, TrivialyCopyable(x: 30, y: 40))
