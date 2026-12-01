## Entity component system.
##
## Public entry point: the implementation lives in loosely coupled submodules
## under `ecs/`, each of them depending only on the modules listed above it:
##
## - `core` — types, `ComponentRecord` memory hooks, type-erased storage primitives
## - `macro_utils` — `NimNode` helpers for the code-generating macros (internal)
## - `typeid` — `typeid`, `{.ecsStatic.}`, type id registry, `Archetype` construction
## - `component` — per-type `ComponentRecord` handlers, `addToRecord`
## - `access` — random access (`w[e, T]`, `hasComponent`), `everyUnique`
## - `world` — entity lifecycle: `spawn`/`add`/`respawn`/`despawn`/`clone`
## - `query` — `forEach`
## - `update` — `update`, `appendComponentIf`, `removeComponentIf`
## - `systems` — `declare_ecs_system`, `ecs_system`
import std/tables
import ecs/[core, typeid, component, access, world, query, update, systems]
export core, typeid, component, access, world, query, update, systems
export tables.hasKey, tables.`[]`
