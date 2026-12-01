## Bridges concrete Nim types and the type-erased `ComponentRecord` storage from `ecs/core`:
## generates the per-type trace/destroy/remove/moveOut/copy handlers for a component type and appends typed values to a record.
import std/[macros, typetraits]
import ./core
import ./macro_utils
import ./typeid


proc doTraceElem[T](x: var T, env: pointer) {.inline.} =
  `=trace`(x, env)

proc doDestroyElem[T](x: var T) {.inline.} =
  `=destroy`(x)


proc genComponentRecordObj(typ: NimNode, tid: NimNode, baseTid: NimNode, isStatic: bool): NimNode {.compileTime.} =
  ## `baseTid` must be an expression of type `TypeId`; it is ignored unless `isStatic`
  if not isStatic:
    let trivialBranch = nnkObjConstr.newTree(
      bindSym("ComponentRecord"),
      nnkExprColonExpr.newTree(ident("elementSize"), newCall(bindSym("sizeof"), typ)),
      nnkExprColonExpr.newTree(ident("typ"), tid),
    )

    let fullBranch = nnkObjConstr.newTree(
      bindSym("ComponentRecord"),
      nnkExprColonExpr.newTree(ident("elementSize"), newCall(bindSym("sizeof"), typ)),
      nnkExprColonExpr.newTree(ident("typ"), tid),

      # trace*: proc(rec: ptr ComponentRecord, env: pointer) {.nimcall.}
      nnkExprColonExpr.newTree(
        ident("trace"), (quote do:
          proc(rec: ptr ComponentRecord, env: pointer) {.nimcall.} =
            let srcArr = cast[ptr UncheckedArray[`typ`]](rec.data)
            var i = 0
            while i < rec.len:
              doTraceElem(srcArr[][i], env)
              inc i
        )
      ),
      # destroy*: proc(rec: ptr ComponentRecord) {.nimcall.}
      nnkExprColonExpr.newTree(
        ident("destroy"), (quote do:
          proc(rec: ptr ComponentRecord) {.nimcall.} =
            let srcArr = cast[ptr UncheckedArray[`typ`]](rec.data)
            var i = 0
            while i < rec.len:
              doDestroyElem(srcArr[][i])
              inc i
            if rec.data != nil: dealloc(rec.data)
            rec.data = nil; rec.len = 0; rec.cap = 0
        )
      ),
      # remove*: proc(rec: ptr ComponentRecord, i: int, dst: ptr ComponentRecord) {.nimcall.}
      nnkExprColonExpr.newTree(
        ident("remove"), (quote do:
          proc(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.} =
            let srcArr = cast[ptr UncheckedArray[`typ`]](rec.data)
            if moveTo != nil:
              let dst = moveTo
              compRecEnsureCap(dst, dst.len + 1)
              cast[ptr UncheckedArray[`typ`]](dst.data)[][dst.len] = move srcArr[][i]
              dst.len += 1
            if i != rec.len - 1: srcArr[][i] = move srcArr[][rec.len - 1]
            doDestroyElem(srcArr[][rec.len - 1])
            rec.len -= 1
        )
      ),
      # moveOut*: proc(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.}
      nnkExprColonExpr.newTree(
        ident("moveOut"), (quote do:
          proc(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.} =
            let srcArr = cast[ptr UncheckedArray[`typ`]](rec.data)
            if moveTo != nil:
              let dst = moveTo
              compRecEnsureCap(dst, dst.len + 1)
              cast[ptr UncheckedArray[`typ`]](dst.data)[][dst.len] = move srcArr[][i]
              dst.len += 1
        )
      ),
      # copy*: proc(rec: ptr ComponentRecord, i: int, dst: ptr ComponentRecord) {.nimcall.}
      nnkExprColonExpr.newTree(
        ident("copy"), (quote do:
          proc(rec: ptr ComponentRecord, srcIdx: int, dst: ptr ComponentRecord) {.nimcall.} =
            compRecEnsureCap(dst, dst.len + 1)
            cast[ptr UncheckedArray[`typ`]](dst.data)[][dst.len] =
              cast[ptr UncheckedArray[`typ`]](rec.data)[][srcIdx]
            dst.len += 1
        )
      ),
    )

    let trivialCond = newCall(bindSym("supportsCopyMem"), nnkBracketExpr.newTree(ident("typedesc"), typ))
    result = nnkWhenStmt.newTree(
      nnkElifBranch.newTree(trivialCond, trivialBranch),
      nnkElse.newTree(fullBranch)
    )
  else:
    let baseTidNode = newCall(bindSym("TypeId"), baseTid)
    let trivialBranch = nnkObjConstr.newTree(
      bindSym("ComponentRecord"),
      nnkExprColonExpr.newTree(ident("elementSize"), newCall(bindSym("sizeof"), typ)),
      nnkExprColonExpr.newTree(ident("typ"), tid),
      nnkExprColonExpr.newTree(ident("baseTyp"), baseTidNode),
    )

    let fullBranch = nnkObjConstr.newTree(
      bindSym("ComponentRecord"),
      nnkExprColonExpr.newTree(ident("elementSize"), newCall(bindSym("sizeof"), typ)),
      nnkExprColonExpr.newTree(ident("typ"), tid),
      nnkExprColonExpr.newTree(ident("baseTyp"), baseTidNode),

      nnkExprColonExpr.newTree(
        ident("trace"), (quote do:
          proc(rec: ptr ComponentRecord, env: pointer) {.nimcall.} =
            if rec.cap > 0 and rec.data != nil:
              let srcArr = cast[ptr UncheckedArray[`typ`]](rec.data)
              doTraceElem(srcArr[][0], env)
        )
      ),
      nnkExprColonExpr.newTree(
        ident("destroy"), (quote do:
          proc(rec: ptr ComponentRecord) {.nimcall.} =
            if rec.cap > 0 and rec.data != nil:
              let srcArr = cast[ptr UncheckedArray[`typ`]](rec.data)
              doDestroyElem(srcArr[][0])
            if rec.data != nil: dealloc(rec.data)
            rec.data = nil; rec.len = 0; rec.cap = 0
        )
      ),
      nnkExprColonExpr.newTree(
        ident("remove"), (quote do:
          proc(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.} =
            if moveTo != nil:
              if moveTo.cap == 0:
                moveTo.data = alloc0(max(sizeof(`typ`), 1))
                cast[ptr UncheckedArray[`typ`]](moveTo.data)[][0] =
                  cast[ptr UncheckedArray[`typ`]](rec.data)[][0]
                moveTo.cap = 1
              moveTo.len += 1
            rec.len -= 1
        )
      ),
      nnkExprColonExpr.newTree(
        ident("moveOut"), (quote do:
          proc(rec: ptr ComponentRecord, i: int, moveTo: ptr ComponentRecord) {.nimcall.} =
            if moveTo != nil:
              if moveTo.cap == 0:
                moveTo.data = alloc0(max(sizeof(`typ`), 1))
                cast[ptr UncheckedArray[`typ`]](moveTo.data)[][0] =
                  cast[ptr UncheckedArray[`typ`]](rec.data)[][0]
                moveTo.cap = 1
              moveTo.len += 1
        )
      ),
      nnkExprColonExpr.newTree(
        ident("copy"), (quote do:
          proc(rec: ptr ComponentRecord, srcIdx: int, dst: ptr ComponentRecord) {.nimcall.} =
            if dst.cap == 0:
              dst.data = alloc0(max(sizeof(`typ`), 1))
              cast[ptr UncheckedArray[`typ`]](dst.data)[][0] =
                cast[ptr UncheckedArray[`typ`]](rec.data)[][0]
              dst.cap = 1
            dst.len += 1
        )
      ),
    )

    let trivialCond = newCall(bindSym("supportsCopyMem"), nnkBracketExpr.newTree(ident("typedesc"), typ))
    result = nnkWhenStmt.newTree(
      nnkElifBranch.newTree(trivialCond, trivialBranch),
      nnkElse.newTree(fullBranch)
    )


macro recordFactories: untyped =
  ## per-type record builders
  let tid = genSym(nskParam, "tid")
  let tidStatic = genSym(nskParam, "tid")
  let normal = genComponentRecordObj(ident"T", tid, newLit(0), false)
  let ecsStatic = genComponentRecordObj(ident"T", tidStatic, ident"BaseTid", true)
  quote do:
    proc componentRecordFor*[T](`tid`: TypeId): ComponentRecord {.nimcall, raises: [].} =
      `normal`

    proc ecsStaticComponentRecordFor*[T; BaseTid: static int](`tidStatic`: TypeId): ComponentRecord {.nimcall, raises: [].} =
      `ecsStatic`

recordFactories()


macro componentRecordConstructorFromSym*(x: typed): ComponentRecord =
  newCall(
    nnkBracketExpr.newTree(bindSym("componentRecordFor"), x.getRuntimeTypeInst),
    newCall(bindSym("TypeId"), newLit(typeidFromSym(x)))
  )


macro componentRecordFactoryFromSym*(x: typed): untyped =
  ## `proc(tid: TypeId): ComponentRecord {.nimcall.}` for the type of `x`
  let typ = x.getRuntimeTypeInst
  if isEcsStaticType(typ):
    nnkBracketExpr.newTree(bindSym("ecsStaticComponentRecordFor"), typ, newLit(typeidFromSym(x)))
  else:
    nnkBracketExpr.newTree(bindSym("componentRecordFor"), typ)


proc addToRecord*[T](wc: var ComponentRecord, val: T) =
  if wc.baseTyp != TypeId(0):
    if wc.cap == 0:
      wc.data = alloc0(max(sizeof(T), 1))
      cast[ptr UncheckedArray[T]](wc.data)[][0] = val
      wc.cap = 1
    wc.len += 1
  else:
    compRecEnsureCap(wc.addr, wc.len + 1)
    cast[ptr T](cast[int](wc.data) + wc.len * sizeof(T))[] = val
    wc.len += 1
