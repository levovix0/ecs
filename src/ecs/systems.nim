## Systems: `declare_ecs_system` / `ecs_system` let several procs be called as one, ordered by `before`/`after` constraints.
## This is probably a wrong idea of the systems, but regular procs already works great as systems, so this adds something.
## It is not recommended to use this module, as it may introduce non-obvious code ordering issues. Use regular procs instead.
import std/[macros, tables, macrocache, sequtils]
import ./core
import ./query

type
  SystemDef*[Run] = object
    name*: string
    before*: seq[string]
    after*: seq[string]
    run*: Run


proc resolveSystemOrder[Run](defs: seq[Run]): seq[pointer] =
  ## stable topological order for systems with before/after constraints
  let n = defs.len
  var orderIdxs: seq[int]
  if n == 0:
    return

  var nameToIdx = initTable[string, int]()
  for i, d in defs:
    if d.name.len > 0 and not nameToIdx.hasKey(d.name):
      nameToIdx[d.name] = i

  var edges = newSeq[seq[int]](n)
  var indeg = newSeq[int](n)

  for i, d in defs:
    for b in d.before:
      if nameToIdx.hasKey(b):
        let j = nameToIdx[b]
        edges[i].add j
        inc indeg[j]
    for a in d.after:
      if nameToIdx.hasKey(a):
        let j = nameToIdx[a]
        edges[j].add i
        inc indeg[i]

  var queue: seq[int]
  for i in 0..<n:
    if indeg[i] == 0:
      queue.add i

  var used = newSeq[bool](n)
  var qi = 0
  while qi < queue.len:
    let v = queue[qi]
    inc qi
    used[v] = true
    orderIdxs.add v
    for u in edges[v]:
      dec indeg[u]
      if indeg[u] == 0:
        queue.add u

  if orderIdxs.len < n:
    for i in 0..<n:
      if not used[i]:
        orderIdxs.add i

  result.setLen(orderIdxs.len)
  for i, idx in orderIdxs:
    result[i] = cast[pointer](defs[idx].run)


proc formalParamsFromSignature(signature: NimNode, rettype: NimNode): NimNode =
  result = nnkFormalParams.newTree(rettype)
  signature.expectKind {nnkCall, nnkObjConstr}

  for x in signature[1..^1]:
    # argname: argtype == argdefaultvalue
    if x.kind == nnkExprColonExpr and x.len == 2 and x[1].kind == nnkInfix and x[1].len == 3 and x[1][0].eqIdent("=="):
      result.add nnkIdentDefs.newTree(x[0], x[1][1], x[1][2])

    # argname: argtype
    elif x.kind == nnkExprColonExpr and x.len == 2:
      result.add nnkIdentDefs.newTree(x[0], x[1], newEmptyNode())

    # argname == argdefaultvalue
    elif x.kind == nnkInfix and x.len == 3 and x[0].eqIdent("=="):
      result.add nnkIdentDefs.newTree(x[1], newEmptyNode(), x[2])

    # argname = argdefaultvalue
    elif x.kind == nnkExprEqExpr and x.len == 2:
      result.add nnkIdentDefs.newTree(x[0], newEmptyNode(), x[1])

    else:
      error("unexpected syntax", x)


proc declare_ecs_system_impl(signature, rettype: NimNode): NimNode =
  let systemName = signature.repr
  if CacheTable("ecs systems").hasKey(systemName):
    error("The system with this signature was already declared", signature)

  let systemId = CacheTable("ecs systems").len
  let suffix = signature[0].strVal & "_" & $systemId

  let runType = ident("RunType_" & suffix)
  let systemDefs = ident("systemDefs_" & suffix)
  let w = ident("w")
  let runPtr = ident("runPtr")

  CacheTable("ecs systems")[systemName] = nnkPar.newTree(runType, systemDefs, rettype)

  let params = formalParamsFromSignature(signature, rettype)
  params.insert 1, nnkIdentDefs.newTree(w, bindSym("World"), newEmptyNode())
  var procParams = copy(params)

  if rettype.kind != nnkEmpty:
    procParams.add nnkIdentDefs.newTree(ident("result"), nnkVarTy.newTree(rettype), newEmptyNode())
    procParams[0] = newEmptyNode()

  let systemCall = newCall(
    nnkCast.newTree(runType, runPtr),
    procParams[1..^1].mapIt(it[0])
  )

  let proctype = nnkProcTy.newTree(
    procParams,
    nnkPragma.newTree(
      newIdentNode("nimcall")
    )
  )

  let procdef = nnkProcDef.newTree(
    nnkPostfix.newTree(
      ident("*"),
      signature[0]
    ),
    newEmptyNode(),
    newEmptyNode(),
    params,
    nnkPragma.newTree(
      newIdentNode("nimcall")
    ),
    newEmptyNode(),
    quote do:
      if not hasKey(`w`.systems, `systemId`):
        `w`.systems[`systemId`] = resolveSystemOrder(`systemDefs`)
      for `runPtr` in items(`w`.systems[`systemId`]):
        `systemCall`
  )

  quote do:
    type
      `runType`* = `proctype`
    var `systemDefs`*: seq[SystemDef[`runType`]] = @[]
    `procdef`

macro declare_ecs_system*(signature: untyped) =
  declare_ecs_system_impl(signature, newEmptyNode())

macro declare_ecs_system*(signature: untyped, rettype: untyped) =
  declare_ecs_system_impl(signature, rettype)


proc ecs_system_impl(signature, args, body: NimNode): NimNode =
  proc processBody(body: NimNode, before, after: var seq[string]): NimNode =
    result = newStmtList()
    for x in body:
      # before procId
      if x.kind in CallNodes and x.len == 2 and x[0].eqIdent("before"):
        before.add x[1].repr

      # after procId
      elif x.kind in CallNodes and x.len == 2 and x[0].eqIdent("after"):
        after.add x[1].repr

      else:
        result.add x

  result = newStmtList()

  let systemName = signature.repr
  if not CacheTable("ecs systems").hasKey(systemName):
    error("The system with this signature was not declared", signature)

  let info = CacheTable("ecs systems")[systemName]
  let runType = info[0]
  let systemDefs = info[1]
  let rettype = info[2]

  let procName = genSym(nskProc, "system_" & signature[0].strVal)

  let procId =
    # procId
    if args.kind == nnkIdent:
      args.strVal
    # (x: ComponentType).procId
    elif args.kind == nnkDotExpr and args.len == 2 and args[1].kind == nnkIdent:
      args[1].strVal
    # (x: ComponentType)
    else:
      args.repr

  let forEachArgs =
    # procId
    if args.kind == nnkIdent:
      newEmptyNode()
    # (x: ComponentType).procId
    elif args.kind == nnkDotExpr and args.len == 2 and args[1].kind == nnkIdent:
      args[0]
    # (x: ComponentType)
    else:
      args

  let params = formalParamsFromSignature(signature, newEmptyNode())
  params.insert 1, nnkIdentDefs.newTree(ident("w"), bindSym("World"), newEmptyNode())

  if rettype.kind != nnkEmpty:
    params.add nnkIdentDefs.newTree(ident("result"), nnkVarTy.newTree(rettype), newEmptyNode())

  var before, after: seq[string]

  var procBody = processBody(body, before, after)
  if forEachArgs.kind != nnkEmpty:
    procBody = newCall(bindSym("forEach"), ident("w"), forEachArgs, procBody)

  result.add nnkProcDef.newTree(
    procName,
    newEmptyNode(),
    newEmptyNode(),
    params,
    nnkPragma.newTree(
      newIdentNode("nimcall")
    ),
    newEmptyNode(),
    procBody
  )

  result.add quote do:
    add(`systemDefs`, SystemDef[`runType`](name: `procId`, before: `before`, after: `after`, run: `procName`))


macro ecs_system*(signature, body: untyped) =
  ecs_system_impl(signature, ident("anonimus"), body)

macro ecs_system*(signature, args, body: untyped) =
  ecs_system_impl(signature, args, body)
