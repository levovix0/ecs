## Internal helpers for inspecting `NimNode`s.
import std/macros


proc getRuntimeTypeInst*(typ: NimNode): NimNode =
  result = typ.getTypeInst
  while true:
    if result.kind == nnkBracketExpr and result[0].kind in {nnkIdent, nnkSym} and result[0].strVal.eqIdent("typedesc"):
      result = result[1]
    if result.kind == nnkVarTy and result.len == 1:
      result = result[0]
    else:
      break


proc isTypeDescNode*(x: NimNode): bool =
  let ti = x.getTypeInst
  ti.kind == nnkBracketExpr and ti.len >= 2 and
    ti[0].kind in {nnkIdent, nnkSym} and ti[0].strVal.eqIdent("typedesc")


proc isEcsStaticType*(typNode: NimNode): bool =
  var sym = typNode
  if sym.kind == nnkBracketExpr and sym.len > 0:
    sym = sym[0]
  if sym.kind != nnkSym:
    return false
  let impl = sym.getImpl
  if impl.kind == nnkTypeDef and impl[0].kind == nnkPragmaExpr:
    let pragmas = impl[0][1]
    for p in pragmas:
      if p.kind in {nnkSym, nnkIdent} and p.strVal.eqIdent("ecsStatic"):
        return true
      elif p.kind == nnkDotExpr and p.len == 2 and
           p[1].kind in {nnkSym, nnkIdent} and p[1].strVal.eqIdent("ecsStatic"):
        return true
  false


proc isEcsStaticValue*(x: NimNode): bool =
  not isTypeDescNode(x) and isEcsStaticType(x.getRuntimeTypeInst)


proc eqIdent*(x: NimNode, idents: varargs[string]): bool =
  result = false
  for ident in idents:
    if macros.eqIdent(x, ident):
      return true
