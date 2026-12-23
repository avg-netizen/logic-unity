import LogicUnity.CrossRepo.RoadCrossRootMainOpen
import LogicUnity.CrossRepo.BOPathPrimitiveWalk
open Lean Elab Command LogicUnity.CrossRepo.RoadCrossRoot
/-- constants of type-valued/data definitions below a program, in dependency order -/
partial def go (env : Environment) (c : Name) : StateM (NameSet × Array (Name × Name)) Unit := do
  let (s,_) ← get
  if s.contains c then return
  modify fun (s,a) => (s.insert c,a)
  let some i := env.find? c | return
  let mod := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  let m := mod.getD .anonymous
  unless m.getRoot == `LogicUnity do return
  if i.isTheorem then return
  if let some v := i.value? then
    for d in v.getUsedConstants do go env d
  modify fun (s,a) => (s,a.push (c,m))
def isRec (env : Environment) (c : Name) : Bool :=
  match env.find? (c ++ `eq_def) with
  | _ => (env.contains (c ++ `_f)) || (env.contains (c ++ `_unary)) || (env.contains (c ++ `_mutual)) || (env.contains (c ++ `induct))
run_cmd liftTermElabM do
  let env ← getEnv
  let (_,_,a) := (go env ``Calc.Gen.nameCl *> go env ``Calc.Gen.tabS).run ({},#[])
  let mut out : String := ""
  for (c,m) in a do
    let some i := env.find? c | continue
    if let .inductInfo v := i then
      out := out ++ s!"TYPE {c} | {m} | {v.ctors} rec={v.isRec}\n"
    if let .defnInfo v := i then
      if (← Meta.isMatcher c) || c.isInternal || c.isInternalDetail || isAuxRecursor env c || isNoConfusion env c then continue
      let ho ← Meta.forallTelescopeReducing v.type fun xs _ => xs.anyM fun x => do
        let t ← Meta.whnf (← Meta.inferType x)
        if t.isForall && !(← Meta.isProp t) then return true else return false
      let pf ← Meta.forallTelescope v.type fun xs _ => xs.anyM fun x => do Meta.isProof x
      let ty ← Meta.ppExpr v.type
      let r := isRec env c
      out := out ++ s!"DEF {c} | {m} |{if r then " REC" else ""}{if ho then " HO" else ""}{if pf then " PF" else ""}{if v.safety == .unsafe then " UNSAFE" else ""} | {toString ty |>.replace "\n" " "}\n"
  IO.FS.writeFile "cone.txt" out
