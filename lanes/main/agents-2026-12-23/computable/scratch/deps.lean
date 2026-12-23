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
run_cmd do
  let env ← getEnv
  let (_,_,a) := (go env ``Calc.Gen.nameCl *> go env ``Calc.Gen.tabS).run ({},#[])
  for (c,m) in a do logInfo m!"{c} | {m}"
