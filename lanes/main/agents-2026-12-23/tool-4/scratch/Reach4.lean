import LogicUnity.CrossRepo.RoadCrossRootToolMain
/-! Which definitions does the program of the tool reach? Values of definitions are followed; proofs (theorems) are not run and not followed. -/
open Lean LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
partial def reach (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  let mut seen := seen.insert n
  match env.find? n with
  | some (.defnInfo d) => for m in d.value.getUsedConstants do seen := reach env m seen
  | some (.opaqueInfo d) => for m in d.value.getUsedConstants do seen := reach env m seen
  | _ => pure ()
  return seen
run_meta do
  let r := reach (← getEnv) ``Tool.Cli.main {}
  logInfo m!"constants reached: {r.toList.length}"
  for n in [``descT, ``askF, ``askB, ``leafK, ``valP, ``Wide.rdX, ``Wide.rdF, ``Wide.valW, ``Wide.valWF, ``Wide.leafWB, ``Wide.leafWBF, ``Wide.leafA, ``Wide.canonW, ``cmpC, ``Wide.cmpJ, ``stopT, ``runK, ``stepsK, ``Tool.stopF, ``Tool.runL] do
    logInfo m!"{n}: {if r.contains n then "reached" else "not reached"}"
