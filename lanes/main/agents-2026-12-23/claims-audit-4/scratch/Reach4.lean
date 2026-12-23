import LogicUnity.CrossRepo.RoadCrossRootToolMain
/-! Like `tape-tool/scratch/Reach.lean`, but the bodies of `partial` definitions are followed too (they are in `<name>._unsafe_rec`). -/
open Lean LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
partial def reach (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  let mut seen := seen.insert n
  match env.find? n with
  | some (.defnInfo d) => for m in d.value.getUsedConstants do seen := reach env m seen
  | some (.opaqueInfo d) => for m in d.value.getUsedConstants do seen := reach env m seen
  | _ => pure ()
  let u := Compiler.mkUnsafeRecName n
  if env.contains u then seen := reach env u seen
  return seen
run_meta do
  let env ← getEnv
  let r := reach env ``Tool.Cli.main {}
  let b := r.toList.filter fun n => (Compiler.isUnsafeRecName? n).isSome
  logInfo m!"constants reached: {r.toList.length}, bodies of partial definitions among them: {b.length}; body of readTape: {r.contains (Compiler.mkUnsafeRecName ``Tool.Cli.readTape)}"
  for n in [``descT, ``treeT, ``treeF, ``canonF, ``canonS, ``cov, ``leafF, ``askF, ``gapT, ``lowTm, ``leafK, ``clauseK, ``treeG, ``Tool.fastD, ``readD, ``clQ, ``tapeS, ``askB] do
    logInfo m!"{n}: {if r.contains n then "reached" else "not reached"}"
