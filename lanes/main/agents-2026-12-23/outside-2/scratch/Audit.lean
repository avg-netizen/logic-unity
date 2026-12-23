import LogicUnity.CrossRepo.RoadCrossRootOpsCountLoose
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for m in [`LogicUnity.CrossRepo.RoadCrossRootOpsCountForm,`LogicUnity.CrossRepo.RoadCrossRootOpsCountLoose] do
    let mut n : Nat := 0
    let some i := env.getModuleIdx? m | throwError "no module"
    for c in env.header.moduleData[i]!.constNames do
      n := n+1
      for a in ← liftCoreM (collectAxioms c) do
        unless a ∈ [``propext,``Classical.choice,``Quot.sound] do logError m!"{c}: {a}"
    logInfo m!"{m}: {n} constants, only the three axioms unless an error is shown"
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#check @Count.fold_split
#check @Count.M_begin
#check @Count.kept_or
#check @Count.forms
#check @Count.completed_stable
#check @Count.completed_eq
#check @Count.holds_out
#check @Count.stays_holds
#check @Count.holds_completed
#check @Count.three_spec
#check @Count.three_fail
#check @Count.loose_out
#check @Count.loose_count
#print axioms Count.holds_out
#print axioms Count.loose_out
