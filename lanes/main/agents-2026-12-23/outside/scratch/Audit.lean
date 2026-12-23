import LogicUnity.CrossRepo.RoadCrossRootOpsCountStay
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let some i := env.getModuleIdx? `LogicUnity.CrossRepo.RoadCrossRootOpsCountStay | throwError "no module"
  for c in env.header.moduleData[i]!.constNames do
    n := n+1
    for a in ← liftCoreM (collectAxioms c) do
      unless a ∈ [``propext,``Classical.choice,``Quot.sound] do logError m!"{c}: {a}"
  logInfo m!"{n} constants, only the three axioms unless an error is shown"
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms Count.stays_out
#print axioms Count.loose_spec
#check @Count.stays_out
#check @Count.four_stay
#check @Count.outFour_out
#check @Count.begin_134
#check @Count.loose_spec
