import LogicUnity.CrossRepo.RoadCrossRootOpsCountFour
import LogicUnity.CrossRepo.RoadCrossRootOpsCountNf
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for m in [`LogicUnity.CrossRepo.RoadCrossRootOpsCount,`LogicUnity.CrossRepo.RoadCrossRootOpsCountFour,`LogicUnity.CrossRepo.RoadCrossRootOpsCountNf] do
    let some i := env.getModuleIdx? m | throwError "no module"
    for c in env.header.moduleData[i]!.constNames do
      n := n+1
      for a in ← liftCoreM (collectAxioms c) do
        unless a ∈ [``propext,``Classical.choice,``Quot.sound] do logError m!"{c}: {a}"
  logInfo m!"{n} constants, only the three axioms unless an error is shown"
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms Count.four_rows
#print axioms Count.four_out
#print axioms Count.least_out
#check @Count.four_rows
#check @Count.least_out
#check @Count.tapes_iff
#print Count.out4
