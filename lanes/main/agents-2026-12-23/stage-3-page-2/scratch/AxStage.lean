import LogicUnity.CrossRepo.RoadCrossRootMainStageThreeLev
import LogicUnity.CrossRepo.RoadCrossRootMainStageThreeEx
import LogicUnity.CrossRepo.RoadCrossRootMainStageThreeCalc
open Lean Elab Command
/-! Axioms of all declarations of the three modules. -/
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut all : NameSet := {}
  for m in [`LogicUnity.CrossRepo.RoadCrossRootMainStageThreeLev, `LogicUnity.CrossRepo.RoadCrossRootMainStageThreeEx, `LogicUnity.CrossRepo.RoadCrossRootMainStageThreeCalc] do
    let some i := env.getModuleIdx? m | throwError "no module {m}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      n := n + 1
      for a in ← liftCoreM (collectAxioms c) do all := all.insert a
  logInfo m!"{n} declarations; axioms: {all.toList}"
