import LogicUnity.CrossRepo.RoadWeakBaseNtySen
import Lean
/-! axioms of all theorems of the three modules, in one list -/
open Lean
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0; let mut ax : Array Name := #[]
  for m in [`LogicUnity.CrossRepo.RoadWeakBaseNtyIso, `LogicUnity.CrossRepo.RoadWeakBaseNtyOm, `LogicUnity.CrossRepo.RoadWeakBaseNtySen] do
    let some i := env.getModuleIdx? m | throwError "{m}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      n := n + 1
      for a in (← Elab.Command.liftCoreM (collectAxioms c)) do
        unless ax.contains a do ax := ax.push a
  logInfo m!"{n} declarations, axioms {ax}"
