import LogicUnity.CrossRepo.RoadCrossRootMain




import OpsLiftGap
import OpsLiftAnti
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mods := [`OpsLiftLaw,`OpsLiftStep,`OpsLiftUp,`OpsLiftMap,`OpsLiftEmb,`OpsLiftMain,`OpsLiftStat,`OpsLiftGap,`OpsLiftAnti]
  let mut n : Nat := 0; let mut none : Nat := 0; let mut bad := #[]
  for (c,_) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if mods.contains env.header.moduleNames[i.toNat]! && !c.isInternalDetail then
        n := n+1
        let ax ← Command.liftCoreM (collectAxioms c)
        if ax.isEmpty then none := none+1
        unless ax.all fun a => [``propext,``Classical.choice,``Quot.sound].contains a do bad := bad.push c
  logInfo m!"{n} declarations, {none} without axioms, bad: {bad}"
