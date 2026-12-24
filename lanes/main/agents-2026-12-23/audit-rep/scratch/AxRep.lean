import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpExt
import LogicUnity.CrossRepo.RoadCrossRootMainBenchEnxCeil
import LogicUnity.CrossRepo.RoadCrossRootMainBenchCfxCeil
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for pre in ["Nrp", "CfxCeil", "EnxCeil"] do
    let mut n : Nat := 0
    let mut bad : Array (Name × Name) := #[]
    for (c, _) in env.constants.map₁.toList do
      if let some i := env.getModuleIdxFor? c then
        let m := toString env.header.moduleNames[i.toNat]!
        if (("LogicUnity.CrossRepo.RoadCrossRootMainBench" ++ pre).isPrefixOf m) then
         if !c.isInternal then
          n := n + 1
          for a in ← liftCoreM (collectAxioms c) do
            unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
    logInfo m!"{pre}: {n} declarations, other axioms: {bad}"
