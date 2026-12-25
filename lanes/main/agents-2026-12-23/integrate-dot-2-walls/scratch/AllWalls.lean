import LogicUnity.CrossRepo.RoadWalls3FirstRoof
open LogicUnity.CrossRepo.DotWalls3Transfinite LogicUnity.CrossRepo.RoadWalls3FirstRoof
-- all constants of the 30 modules and of ours: which axioms they use
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut mods : Nat := 0; let mut n : Nat := 0; let mut bad : Array Name := #[]
  for (m, i) in env.header.moduleNames.zipIdx do
    let s := m.toString
    if (s.splitOn "DotWalls3Transfinite").length > 1 || (s.splitOn "RoadWalls3FirstRoof").length > 1 then
      mods := mods + 1
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        let ax ← liftCoreM (collectAxioms c)
        if ax.any (fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound) then bad := bad.push c
  logInfo m!"modules {mods} constants {n} with other axioms {bad}"
#check @boost_stage
#check @boost_wall_actual_index
#check @R3_compare_through_epsilon_root_omega
#check @rowThree_chain_middle_ge_epsilon_root_omega
#check @boost_first_roof_absorbs_root
#check @local_hardWallConverse_before_first_new_roof
#check @least_missing_wall_index_epsilon
#check @converse_iff_epsilon
#check @converse_three_iff
#check @nested_ge
#check @first_roof_gt
#check @first_roof_le_nested
#check @first_roof_eq_nested
#check @next_missing
