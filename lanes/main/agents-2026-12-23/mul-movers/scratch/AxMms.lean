import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmsRep
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainBenchMms".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBenchMrp
#print axioms stop_mem
#print axioms no_go_fixed
#print axioms no_go_succ
#print axioms fixed_mem
#print axioms fix_iff
#print axioms no_hull
#print axioms no_hull_pair
#print axioms loop_pair
#print axioms closed_clS
#print axioms low_finite
#print axioms held_finite
#print axioms held_fix
#print axioms bld_hom
#print axioms far
#print axioms go_far
#print axioms stop_far
#print axioms stop_succ
#print axioms fix_finite
#print axioms fix_kept
#print axioms hull_low
#print axioms hull_iff
#print axioms fix_stp
#print axioms loop_go
#print axioms last_fix
#print axioms loop_hull
#print axioms more_points
#print axioms tri_good
#print axioms tri_bad
#print axioms tri_move
#print axioms not_kept
#print axioms no_calculus
#print axioms copy_type
#print axioms low_unique
