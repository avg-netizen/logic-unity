import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpOld
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainBenchMrp".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBenchMrp
#print axioms move_iff
#print axioms stop_iff
#print axioms cl_tuple
#print axioms exists_hull
#print axioms laws_real
#print axioms laws_unique
#print axioms exists_rank
#print axioms copy_iff
#print axioms copy_least
#print axioms diag_copy
#print axioms good_primrec
#print axioms scales_iff
#print axioms iso_iff
#print axioms mrp_rep
#print axioms mrp_passes
#print axioms mrp_few
#print axioms moves_pattern
#print axioms emb_moves
#print axioms min_parts
#print axioms facts_two
#print axioms hull_large
#print axioms mrp_lies
#print axioms mrp_types_closed
#print axioms mrp_not_types
#print axioms mrp_not_omit
#print axioms mrp_common
#print axioms weak_orders
#print axioms along_om
#print axioms above_om
#print axioms shift_iff
#print axioms closedMovers_few
#print axioms old_all
#print axioms old_blind
