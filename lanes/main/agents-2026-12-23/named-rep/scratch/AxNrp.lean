import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpExt
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainBenchNrp".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBenchMrp
#print axioms sol_least
#print axioms exists_nf
#print axioms below_finite
#print axioms exists_hullE
#print axioms clS_up
#print axioms rep_closed
#print axioms rep_iso
#print axioms copyE_same
#print axioms rep_same
#print axioms hull_copyE
#print axioms rep_lies
#print axioms rep_types_closed
#print axioms rep_recover
#print axioms emb_closed
#print axioms rep_common
#print axioms rep_few
#print axioms rep_not_types
#print axioms rep_not_omit
#print axioms rep_agree_iff
#print axioms copyE_val
#print axioms leastE_of
#print axioms val_least
#print axioms rep_least
#print axioms rep_parts
#print axioms pairG
#print axioms minC_add
#print axioms minC_lift
#print axioms lnorm_prefix
#print axioms root_term
#print axioms ph_lt
#print axioms prog_uniform
#print axioms prog_occ
#print axioms grd_spec
#print axioms grd_least
#print axioms chkA_iff
#print axioms add_passes
#print axioms mul_fixed
#print axioms mul_loop
#print axioms grdm_least
#print axioms chkM_iff
#print axioms mul_passes
#print axioms mul_rigid
#print axioms clS_part
#print axioms clS_floor
#print axioms clS_floor_add
#print axioms mul_hull_big
#print axioms lift_emb
#print axioms mul_emb_fix
#print axioms mul_moves
#print axioms mul_self_not
#print axioms add_self_not
#print axioms closed_rep
#print axioms closed_parts
#print axioms exists_type
#print axioms hasType_inv
