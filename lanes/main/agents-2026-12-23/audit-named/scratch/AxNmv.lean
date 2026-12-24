import LogicUnity.CrossRepo.RoadCrossRootMainBenchNmvExt
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainBenchNmv".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBenchMrp
#print axioms sol_least
#print axioms bound_const
#print axioms exists_theta
#print axioms bound_free
#print axioms sol_bound
#print axioms sys_prog
#print axioms lift_sm
#print axioms lift_strict
#print axioms mv_strict
#print axioms mv_add
#print axioms mv_one
#print axioms mv_mul
#print axioms sums_eq
#print axioms solo_least
#print axioms join_least
#print axioms solo_prog
#print axioms copyz_iff
#print axioms pair_iff
#print axioms sys_iff
#print axioms sysOf_primrec
#print axioms fam_agree_iff
#print axioms fam_exact
#print axioms fam_full
#print axioms fam_part
#print axioms fam_recover
#print axioms fam_common
#print axioms fam_few
#print axioms fam_not_types
#print axioms fam_not_omit
#print axioms nmv_least
#print axioms nmv_agree
#print axioms nmv_uniform
#print axioms nmv_occ
#print axioms nmv_passes
#print axioms rule_of_compare
#print axioms nmv_compare_iff
#print axioms nmv_passes_iff
#print axioms exists_not_computable
#print axioms nmv_fails
#print axioms spike_strict
#print axioms spike_not_least
#print axioms spike_not_agree
#print axioms info_iff
#print axioms exists_hullS
#print axioms clS_copy
#print axioms mul_not_lies
