import LogicUnity.CrossRepo.RoadCrossRootMainBenchSdsSub
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainMeasSds".isPrefixOf m || "LogicUnity.CrossRepo.RoadCrossRootMainBenchSds".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainMeasSds
#print axioms greedy'
#print axioms sm_let
#print axioms sm_seed
#print axioms move_rels
#print axioms gS_greedy
#print axioms least_ls
#print axioms facts_of_copyS
#print axioms names_leastS
#print axioms cop_charS
#print axioms sd_iff
#print axioms occ_seeds
#print axioms cps_typS
#print axioms exists_patS
#print axioms copS_closed
#print axioms cps_ext
#print axioms iso_iffS
#print axioms cps_primrec
#print axioms patS_primrec
#print axioms nS_primrec
#print axioms sds_occurs
#print axioms sds_occ
#print axioms sds_test
#print axioms sds_least
#print axioms sds_uniform
#print axioms sds_recover
#print axioms sds_passes
#print axioms sds_common
#print axioms sds_rep
#print axioms sds_few
#print axioms sds_types
#print axioms sds_not_types
#print axioms sds_not_omit
#print axioms sds_lies
#print axioms sds_count
#print axioms sds_shows
#print axioms sds_same_maps
#print axioms frl_forces
#print axioms frl_never_apart
#print axioms same_new
#print axioms sds_const_iff
#print axioms sds_not_rigid
#print axioms sds_all
