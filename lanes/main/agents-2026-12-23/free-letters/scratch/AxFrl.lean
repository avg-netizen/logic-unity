import LogicUnity.CrossRepo.RoadCrossRootMainBenchFrlRaw
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainMeasFrl".isPrefixOf m || "LogicUnity.CrossRepo.RoadCrossRootMainBenchFrl".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainMeasFrl
#print axioms greedy
#print axioms exists_hulf
#print axioms cop_charF
#print axioms names_least
#print axioms cpf_ext
#print axioms iso_iffF
#print axioms move_iff
#print axioms move_exists
#print axioms move_unique
#print axioms cl_moves_iff
#print axioms no_least
#print axioms not_closed_copy
#print axioms move_not_shift
#print axioms frl_rep
#print axioms frl_passes
#print axioms frl_occurs
#print axioms frl_seedless
#print axioms frl_recover
#print axioms frl_common
#print axioms frl_few
#print axioms frl_types
#print axioms frl_not_types
#print axioms frl_not_omit
#print axioms frl_lies
#print axioms frl_const_iff
#print axioms frl_seed_copy
#print axioms frl_not_rigid
#print axioms frl_shift_fails
#print axioms frl_all
#print axioms raw_all
#print axioms fro_not_least
#print axioms fro_recover
#print axioms fro_refines
#print axioms fro_front
#print axioms fro_not_passes
