import LogicUnity.CrossRepo.RoadCrossRootMainBenchNitTwo
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainBenchNit".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBenchMrp
#print axioms zero_needed
#print axioms free_not_least
#print axioms self_emb
#print axioms step_least
#print axioms least_H
#print axioms names_low
#print axioms types_zero
#print axioms Its.takes_at
#print axioms Its.takes_iff
#print axioms Its.its_copy
#print axioms Its.its_same
#print axioms Its.its_maps
#print axioms Its.its_self
#print axioms above_conj
#print axioms commute_iff
#print axioms above_iff
#print axioms above_shift
#print axioms above_mul
#print axioms map_unique
#print axioms over_unique
#print axioms takes_any
#print axioms stage_ord
#print axioms stage_map
#print axioms shift_stage
#print axioms stage_patterns
#print axioms stage_zero
#print axioms kpt_theta
#print axioms two_same
#print axioms init_pt
#print axioms two_theta
#print axioms two_zero
#print axioms two_club
