import LogicUnity.CrossRepo.RoadCrossRootMainBenchNstCopy
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainBenchNst".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBenchNst
#print axioms plus_strict
#print axioms plus_back
#print axioms plus_pw
#print axioms shift_ini
#print axioms rng_shift
#print axioms gap_wf
#print axioms Gap.b_d
#print axioms Gap.d_b
#print axioms gap_none
#print axioms add_type
#print axioms beta_fixed
#print axioms succ_shown
#print axioms chain_shown
#print axioms term_shown
#print axioms mul_types
#print axioms mul_finite
