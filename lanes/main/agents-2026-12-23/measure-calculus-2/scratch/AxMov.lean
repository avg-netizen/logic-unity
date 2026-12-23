import MainMeasMovProg
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (`MainMeasMov).isPrefixOf env.header.moduleNames[i.toNat]! || "MainMeasMov".isPrefixOf (toString env.header.moduleNames[i.toNat]!) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainMeasMov
#print axioms moves_iff
#print axioms threshold
#print axioms tower_iff
#print axioms double_iff
#print axioms minimal_finite
#print axioms pow_iff
#print axioms omega_iff
#print axioms one_mover
#print axioms nat_occurs_iff
#print axioms minimal_bound
#print axioms minCopies_iff
#print axioms occurs_iff_copy
#print axioms occursPow_iff
#print axioms occurs_primrec
#print axioms occursPow_primrec
#print axioms minCopies_primrec
