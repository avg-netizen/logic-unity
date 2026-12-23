import MainMeasPatProg
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (`MainMeasPat).isPrefixOf env.header.moduleNames[i.toNat]! || "MainMeasPat".isPrefixOf (toString env.header.moduleNames[i.toNat]!) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainMeasPat
#print axioms small_vec
#print axioms thin_zero
#print axioms lt_run
#print axioms sum_run
#print axioms size_run
#print axioms exists_table
#print axioms same_tab
#print axioms press
#print axioms same_patterns
#print axioms same_infinite
#print axioms least_without_sums
#print axioms three_low
#print axioms three_no_least
#print axioms positive_no_least
#print axioms minimal_low
#print axioms minimal_finite
#print axioms seeds_needed
#print axioms sums_needed
#print axioms pat_code
#print axioms occurs_iff
#print axioms occurs_iff_infinite
#print axioms occursFin_iff
#print axioms minCopies_iff
#print axioms occurs_primrec
#print axioms occursFin_primrec
#print axioms minCopies_primrec
