import MainMeasSumFin
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (`MainMeasSum).isPrefixOf env.header.moduleNames[i.toNat]! || "MainMeasSum".isPrefixOf (toString env.header.moduleNames[i.toNat]!) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainMeasSum
#print axioms generic
#print axioms sumDecided
#print axioms plus_choice
#print axioms isolated_lt
#print axioms isolated_finite
#print axioms mul_fn
#print axioms const_iff
#print axioms all_named
#print axioms cmp_iff
#print axioms pt_eq_iff
#print axioms nrm_iff
#print axioms cmp_primrec
#print axioms nrm_primrec
#print axioms ext_name
#print axioms mul_not_plain
#print axioms closed_iff
#print axioms recover_plus
#print axioms raise_map
#print axioms later_map
#print axioms bottom_map
#print axioms finite_not_enough
