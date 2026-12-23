import MainMeasCalcMove
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (`MainMeasCalcIter == env.header.moduleNames[i.toNat]! || `MainMeasCalcName == env.header.moduleNames[i.toNat]!
          || `MainMeasCalcPat == env.header.moduleNames[i.toNat]!
          || `MainMeasCalcMove == env.header.moduleNames[i.toNat]!) && !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainMeasCalc
#print axioms iterIso
#print axioms ext_pt
#print axioms free_iff
#print axioms nlt_iff
#print axioms pt_eq_iff
#print axioms named_iff_free
#print axioms nlt_primrec
#print axioms nlt_computable
#print axioms ext_ev
#print axioms origin_unique
#print axioms same_iff
#print axioms occurs_iff
#print axioms least_copy
#print axioms agree
#print axioms recover_iter
#print axioms marks_do_not_recover
#print axioms movers_occur_iff
#print axioms not_along_nat
#print axioms no_least_copy
#print axioms nat_decidable
example : (Cardinal.aleph 1).IsRegular ∧ Cardinal.aleph0 < Cardinal.aleph 1 :=
  ⟨Cardinal.isRegular_aleph_one, Cardinal.aleph0_lt_aleph_one⟩
