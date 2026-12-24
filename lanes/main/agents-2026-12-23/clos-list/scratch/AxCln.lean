import LogicUnity.CrossRepo.RoadWeakBaseClnNat
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if "LogicUnity.CrossRepo.RoadWeakBaseCln".isPrefixOf m then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainBench.Cln LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Cln LogicUnity.CrossRepo.WeakBase.Ret
#print axioms clos_list
#print axioms clos_parts
#print axioms ty_all
#print axioms Cln.closed_parts
#print axioms inTy_inv
#print axioms srv_all
#print axioms shifts_no
#print axioms tyc_true
#print axioms srv_true
#print axioms resC_exact
#print axioms resC_iff
#print axioms resC_nat
universe u v
#check @clos_list
#check @clos_parts
#check @Cln.closed_parts
#check @resC_exact
#check @resC_iff
-- nothing is empty: every tuple has a type, so for the set of all types every tuple has the property
example {m : ℕ} (w : Iterate.{u, v}) (x : Fin m → (LogicUnity.CrossRepo.MainMeasSum.plus w.reg w.unc).Iter w.I) : InTy (m := m) w.reg w.unc Set.univ x := (hasTy_ex w.reg w.unc x).imp fun _ h => ⟨trivial, h⟩
example : Nonempty Iterate.{u, v} := iterate_nonempty
example : ResC standard 0 ∧ ResC standard (3 : ℕ) := ⟨resC_nat 0, resC_nat 3⟩
