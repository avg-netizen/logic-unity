import LogicUnity.CrossRepo.RoadWilkenSvo
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if "LogicUnity.CrossRepo.RoadWilkenSvo".isPrefixOf m then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo OriginalProblems.Patterns Proofs.N27
#print axioms RoadWilkenSvoNative.exact_list_phase_at_proper_index
#print axioms RoadWilkenSvoNative.list_native_exact
#print axioms RoadWilkenSvoRepaired.local_list
#print axioms RoadWilkenSvoRepaired.list_repaired_wall
#print axioms RoadWilkenSvoRepaired.list_agreement_iff_residuals
#print axioms RoadWilkenSvo.eps_coordinates
#print axioms RoadWilkenSvo.complete_below_svo
#print axioms RoadWilkenSvo.below_svo_unfolded
#check @RoadWilkenSvoNative.list_native_exact
#check @RoadWilkenSvoRepaired.list_repaired_wall
#check @RoadWilkenSvoRepaired.list_agreement_iff_residuals
#check @RoadWilkenSvo.eps_coordinates
#check @RoadWilkenSvo.complete_below_svo
#check @RoadWilkenSvo.below_svo_unfolded
-- the hypothesis is satisfied: the canonical presentation
example : WilkenInterval.CompleteBelow (canon (· ≤ 2) false) LogicUnity.Lanes.AstraA6.smallVeblenOrdinal :=
  RoadWilkenSvo.complete_below_svo (presents_canon _ _)
-- the known vertex phi(1,0,0,0,0) lies below SVO and is an instance (k = 1)
example {R : Rows} (hR : presents (· ≤ 2) false R) : WilkenLocation.Agreement R DotWilkenQuartExactCut.nextArityVertex :=
  (RoadWilkenSvo.complete_below_svo hR _ (FiniteArityVeblen.lt_svo_iff.2 ⟨4, by
    have h := FiniteArityVeblen.V_lt_svoStep (1 :: List.replicate 3 0) 0 4 (by simp) (by
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact FiniteArityVeblen.one_lt_svoStep 4
      · rw [List.eq_of_mem_replicate hc]; exact zero_lt_one.trans (FiniteArityVeblen.one_lt_svoStep 4))
      (zero_lt_one.trans (FiniteArityVeblen.one_lt_svoStep 4))
    exact h⟩)).2.2 (DotWilkenQuartExactCut.nextArity_eps 0)
