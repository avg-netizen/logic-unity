import LogicUnity.CrossRepo.RoadMixedItc
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if "LogicUnity.CrossRepo.RoadMixedItc".isPrefixOf m then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo LogicUnity.CrossRepo.MixedItc
#print axioms copies_same
#print axioms copy_app
#print axioms Iteration.copy_iff
#print axioms copy_keep_F
#print axioms base_change
#print axioms stem_change
#print axioms change_of_gap
#print axioms mixed_copy
#print axioms rank_same
universe u v
#check @copies_same
#check @Iteration.copy_iff
#check @stem_change
#check @change_of_gap
-- under total F the initial model on ℕ is an action, so the theorems are not empty there
open RealizeQiUniversality RealizeQiComparison RealizeLaverLists in
example (H : AppDyadicCritical.Leveled) : Changes (ops H) (root H) BOPath.Above.Product.stem := stem_change (laver _)
-- change_of_gap applies to base
example : Minimal (fun c : Fin (LogicUnity.TrackA.Raw.base.length + 2) → ℕ => RealizeTapeRecognition.Admitted LogicUnity.TrackA.Raw.base (List.ofFn c)) ![0, 1, 2, 4] := by
  have t := RealizeTapePointwise.base_sharp.least
  refine ⟨t.1, fun d h _ => ?_⟩
  have q : List.Forall₂ (· ≤ ·) (List.ofFn (![0, 1, 2, 4] : Fin (LogicUnity.TrackA.Raw.base.length + 2) → ℕ)) (List.ofFn d) := t.2 _ h
  exact (MainBench.forall₂_ofFn _ d).mp q
example (E : LogicUnity.TrackA.EmbeddingAlgebra ℕ) (j : E.A) : Iteration E := iterate E j
