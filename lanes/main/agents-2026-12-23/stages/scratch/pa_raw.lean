section
open PaUseGentzenDescent EffectiveSelfIndexedEpsilon

/-- The order on the codes below ε₀ is well-founded: it is the order of their ordinals. -/
theorem pa_order_wellfounded : WellFounded (fun a b : Eps0Code => less a.1 b.1 = true) := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun a : Eps0Code => eval a.1)) ?_
    (InvImage.wf _ Ordinal.lt_wf)
  intro a b h
  exact (semantic_lt_and_eq a.1 b.1 ((valid_iff _).1 a.2.1) ((valid_iff _).1 b.2.1)).1.1 h

/-- So there is no derivation of the empty sequent at all, and `pa_step_descends` speaks about an
empty type. Its content is the definition of the step and a proof that uses no ordinals. -/
theorem pa_no_refutation : IsEmpty (Deriv []) := pa_consistent pa_order_wellfounded

end

