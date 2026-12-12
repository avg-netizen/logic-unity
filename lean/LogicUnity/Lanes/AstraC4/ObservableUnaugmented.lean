import LogicUnity.Lanes.AstraC4.ObservableObstruction

/-! A strict digit or right-marker rule supplies a seed from the suffix differences. -/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix

noncomputable section

variable {d : ℕ}

theorem observableReach_eq_zero_seed_of_mem (I : MatrixInterp (d + 1))
    {seed : LeadingState d} (hseed : seed ∈ observableReach I 0) :
    observableReach I seed = observableReach I 0 := by
  apply le_antisymm
  · exact observableReach_le I seed hseed
      (fun _ _ => suffix_diff_mem_observableReach I 0)
      (fun s _ => observableReach_invariant I 0 s)
  · exact observableReach_le I 0 (observableReach I seed).zero_mem
      (fun _ _ => suffix_diff_mem_observableReach I seed)
      (fun s _ => observableReach_invariant I seed s)

theorem observable_finrank_eq_of_reach_eq (I : MatrixInterp (d + 1))
    {a b : LeadingState d} (h : observableReach I a = observableReach I b) :
    Module.finrank ℝ (ObservableSpace I a) = Module.finrank ℝ (ObservableSpace I b) :=
  congrArg (fun U : Submodule ℝ (LeadingState d) =>
    Module.finrank ℝ (U ⧸ ⨅ w : List Sym, ((observableRow I w).comp U.subtype).ker)) h

/-- A positive marked suffix difference gives the four-dimensional bound without augmentation. -/
theorem observable_unaugmented_dimension_of_positive_diff (I : MatrixInterp (d + 1))
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (rel : RadixRelations (leading I .f) (leading I .t) (leading I .d0) (leading I .d1) (leading I .d2))
    {u v : List Sym} (hu : DigitWord u) (hv : DigitWord v)
    (hn : ∀ j, 0 ≤ (markedColumn I u - markedColumn I v) j)
    (hp : 0 < (markedColumn I u - markedColumn I v) 0) :
    4 ≤ Module.finrank ℝ (ObservableSpace I 0) := by
  have hseed := suffix_diff_mem_observableReach I 0 hu hv
  rw [← observable_finrank_eq_of_reach_eq I (observableReach_eq_zero_seed_of_mem I hseed)]
  exact observable_dimension_of_positive_seed I hw h00 hs rel
    (fun _ hw' => observableRow_positive_of_nonneg I h00 hn hp hw')

private theorem nonleft_marked_step {r : Rule} (hl0 : r ≠ .l0) (hl1 : r ≠ .l1) (hl2 : r ≠ .l2) :
    ∃ u v, DigitWord u ∧ DigitWord v ∧ Step r (u ++ [.rmark]) (v ++ [.rmark]) := by
  have digitStep (r : Rule) (hu : DigitWord r.lhs) (hv : DigitWord r.rhs) :
      ∃ u v, DigitWord u ∧ DigitWord v ∧ Step r (u ++ [.rmark]) (v ++ [.rmark]) :=
    ⟨r.lhs, r.rhs, hu, hv, [], [.rmark], rfl, rfl⟩
  cases r with
  | fR => exact ⟨[.f], [], by simp [DigitWord, IsDigit], by simp [DigitWord], [], [], rfl, rfl⟩
  | tR => exact ⟨[.t], [.d2], by simp [DigitWord, IsDigit], by simp [DigitWord, IsDigit],
      [], [], rfl, rfl⟩
  | l0 => exact (hl0 rfl).elim
  | l1 => exact (hl1 rfl).elim
  | l2 => exact (hl2 rfl).elim
  | _ => apply digitStep <;> simp [DigitWord, IsDigit, Rule.lhs, Rule.rhs]

/-- A strictly oriented digit conversion or right-marker rule supplies a positive suffix difference. -/
theorem strict_nonleft_positive_suffix_diff (I : MatrixInterp (d + 1))
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (hl0 : r ≠ .l0) (hl1 : r ≠ .l1) (hl2 : r ≠ .l2) :
    ∃ u v, DigitWord u ∧ DigitWord v ∧ (∀ j, 0 ≤ (markedColumn I u - markedColumn I v) j) ∧
      0 < (markedColumn I u - markedColumn I v) 0 := by
  obtain ⟨u, v, hu, hv, step⟩ := nonleft_marked_step hl0 hl1 hl2
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · intro j
    exact sub_nonneg.mpr (I.step_matGE hw step j.castSucc (Fin.last (d + 1)))
  · exact sub_pos.mpr (I.step_strict hw h00 hs step)

/-- Strict digit or right-marker orientation requires four dimensions in the unaugmented quotient. -/
theorem strict_exact_unaugmented_observable_dimension (I : MatrixInterp (d + 1))
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (rel : RadixRelations (leading I .f) (leading I .t) (leading I .d0) (leading I .d1) (leading I .d2))
    (hl0 : r ≠ .l0) (hl1 : r ≠ .l1) (hl2 : r ≠ .l2) :
    4 ≤ Module.finrank ℝ (ObservableSpace I 0) := by
  obtain ⟨u, v, hu, hv, hn, hp⟩ := strict_nonleft_positive_suffix_diff I hw h00 hs hl0 hl1 hl2
  exact observable_unaugmented_dimension_of_positive_diff I hw h00 hs rel hu hv hn hp

/-- In dimension four this strictness forces full suffix-difference reachability and observability. -/
theorem strict_exact_full_unaugmented_observability (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (rel : RadixRelations (leading I .f) (leading I .t) (leading I .d0) (leading I .d1) (leading I .d2))
    (hl0 : r ≠ .l0) (hl1 : r ≠ .l1) (hl2 : r ≠ .l2) :
    observableReach I 0 = ⊤ ∧ observableInvisible I 0 = ⊥ := by
  have q := strict_exact_unaugmented_observable_dimension I hw h00 hs rel hl0 hl1 hl2
  have dim := (observableInvisible I 0).finrank_quotient_add_finrank
  change Module.finrank ℝ (ObservableSpace I 0) + Module.finrank ℝ (observableInvisible I 0) =
    Module.finrank ℝ (observableReach I 0) at dim
  have upper := Submodule.finrank_le (observableReach I 0)
  rw [Module.finrank_fin_fun] at upper
  refine ⟨Submodule.eq_top_of_finrank_eq ?_, Submodule.finrank_eq_zero.mp (by omega)⟩
  rw [Module.finrank_fin_fun]
  omega

end

end LogicUnity.Lanes.AstraC4
