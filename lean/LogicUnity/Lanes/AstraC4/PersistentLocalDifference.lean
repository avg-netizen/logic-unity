import LogicUnity.Lanes.AstraC3.BitDegree
import LogicUnity.Lanes.AstraC3.LocalLift
import LogicUnity.Lanes.AstraC4.SourceBlockRegular

/-! A strict interpretation in dimension four has a component with
nonzero binary words of arbitrarily large difference count. -/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

private theorem bitTerm_zero_of_finite_threshold (F E : Block)
    (finite : ∃ k : ℕ, ∀ w : List Bool, k ≤ w.count true → bitTerm F E w = 0)
    (m : List Bool) (hm : 4 ≤ m.count true) : bitTerm F E m = 0 := by
  obtain ⟨k, hk⟩ := finite
  apply Matrix.mulVec_injective
  funext v
  rw [Matrix.zero_mulVec, ← difference_word_apply]
  let f := F.mulVecLin
  let e := E.mulVecLin
  have hbot : DifferenceSpace.wordSpace f e v (max 4 k) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    change DifferenceSpace.word f e w v ∈ (⊥ : Submodule ℝ (Fin 4 → ℝ))
    rw [Submodule.mem_bot, difference_word_apply, hk w ((le_max_right 4 k).trans hw),
      Matrix.zero_mulVec]
  have hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  have hstable := DifferenceSpace.stable_from_dimension f e v (max 4 k - 4)
  rw [hdim, Nat.add_sub_of_le (le_max_left 4 k)] at hstable
  rw [hstable] at hbot
  simpa using hbot (DifferenceSpace.word_mem f e v 4 m hm)

private theorem four_of_finite_threshold (F E : Block)
    (finite : ∃ k : ℕ, ∀ w : List Bool, k ≤ w.count true → bitTerm F E w = 0)
    (a b c d : ℕ) :
    (F ^ a * E) * (F ^ b * E) * (F ^ c * E) * (F ^ d * E) = 0 := by
  let chunk (k : ℕ) := List.replicate k false ++ [true]
  let w := chunk a ++ chunk b ++ chunk c ++ chunk d
  have count (k : ℕ) : (chunk k).count true = 1 := by simp [chunk, List.count_replicate]
  have h := bitTerm_zero_of_finite_threshold F E finite w (by simp [w, List.count_append, count])
  simpa [w, chunk, bitTerm, List.prod_append, Matrix.mul_assoc] using h

/-- Strictness forces a single padded leading support component to admit
nonzero binary words with arbitrarily many differences. -/
theorem strict_dim4_persistent_local_difference (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) :
    ∃ o : Fin 4, ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0 := by
  classical
  by_contra! finite
  have four := lift_four_differences I (four_of_local I fun o =>
    four_of_finite_threshold (localDigit I o .f) (localDigit I o .t - localDigit I o .f) (finite o))
  apply strict_dim4_infinite_bitDegree I hw h00 hs
  refine ⟨4, fun w hw => ?_⟩
  simp [MatrixInterp.coef, five_differences_of_four I four w (by omega)]

/-- Persistence with regular binary zero forces singular ternary one. -/
theorem local_middle_singular_of_persistent (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) (o : Fin 4)
    (hf : (localDigit I o .f).det ≠ 0)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    (localDigit I o .d1).det = 0 := by
  by_contra hb
  obtain ⟨w, hwc, hn⟩ := persistent 4
  apply hn
  apply Matrix.mulVec_injective
  funext v
  rw [← difference_word_apply, local_regular_word_zero I hw h00 o hf hb w hwc]
  simp

/-- A strict candidate has a persistent component with singular binary zero
or ternary one. -/
theorem strict_dim4_persistent_singular_component (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) :
    ∃ o : Fin 4, ((localDigit I o .f).det = 0 ∨ (localDigit I o .d1).det = 0) ∧
      ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
        bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0 := by
  obtain ⟨o, persistent⟩ := strict_dim4_persistent_local_difference I hw h00 hs
  refine ⟨o, ?_, persistent⟩
  by_cases hf : (localDigit I o .f).det = 0
  · exact Or.inl hf
  · exact Or.inr (local_middle_singular_of_persistent I hw h00 o hf persistent)

end LogicUnity.Lanes.AstraC4
