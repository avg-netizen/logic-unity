import LogicUnity.Lanes.AstraC3.LocalBlocks
import LogicUnity.Lanes.AstraC3.Nilpotence
import LogicUnity.Lanes.AstraC4.MarkedDegreeFinite

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 Matrix

private theorem split_at_difference {w : List Bool} (h : 0 < w.count true) :
    ∃ a t, w = List.replicate a false ++ true :: t := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b
    · obtain ⟨a, t, rfl⟩ := ih (by simpa using h)
      exact ⟨a + 1, t, by simp [List.replicate_succ]⟩
    · exact ⟨0, w, by simp⟩

private theorem word_zero_of_four (F E : Block)
    (four : ∀ a b c d : ℕ, F ^ a * E * (F ^ b * E) * (F ^ c * E) * (F ^ d * E) = 0)
    (w : List Bool) (hw : 4 ≤ w.count true) : bitTerm F E w = 0 := by
  have count_false (n : ℕ) : (List.replicate n false).count true = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ] using ih
  obtain ⟨a, w, rfl⟩ := split_at_difference (by omega : 0 < w.count true)
  simp only [List.count_append, count_false, zero_add, List.count_cons_self] at hw
  obtain ⟨b, w, rfl⟩ := split_at_difference (by omega : 0 < w.count true)
  simp only [List.count_append, count_false, zero_add, List.count_cons_self] at hw
  obtain ⟨c, w, rfl⟩ := split_at_difference (by omega : 0 < w.count true)
  simp only [List.count_append, count_false, zero_add, List.count_cons_self] at hw
  obtain ⟨d, w, rfl⟩ := split_at_difference (by omega : 0 < w.count true)
  simpa [bitTerm, Matrix.mul_assoc] using congrArg (· * bitTerm F E w) (four a b c d)

/-- In a component with invertible binary-zero and ternary-one blocks,
every binary word with four or more differences acts by zero. -/
theorem local_regular_word_zero (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (o : Fin 4)
    (hf : (localDigit I o .f).det ≠ 0) (hb : (localDigit I o .d1).det ≠ 0)
    (w : List Bool) (hwc : 4 ≤ w.count true) :
    DifferenceSpace.word (localDigit I o .f).mulVecLin
      (localDigit I o .t - localDigit I o .f).mulVecLin w = 0 := by
  let G := localDigit I o
  have rel := local_relations I hw o
  obtain ⟨X, hx, ht, _, _, h2, h3⟩ := AstraC2.radix_translation rel hf hb
  have ha := ((AstraC2.radix_determinants rel hf).2.1 hb).2.trans_ne hb
  have hu := translation_unipotent hx hf ha (local_trace_pos I h00 o .f).ne' h2 h3
  have four (a b c d : ℕ) :
      let E := G .t - G .f
      (G .f) ^ a * E * ((G .f) ^ b * E) * ((G .f) ^ c * E) * ((G .f) ^ d * E) = 0 := by
    dsimp only
    change G .t = G .f * X at ht
    rw [ht]
    exact unipotent_four hu h2 a b c d
  apply LinearMap.ext
  intro v
  have zero : bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w = 0 :=
    word_zero_of_four _ _ four w hwc
  simp only [difference_word_apply, zero, Matrix.zero_mulVec, LinearMap.zero_apply]

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.local_regular_word_zero
