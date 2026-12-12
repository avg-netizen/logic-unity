import LogicUnity.Lanes.AstraC4.SingletonPaddedExclusion
import LogicUnity.Lanes.AstraC4.SourceSingularBinaryOne
import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedBitCertificate
import LogicUnity.Lanes.AstraC4.SourceBothSingular
import LogicUnity.Lanes.AstraC4.SourceBothSingularPaddedBitCertificate

/-! Padded moment certificates exclude every three-state complement of a source singleton. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

/-- Fixed binary one excludes strictness when binary zero is regular and
binary one is singular on the three-state source complement. -/
theorem no_strict_of_regular_f_singular_t_source_component (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have model := pad_bit_model_of_fixed_binary_digit I true 6 2
    (fun x m hm => strict_source_singular_t_binary_pad_zero I hw h00 hs s o source hc hf ht
      x m (by omega))
  exact no_strict_of_source_binary_one_padded_bit_model I hw h00 model r hs

/-- Every strict source candidate has two singular binary digits on the
three-state complement. -/
theorem strict_source_three_state_binaries_singular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s) :
    (localDigit I o .f).det = 0 ∧ (localDigit I o .t).det = 0 := by
  have ht := strict_source_three_state_t_singular I hw h00 hs s o source hc
  refine ⟨?_, ht⟩
  by_contra hf
  exact no_strict_of_regular_f_singular_t_source_component I hw h00 s o source hc hf ht r hs

/-- The common binary image in the remaining singular case yields a linear
prefix model after a fixed binary zero and one trit. -/
theorem no_strict_of_three_state_source_component (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  obtain ⟨hf, _⟩ := strict_source_three_state_binaries_singular I hw h00 hs s o source hc
  have model := pad_bit_model_of_right_context I 4 1 1 sourceBothSingularPad (by
    intro c hcLen w hwc x
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hcLen
    have pad : linearWord I (sourceBothSingularPad [a]) = leading I .f * leading I (tritSym a) := by
      change (I.eval [.f, tritSym a]).submatrix Fin.castSucc Fin.castSucc = _
      rw [leading_eval]
      simp
    rw [pad, ← Matrix.mulVec_mulVec, ← difference_word_apply]
    exact strict_source_singular_f_binary_trit_word_zero I hw h00 hs s o source hc hf false
      a x w (by omega))
  exact no_strict_of_source_both_singular_padded_bit_model I hw h00 model r hs

end LogicUnity.Lanes.AstraC4
