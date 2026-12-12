import LogicUnity.Lanes.AstraC4.SourceTernaryPaddedDegree
import LogicUnity.Lanes.AstraC4.SourcePaddedBitCertificate

/-! A ternary pad and quadratic bit moments exclude the regular-binary
three-state complement of a source singleton. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

/-- Strict orientation is impossible with a source singleton and regular
binary digits on its three-state complement. -/
theorem no_strict_of_regular_binary_source_component (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have model := pad_bit_model_of_single_trit I 5 2
    (fun c x w hwc => strict_source_three_state_trit_word_zero I hw h00 hs s o source hc hf ht
      c x w (by omega))
  exact no_strict_of_source_padded_bit_model I hw h00 model r hs

/-- If the source binary-zero scalar vanishes, strictness requires
singular binary one on the three-state complement. -/
theorem strict_source_three_state_t_singular_of_zero_scalar (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hz : leading I .f s s = 0) : (localDigit I o .t).det = 0 := by
  by_contra ht
  exact no_strict_of_regular_binary_source_component I hw h00 s o source hc
    (source_local_f_det_ne_zero_of_zero I s o source hc h00 hw hs hz) ht r hs

end LogicUnity.Lanes.AstraC4
