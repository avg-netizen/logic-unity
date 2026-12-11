import LogicUnity.Lanes.AstraC4.SinkSingularGeometry
import LogicUnity.Lanes.AstraC4.SinkSingularPaddedBitCertificate
import LogicUnity.Lanes.AstraC4.SinkLeftBinaryBitCertificate

/-! Padded certificates for a sink complement with exactly one singular binary digit. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private theorem left_digit_model (I : MatrixInterp 4) (k : ℕ) (a : Sym)
    (kill : ∀ (x : V4) (w : List Bool), 3 ≤ w.count true → (leading I a).mulVecLin
      (word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w x) = 0) :
    PadModelFor I k 0 (fun _ => true) (sinkPadTerms k 2) (leftContextPadWord (fun _ => [a])) := by
  apply sink_pad_model_of_left_context
  intro c _ x w hw
  simpa [AstraC3.linearWord, leading, MatrixInterp.eval] using kill x w (by omega)

private theorem right_digit_middle_model (I : MatrixInterp 4) (k : ℕ) (a : Sym)
    (kill : ∀ (x : V4) (w : List Bool), 2 ≤ w.count true →
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
        ((leading I a).mulVecLin ((leading I .d1).mulVecLin x)) = 0) :
    PadModelFor I k 0 (fun _ => true) (bitPadTerms k 1) (rightContextPadWord (fun _ => [a, .d1])) := by
  apply pad_bit_model_of_right_context
  intro c _ w hw x
  have pad : AstraC3.linearWord I [a, .d1] = leading I a * leading I .d1 := by
    change (I.eval [a, .d1]).submatrix Fin.castSucc Fin.castSucc = _
    rw [leading_eval]
    simp
  change _ *ᵥ (AstraC3.linearWord I [a, .d1] *ᵥ x) = 0
  rw [pad, ← Matrix.mulVec_mulVec, ← difference_word_apply]
  exact kill x w (by omega)

/-- The three-state complement of a strict sink cannot have singular binary
zero and invertible binary one. -/
theorem no_strict_of_sink_singular_f_regular_t (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  by_cases diag : leading I .t s s = leading I .f s s
  · have model := left_digit_model I 6 .f
      (strict_sink_singular_f_left_word_zero I hw h00 hs s o sink hc hf ht diag)
    exact no_strict_of_sink_left_binary_zero_bit_model I hw h00 model r hs
  have hz := (sinkSingleton_unequal_ternary I s sink hw diag).1
  have model := right_digit_middle_model I 6 .f
    (strict_sink_singular_f_middle_pad_zero I hw h00 hs s o sink hc hf ht hz)
  exact no_strict_of_sink_binary_zero_middle_padded_bit_model I hw h00 model r hs

/-- The three-state complement of a strict sink cannot have invertible binary
zero and singular binary one. -/
theorem no_strict_of_sink_regular_f_singular_t (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  by_cases diag : leading I .t s s = leading I .f s s
  · have model := left_digit_model I 6 .t
      (strict_sink_singular_t_left_word_zero I hw h00 hs s o sink hc hf ht diag)
    exact no_strict_of_sink_left_binary_one_bit_model I hw h00 model r hs
  have hz := (sinkSingleton_unequal_ternary I s sink hw diag).1
  have model := right_digit_middle_model I 5 .t
    (strict_sink_singular_t_middle_pad_zero I hw h00 hs s o sink hc hf ht hz)
  exact no_strict_of_sink_binary_one_middle_padded_bit_model I hw h00 model r hs

end LogicUnity.Lanes.AstraC4
