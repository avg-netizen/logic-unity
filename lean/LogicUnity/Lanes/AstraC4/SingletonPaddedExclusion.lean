import LogicUnity.Lanes.AstraC4.SourceSingularPaddedDegree
import LogicUnity.Lanes.AstraC4.SourceRegularExclusion
import LogicUnity.Lanes.AstraC4.SourceBinaryPaddedBitCertificate
import LogicUnity.Lanes.AstraC4.SinkPaddedBitCertificate

/-! Marked padded obstructions for the three-state complement of a singleton. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

/-- A fixed binary zero and quadratic prefix-bit moments exclude strict
orientation when only binary zero is singular on the source complement. -/
theorem no_strict_of_singular_f_regular_t_source_component (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have model := pad_bit_model_of_fixed_binary_zero I 6 2
    (fun x m hm => strict_source_singular_f_binary_pad_zero I hw h00 hs s o source hc hf ht
      x m (by omega))
  exact no_strict_of_source_binary_padded_bit_model I hw h00 model r hs

/-- A strict source candidate must have singular binary one on the
three-state component, whether or not binary zero is singular there. -/
theorem strict_source_three_state_t_singular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s) :
    (localDigit I o .t).det = 0 := by
  by_contra ht
  by_cases hf : (localDigit I o .f).det = 0
  · exact no_strict_of_singular_f_regular_t_source_component I hw h00 s o source hc hf ht r hs
  · exact no_strict_of_regular_binary_source_component I hw h00 s o source hc hf ht r hs

/-- A leading sink with equal binary diagonals and regular binary digits on
its three-state complement cannot occur in a strict interpretation. -/
theorem no_strict_of_regular_binary_sink_component (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (diag : leading I .t s s = leading I .f s s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  exact no_strict_of_sink_padded_bit_model I hw h00
    (strict_sink_three_state_pad_model I hw h00 hs s o sink hc diag hf ht 5) r hs

/-- Nonzero ternary one supplies matching binary diagonals at a sink. -/
theorem no_strict_of_regular_binary_sink_component_of_middle_ne_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hb : leading I .d1 s s ≠ 0)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_regular_binary_sink_component I hw h00 s o sink hc
    (sinkSingleton_binary_eq_of_d1_ne_zero I s sink hw hb) hf ht

end LogicUnity.Lanes.AstraC4
