import LogicUnity.Lanes.AstraC4.SingletonPaddedExclusion
import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedBitCertificate
import LogicUnity.Lanes.AstraC4.SinkMiddlePaddedDegree
import LogicUnity.Lanes.AstraC4.SinkMiddlePaddedBitCertificate

/-! Persistence on the three-state sink complement and its obstruction with regular binaries. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

/-- Strictness forces persistent binary differences on the three-state
complement of a sink singleton, regardless of the binary ranks. -/
theorem strict_sink_three_state_persistent (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s) :
    ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0 := by
  by_cases diag : leading I .t s s = leading I .f s s
  · exact strict_three_state_persistent_of_matching_singleton I hw h00 hs s o hc diag
  by_contra! notPersistent
  obtain ⟨k, finite⟩ := notPersistent
  obtain ⟨hz, zeroC, zeroA⟩ := sinkSingleton_unequal_ternary I s sink hw diag
  by_cases f0 : leading I .f s s = 0
  · have model := pad_bit_model_of_fixed_binary_zero I 6 2
      (fun x w hwc => finite_sink_digit_word_zero I s o sink hc k finite
        .f trivial f0 x w (by omega))
    exact no_strict_of_source_binary_padded_bit_model I hw h00 model r hs
  by_cases t0 : leading I .t s s = 0
  · have model := pad_bit_model_of_fixed_binary_digit I true 6 2
      (fun x w hwc => finite_sink_digit_word_zero I s o sink hc k finite
        .t trivial t0 x w (by omega))
    exact no_strict_of_source_binary_one_padded_bit_model I hw h00 model r hs
  have allTrits (c : Fin 3) : leading I (tritSym c) s s = 0 := by
    fin_cases c
    · exact zeroA t0
    · exact hz
    · exact zeroC f0
  exact no_strict_of_finite_sink_component_zero_trits I hw h00 s o sink hc allTrits k finite r hs

/-- Two middle trits supply the linear certificate when ternary one is
singular on the three-state complement and zero at the sink. -/
theorem no_strict_of_sink_singular_middle_component (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (hb : (localDigit I o .d1).det = 0) (hz : leading I .d1 s s = 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have pad : linearWord I (([1, 1] : List (Fin 3)).map tritSym) =
      leading I .d1 * leading I .d1 := by
    change (I.eval [.d1, .d1]).submatrix Fin.castSucc Fin.castSucc = _
    rw [leading_eval]
    simp
  have model := pad_bit_model_of_right_context_where I 6 2 1 (List.map tritSym)
    (fun c => c == [1, 1]) (by
      intro c _ allowed w hwc x
      have eq := beq_iff_eq.mp allowed
      rw [eq, pad, ← Matrix.mulVec_mulVec, ← difference_word_apply]
      exact strict_sink_singular_middle_two_trit_word_zero I hw h00 hs s o sink hc hf ht hb
        1 .d1 trivial hz x w (by omega))
  exact no_strict_of_sink_middle_padded_bit_model I hw h00 model r hs

/-- A sink singleton with a complementary three-state component on which
both binary digits are invertible cannot occur under strict orientation. -/
theorem no_strict_of_sink_regular_binaries (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  by_cases diag : leading I .t s s = leading I .f s s
  · exact no_strict_of_regular_binary_sink_component I hw h00 s o sink hc diag hf ht
  intro r hs
  have persistent := strict_sink_three_state_persistent I hw h00 hs s o sink hc
  have hb := local_middle_singular_of_persistent I hw h00 o hf persistent
  have hz := (sinkSingleton_unequal_ternary I s sink hw diag).1
  exact no_strict_of_sink_singular_middle_component I hw h00 s o sink hc hf ht hb hz r hs

end LogicUnity.Lanes.AstraC4
