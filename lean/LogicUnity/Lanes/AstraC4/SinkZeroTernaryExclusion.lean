import LogicUnity.Lanes.AstraC4.SinkTernaryPaddedDegree
import LogicUnity.Lanes.AstraC4.SourcePaddedBitCertificate

/-! Right ternary padding at a sink. A trit with zero sink diagonal sends its
input into the three-state complement. A second trit acts there by its minor. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

private theorem included_of_sink_zero (s : Fin 4) {x : V4} (hx : x s = 0) :
    ∃ v, componentInclude (threeStateEmbedding s) v = x := by
  refine ⟨componentProject (threeStateEmbedding s) x, ?_⟩
  funext i
  by_cases hi : i = s
  · subst i
    exact (componentInclude_out _ _ (fun ⟨j, hj⟩ => s.succAbove_ne j hj)).trans hx.symm
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    exact componentInclude_at (threeStateEmbedding s) _ j

private theorem trit_sink_coordinate (I : MatrixInterp 4) (s : Fin 4)
    (sink : SinkSingleton I s) (c : Fin 3) (hz : leading I (tritSym c) s s = 0) (x : V4) :
    (leading I (tritSym c)).mulVecLin x s = 0 := by
  change ∑ j, leading I (tritSym c) s j * x j = 0
  apply Finset.sum_eq_zero
  intro j _
  rcases eq_or_ne j s with rfl | h
  · rw [hz, zero_mul]
  · rw [sink _ (by fin_cases c <;> trivial) _ h, zero_mul]

private theorem sink_included_word (I : MatrixInterp 4) (s : Fin 4)
    (sink : SinkSingleton I s) (w : List Bool) (v : Fin 3 → ℝ) :
    let D := threeStateDigit I s
    let J := componentInclude (threeStateEmbedding s)
    J (word (D .f) (D .t - D .f) w v) =
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w (J v) := by
  apply word_intertwines
  · exact sink_componentInclude_digit I s sink .f trivial
  · intro x
    change componentInclude _ (threeStateDigit I s .t x - threeStateDigit I s .f x) = _
    rw [map_sub, sink_componentInclude_digit I s sink .t trivial,
      sink_componentInclude_digit I s sink .f trivial]
    change _ = (leading I .t - leading I .f) *ᵥ componentInclude (threeStateEmbedding s) x
    rw [Matrix.sub_mulVec]
    rfl

private theorem finite_minor_word_zero (I : MatrixInterp 4) (s o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ≠ s) (k : ℕ)
    (finite : ∀ w : List Bool, k ≤ w.count true →
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w = 0)
    (w : List Bool) (hw : 3 ≤ w.count true) (v : Fin 3 → ℝ) :
    word (threeStateDigit I s .f) (threeStateDigit I s .t - threeStateDigit I s .f) w v = 0 := by
  let D := threeStateDigit I s
  let e := threeStateEmbedding s
  have bot : wordSpace (D .f) (D .t - D .f) v (max 3 k) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    have h := componentProject_word I o e (threeState_class_range I s o hc) u (componentInclude e v)
    rw [componentProject_include, difference_word_apply, finite u ((le_max_right _ _).trans hu),
      Matrix.zero_mulVec, map_zero] at h
    change word (D .f) (D .t - D .f) u v ∈ (⊥ : Submodule ℝ (Fin 3 → ℝ))
    simpa only [Submodule.mem_bot] using h.symm
  have stable := stable_from_dimension (D .f) (D .t - D .f) v (max 3 k - 3)
  rw [show Module.finrank ℝ (Fin 3 → ℝ) = 3 by simp, Nat.add_sub_of_le (le_max_left _ _)] at stable
  rw [stable] at bot
  simpa only [Submodule.mem_bot] using bot (word_mem _ _ _ 3 w hw)

/-- A finite difference threshold on the complement excludes a zero-ternary sink
using one right trit. The binary determinants are unrestricted. -/
theorem no_strict_of_finite_sink_component_zero_trits (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hz : ∀ c, leading I (tritSym c) s s = 0) (k : ℕ)
    (finite : ∀ w : List Bool, k ≤ w.count true →
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w = 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_source_padded_bit_model I hw h00
  apply pad_bit_model_of_single_trit
  intro c x w hwc
  obtain ⟨v, hv⟩ := included_of_sink_zero s (trit_sink_coordinate I s sink c (hz c) x)
  rw [← hv, ← sink_included_word I s sink, finite_minor_word_zero I s o hc k finite w (by omega),
    map_zero]

/-- One right trit gives a quadratic prefix-bit bound on inputs already zero at
the sink, for either persistent or finite complementary difference words. -/
theorem strict_sink_trit_word_zero_on_complement (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (c : Fin 3) (x : V4) (hx : x s = 0) (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I (tritSym c)).mulVecLin x) = 0 := by
  obtain ⟨v, rfl⟩ := included_of_sink_zero s hx
  rw [← sink_componentInclude_digit I s sink _ (by fin_cases c <;> trivial), ← sink_included_word I s sink]
  suffices he : word (threeStateDigit I s .f) (threeStateDigit I s .t - threeStateDigit I s .f) w
      (threeStateDigit I s (tritSym c) v) = 0 by rw [he, map_zero]
  by_cases persistent : ∀ k : ℕ, ∃ u : List Bool, k ≤ u.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) u ≠ 0
  · obtain ⟨_, _, _, kill⟩ := strict_persistent_three_state_component_structure I hw h00 hs
      s o hc hf ht persistent
    have rel := componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
    obtain ⟨imB, imC, _, _⟩ := rel.common_image (threeStateDigit_bijective I s o hc .f hf)
      (threeStateDigit_bijective I s o hc .t ht)
    apply kill w (by omega)
    have mem := LinearMap.mem_range_self (threeStateDigit I s (tritSym c)) v
    fin_cases c
    · exact mem
    · exact imB ▸ mem
    · exact imC ▸ mem
  · push Not at persistent
    obtain ⟨k, finite⟩ := persistent
    exact finite_minor_word_zero I s o hc k finite w hwc _

/-- Two right trits suffice on arbitrary inputs when the rightmost trit has
zero sink diagonal. The other two sink diagonals may take any values. -/
theorem strict_sink_two_trit_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (c d : Fin 3) (hz : leading I (tritSym d) s s = 0) (x : V4)
    (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I (tritSym c)).mulVecLin ((leading I (tritSym d)).mulVecLin x)) = 0 :=
  strict_sink_trit_word_zero_on_complement I hw h00 hs s o sink hc hf ht c _
    (trit_sink_coordinate I s sink d hz x) w hwc

/-- The resulting quadratic marked model allows every pair of right trits. -/
theorem strict_sink_two_trit_pad_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (hz : ∀ d, leading I (tritSym d) s s = 0) (k : ℕ) :
    PadModelWith I k 2 (fun _ => true) (bitPadTerms k 2) := by
  apply pad_bit_model_of_right_pad
  intro trits hlen w hwc x
  obtain ⟨c, d, rfl⟩ := List.length_eq_two.mp hlen
  rw [← difference_word_apply]
  have pad : AstraC3.linearWord I [tritSym c, tritSym d] = leading I (tritSym c) * leading I (tritSym d) := by
    change (I.eval [tritSym c, tritSym d]).submatrix Fin.castSucc Fin.castSucc = _
    rw [leading_eval]
    simp
  simpa only [List.map_cons, List.map_nil, pad, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using
    strict_sink_two_trit_word_zero I hw h00 hs s o sink hc hf ht c d (hz d) x w (by omega)

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_finite_sink_component_zero_trits
#print axioms LogicUnity.Lanes.AstraC4.strict_sink_trit_word_zero_on_complement
#print axioms LogicUnity.Lanes.AstraC4.strict_sink_two_trit_word_zero
#print axioms LogicUnity.Lanes.AstraC4.strict_sink_two_trit_pad_model
