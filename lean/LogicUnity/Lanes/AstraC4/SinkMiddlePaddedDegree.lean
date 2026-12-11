import LogicUnity.Lanes.AstraC4.SinkZeroTernaryExclusion

/-! Binary prefix degrees after a zero-diagonal digit at a sink. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

/-- Any digit with zero diagonal at the sink clears its coordinate. -/
theorem sink_zero_digit_included (I : MatrixInterp 4) (s : Fin 4)
    (sink : SinkSingleton I s) (a : Sym) (ha : IsDigit a) (hz : leading I a s s = 0)
    (x : V4) :
    ∃ v, componentInclude (threeStateEmbedding s) v = (leading I a).mulVecLin x := by
  apply included_of_sink_zero
  rw [sink_digit_coordinate I s sink a ha, hz, zero_mul]

/-- In the singular middle-trit case a second trit puts every column cleared by the
first digit into the common ternary image plane. Two binary differences kill it. -/
theorem strict_sink_singular_middle_two_trit_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (hb : (localDigit I o .d1).det = 0) (c : Fin 3) (a : Sym) (ha : IsDigit a)
    (hz : leading I a s s = 0) (x : V4) (w : List Bool) (hwc : 2 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I (tritSym c)).mulVecLin ((leading I a).mulVecLin x)) = 0 := by
  let D := threeStateDigit I s
  let A := D .d0
  let e := threeStateEmbedding s
  have hclass := threeState_class_range I s o hc
  have rel := componentMinor_linearRadix I o e hclass hw
  have bf := threeStateDigit_bijective I s o hc .f hf
  have bt := threeStateDigit_bijective I s o hc .t ht
  obtain ⟨imB, imC, _, _⟩ := rel.common_image bf bt
  have hA : Module.finrank ℝ A.range = 2 := by
    rw [← imB]
    exact strict_singular_three_state_rank_two I hw h00 hs s o hc .d1 trivial hb
  obtain ⟨v, hv⟩ := sink_zero_digit_included I s sink a ha hz x
  rw [← hv, ← sink_componentInclude_digit I s sink _ (by fin_cases c <;> trivial),
    ← sink_included_word I s sink]
  suffices zero : word (D .f) (D .t - D .f) w (D (tritSym c) v) = 0 by
    rw [zero, map_zero]
  have dim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  by_cases incident : A.ker ≤ A.range
  · have escapes := component_ternary_image_not_le_kernel I o e hclass hw bf bt hA
    have zero := three_state_incident_two_differences_zero dim rel bf bt hA incident escapes w hwc
    exact LinearMap.congr_fun zero _
  · apply three_state_split_two_differences_zero_on_range dim rel bf bt hA incident w hwc
    have mem := LinearMap.mem_range_self (D (tritSym c)) v
    fin_cases c
    · exact mem
    · exact imB ▸ mem
    · exact imC ▸ mem

/-- A finite threshold on the complementary component makes every digit clearing the
sink a quadratic pad. This includes each binary digit whose sink diagonal is zero. -/
theorem finite_sink_digit_word_zero (I : MatrixInterp 4) (s o : Fin 4)
    (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (k : ℕ) (finite : ∀ u : List Bool, k ≤ u.count true →
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) u = 0)
    (a : Sym) (ha : IsDigit a) (hz : leading I a s s = 0)
    (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I a).mulVecLin x) = 0 := by
  obtain ⟨v, hv⟩ := sink_zero_digit_included I s sink a ha hz x
  rw [← hv, ← sink_included_word I s sink, finite_minor_word_zero I s o hc k finite w hwc,
    map_zero]

/-- Regular binary zero and middle trit give a finite threshold on the complementary
component. A single digit with zero sink diagonal then gives quadratic prefix degree. -/
theorem sink_regular_middle_digit_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (hb : (localDigit I o .d1).det ≠ 0)
    (a : Sym) (ha : IsDigit a) (hz : leading I a s s = 0)
    (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I a).mulVecLin x) = 0 := by
  apply finite_sink_digit_word_zero I s o sink hc 4 _ a ha hz x w hwc
  intro u hu
  apply Matrix.mulVec_injective
  funext y
  rw [← difference_word_apply, local_regular_word_zero I hw h00 o hf hb u hu]
  simp

end
end LogicUnity.Lanes.AstraC4
