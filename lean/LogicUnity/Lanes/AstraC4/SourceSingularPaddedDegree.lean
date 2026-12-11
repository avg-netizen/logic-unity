import LogicUnity.Lanes.AstraC4.SourceThreeStateSingularBinary
import LogicUnity.Lanes.AstraC4.SourceTernaryPaddedDegree

/-! Padding the three-state source complement when binary zero is singular. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

/-- Three differences annihilate any column whose projection to the
singular-zero, regular-one component is in the image of binary zero. -/
theorem strict_source_singular_f_padded_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det ≠ 0)
    (x : V4) (hx : componentProject (threeStateEmbedding s) x ∈ (threeStateDigit I s .f).range)
    (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w x = 0 := by
  apply source_word_zero_of_projected_word_zero I s source
    (sourceSingleton_binary_eq I s source h00 hw hs) x 2 _ w hwc
  intro u hu
  obtain ⟨v, hv⟩ := hx
  have zero := strict_source_three_state_mixed_word_zero I hw h00 hs s o source hc hf ht
    (u ++ [false]) (by simpa [List.count_append] using hu) (by simp)
  have onv := LinearMap.congr_fun zero v
  simpa [word_append, word, Module.End.mul_apply, hv] using onv

/-- One fixed binary zero at the right of the variable prefix gives the
three-difference bound on every leading input column. -/
theorem strict_source_singular_f_binary_pad_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det ≠ 0)
    (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I .f).mulVecLin x) = 0 := by
  apply strict_source_singular_f_padded_word_zero I hw h00 hs s o source hc hf ht _ _ w hwc
  rw [source_componentProject_digit I s source .f trivial]
  exact LinearMap.mem_range_self _ _

end
end LogicUnity.Lanes.AstraC4
