import LogicUnity.Lanes.AstraC4.ThreeStateComponentGeometry
import LogicUnity.Lanes.AstraC4.ThreeStateIncidentDescent
import LogicUnity.Lanes.AstraC4.ThreeStateSplitPersistence
import LogicUnity.Lanes.AstraC4.NilpotentTernaryComponent
import LogicUnity.Lanes.AstraC4.PersistentLocalDifference

/-! Binary difference bounds on the three-state complement of a source singleton. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

private theorem source_three_state_word_bound_contradiction (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (k : ℕ) (hk : 1 ≤ k)
    (hzero : ∀ w : List Bool, k ≤ w.count true →
      word (threeStateDigit I s .f) (threeStateDigit I s .t - threeStateDigit I s .f) w = 0) :
    False := by
  have padZero (w : List Bool) (hwc : k ≤ w.count true) :
      word (localDigit I o .f).mulVecLin
        (localDigit I o .t - localDigit I o .f).mulVecLin w = 0 := by
    have h := local_bitTerm_zero_of_componentMinor I o (threeStateEmbedding s)
      (threeState_class_range I s o hc) k hk hzero w hwc
    apply LinearMap.ext
    intro x
    rw [difference_word_apply, h, Matrix.zero_mulVec, LinearMap.zero_apply]
  have leadingZero := leading_word_zero_of_source_component I s o source hc
    (sourceSingleton_binary_eq I s source h00 hw hs) k padZero
  exact strict_dim4_infinite_bitDegree I hw h00 hs
    ⟨k + 1, bitDegree_of_leading_word_zero I (k + 1) leadingZero⟩

/-- On a three-state component with regular binaries and rank-two ternary
zero, persistence requires a complementary kernel line where the binaries
disagree. Two differences suffice to annihilate the ternary image plane. -/
theorem persistent_three_state_component_structure (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (o : Fin 4) (e : Fin 3 ↪ Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (bf : Function.Bijective (componentMinor I e .f).mulVecLin)
    (bt : Function.Bijective (componentMinor I e .t).mulVecLin)
    (hA : (componentMinor I e .d0).rank = 2)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      word (componentMinor I e .f).mulVecLin
        ((componentMinor I e .t).mulVecLin - (componentMinor I e .f).mulVecLin) w ≠ 0) :
    let D := fun a => (componentMinor I e a).mulVecLin
    let A := D .d0
    IsCompl A.range A.ker ∧ (∃ x ∈ A.ker, D .t x ≠ D .f x) ∧
      ∀ w : List Bool, 2 ≤ w.count true → ∀ x ∈ A.range,
        word (D .f) (D .t - D .f) w x = 0 := by
  have rel := componentMinor_linearRadix I o e hc hw
  have dim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have escapes := component_ternary_image_not_le_kernel I o e hc hw bf bt hA
  have split : ¬ (componentMinor I e .d0).mulVecLin.ker ≤
      (componentMinor I e .d0).mulVecLin.range := by
    intro incident
    obtain ⟨w, hwc, hn⟩ := persistent 2
    exact hn (three_state_incident_two_differences_zero dim rel bf bt hA incident escapes w hwc)
  exact ⟨three_state_image_ker_compl_of_nonincident dim hA split,
    (three_state_split_persistent_iff_kernel_disagreement dim rel bf bt hA split).mp persistent,
    three_state_split_two_differences_zero_on_range dim rel bf bt hA split⟩

/-- Any persistent three-state component of a strict candidate with regular
binary digits has rank-two ternary image and a complementary kernel line.
The fourth state's position in the support is unrestricted. -/
theorem strict_persistent_three_state_component_structure (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    let D := threeStateDigit I s
    let A := D .d0
    Module.finrank ℝ A.range = 2 ∧ IsCompl A.range A.ker ∧
      (∃ x ∈ A.ker, D .t x ≠ D .f x) ∧
      ∀ w : List Bool, 2 ≤ w.count true → ∀ x ∈ A.range,
        word (D .f) (D .t - D .f) w x = 0 := by
  let e := threeStateEmbedding s
  have hclass := threeState_class_range I s o hc
  have bf := threeStateDigit_bijective I s o hc .f hf
  have bt := threeStateDigit_bijective I s o hc .t ht
  have rel := componentMinor_linearRadix I o e hclass hw
  have singular := local_middle_singular_of_persistent I hw h00 o hf persistent
  have hB := strict_singular_three_state_rank_two I hw h00 hs s o hc .d1 trivial singular
  have hA : Module.finrank ℝ (threeStateDigit I s .d0).range = 2 := by
    rw [← (rel.common_image bf bt).1]
    exact hB
  exact ⟨hA, persistent_three_state_component_structure I hw o e hclass bf bt hA
    (componentMinor_persistent_of_local I o e hclass persistent)⟩

/-- A strict source-singleton candidate with regular binary digits on the
three-state component requires a split ternary kernel carrying unequal binary actions. -/
theorem strict_source_three_state_component_structure (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0) :
    let D := threeStateDigit I s
    let A := D .d0
    IsCompl A.range A.ker ∧ (∃ x ∈ A.ker, D .t x ≠ D .f x) ∧
      ∀ w : List Bool, 2 ≤ w.count true → ∀ x ∈ A.range,
        word (D .f) (D .t - D .f) w x = 0 := by
  obtain ⟨_, bf, bt, hA⟩ := strict_source_three_state_geometry I hw h00 hs s o source hc hf ht
  apply persistent_three_state_component_structure I hw o (threeStateEmbedding s)
    (threeState_class_range I s o hc) bf bt hA
  intro k
  by_contra! hzero
  exact source_three_state_word_bound_contradiction I hw h00 hs s o source hc
    (max k 1) (le_max_right _ _) (fun w hwc => hzero w ((le_max_left _ _).trans hwc))

end
end LogicUnity.Lanes.AstraC4
