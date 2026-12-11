import LogicUnity.Lanes.AstraC4.SourceThreeStatePersistence

/-! Three binary differences annihilate right-padded columns in the regular-binary source case. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

private theorem source_difference_kills_projection_kernel (I : MatrixInterp 4) (s : Fin 4)
    (source : SourceSingleton I s) (diag : leading I .t s s = leading I .f s s)
    (x : V4) (hx : x ∈ (componentProject (threeStateEmbedding s)).ker) :
    (leading I .t - leading I .f).mulVecLin x = 0 := by
  funext i
  change ∑ j, (leading I .t i j - leading I .f i j) * x j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = s
  · subst j
    by_cases hi : i = s
    · subst i; rw [diag, sub_self, zero_mul]
    · rw [source .t trivial i hi, source .f trivial i hi, sub_self, zero_mul]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [show x (s.succAbove k) = 0 from congrFun (LinearMap.mem_ker.mp hx) k, mul_zero]

/-- Once a difference word sends a projected vector to zero, one more difference
kills the remaining source coordinate. -/
theorem source_word_zero_of_projected_word_zero (I : MatrixInterp 4) (s : Fin 4)
    (source : SourceSingleton I s) (diag : leading I .t s s = leading I .f s s)
    (x : V4) (k : ℕ)
    (projectedZero : ∀ u : List Bool, k ≤ u.count true →
      word (threeStateDigit I s .f) (threeStateDigit I s .t - threeStateDigit I s .f) u
        (componentProject (threeStateEmbedding s) x) = 0)
    (w : List Bool) (hw : k + 1 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w x = 0 := by
  let F := (leading I .f).mulVecLin
  let E := (leading I .t - leading I .f).mulVecLin
  let f := threeStateDigit I s .f
  let e := threeStateDigit I s .t - f
  let J := componentProject (threeStateEmbedding s)
  have hF : ∀ v, J (F v) = f (J v) := source_componentProject_digit I s source .f trivial
  have hE (v : V4) : J (E v) = e (J v) := by
    change J ((leading I .t - leading I .f) *ᵥ v) = _
    rw [Matrix.sub_mulVec, map_sub]
    change J ((leading I .t).mulVecLin v) - J (F v) = threeStateDigit I s .t (J v) - f (J v)
    exact congrArg₂ (· - ·) (source_componentProject_digit I s source .t trivial v) (hF v)
  have project := word_intertwines F E f e J hF hE
  have enters (u : List Bool) (hu : k ≤ u.count true) : word F E u x ∈ J.ker :=
    LinearMap.mem_ker.mpr ((project u x).trans (projectedZero u hu))
  have kills (v : V4) (hv : v ∈ J.ker) (u : List Bool) (hu : 1 ≤ u.count true) :
      word F E u v = 0 := by
    induction u with
    | nil => simp at hu
    | cons b u ih =>
      cases b
      · change F (word F E u v) = 0
        rw [ih (by simpa using hu), map_zero]
      · change E (word F E u v) = 0
        apply source_difference_kills_projection_kernel I s source diag
        apply LinearMap.mem_ker.mpr
        rw [project, LinearMap.mem_ker.mp hv, map_zero]
  exact word_mem_then_zero F E x J.ker k 1 enters kills w hw

/-- Three differences kill any leading column whose projection lies in the
ternary image plane of the regular-binary complementary component. -/
theorem strict_source_three_state_padded_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (x : V4) (hx : componentProject (threeStateEmbedding s) x ∈ (threeStateDigit I s .d0).range)
    (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w x = 0 := by
  obtain ⟨_, _, zero⟩ := strict_source_three_state_component_structure I hw h00 hs s o source hc hf ht
  exact source_word_zero_of_projected_word_zero I s source
    (sourceSingleton_binary_eq I s source h00 hw hs) x 2
    (fun u hu => zero u hu _ hx) w hwc

private theorem source_trit_project_mem (I : MatrixInterp 4) (s : Fin 4)
    (source : SourceSingleton I s) (c : Fin 3) (x : V4)
    (images : (threeStateDigit I s .d1).range = (threeStateDigit I s .d0).range ∧
      (threeStateDigit I s .d2).range = (threeStateDigit I s .d0).range) :
    componentProject (threeStateEmbedding s) ((leading I (tritSym c)).mulVecLin x) ∈
      (threeStateDigit I s .d0).range := by
  rw [source_componentProject_digit I s source _ (by fin_cases c <;> trivial)]
  have mem := LinearMap.mem_range_self (threeStateDigit I s (tritSym c))
    (componentProject (threeStateEmbedding s) x)
  fin_cases c
  · exact mem
  · exact images.1 ▸ mem
  · exact images.2 ▸ mem

/-- An arbitrary leading column padded on the right by a ternary digit lies
in the domain on which three differences annihilate every word. -/
theorem strict_source_three_state_trit_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (c : Fin 3) (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I (tritSym c)).mulVecLin x) = 0 := by
  obtain ⟨rel, bf, bt, _⟩ := strict_source_three_state_geometry I hw h00 hs s o source hc hf ht
  obtain ⟨imB, imC, _, _⟩ := rel.common_image bf bt
  exact strict_source_three_state_padded_word_zero I hw h00 hs s o source hc hf ht _
    (source_trit_project_mem I s source c x ⟨imB, imC⟩) w hwc

/-- The same bound holds with an additional fixed binary zero before the trit. -/
theorem strict_source_three_state_binary_trit_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (c : Fin 3) (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I .f).mulVecLin ((leading I (tritSym c)).mulVecLin x)) = 0 := by
  obtain ⟨rel, bf, bt, _⟩ := strict_source_three_state_geometry I hw h00 hs s o source hc hf ht
  obtain ⟨imB, imC, imF, _⟩ := rel.common_image bf bt
  apply strict_source_three_state_padded_word_zero I hw h00 hs s o source hc hf ht _ _ w hwc
  rw [source_componentProject_digit I s source .f trivial, ← imF]
  exact Submodule.mem_map_of_mem (source_trit_project_mem I s source c x ⟨imB, imC⟩)

end
end LogicUnity.Lanes.AstraC4
