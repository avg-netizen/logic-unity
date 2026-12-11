import LogicUnity.Lanes.AstraC4.ThreeStateSingletonPersistence

/-! A left ternary factor annihilates three binary differences at a matching sink. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

private theorem sink_digit_coordinate (I : MatrixInterp 4) (s : Fin 4)
    (sink : SinkSingleton I s) (a : Sym) (ha : IsDigit a) (x : V4) :
    (leading I a).mulVecLin x s = leading I a s s * x s := by
  change ∑ j, leading I a s j * x j = _
  apply Finset.sum_eq_single s
  · intro j _ hj
    rw [sink a ha j hj, zero_mul]
  · simp

/-- At a sink, extension by zero intertwines each three-state digit with the full leading digit. -/
theorem sink_componentInclude_digit (I : MatrixInterp 4) (s : Fin 4)
    (sink : SinkSingleton I s) (a : Sym) (ha : IsDigit a) (x : Fin 3 → ℝ) :
    componentInclude (threeStateEmbedding s) (threeStateDigit I s a x) =
      (leading I a).mulVecLin (componentInclude (threeStateEmbedding s) x) := by
  let e := threeStateEmbedding s
  have out : s ∉ Set.range e := fun ⟨j, hj⟩ => s.succAbove_ne j hj
  funext i
  by_cases hi : i = s
  · subst i
    rw [componentInclude_out _ _ out, sink_digit_coordinate I s sink a ha,
      componentInclude_out _ _ out, mul_zero]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    change componentInclude e _ (e k) = _
    rw [componentInclude_at]
    change ∑ j, leading I a (e k) (e j) * x j =
      ∑ j, leading I a (e k) j * componentInclude e x j
    apply Fintype.sum_of_injective e e.injective
    · intro j hj
      rw [componentInclude_out _ _ hj, mul_zero]
    · intro j
      rw [componentInclude_at]

private theorem sink_word_enters_component (I : MatrixInterp 4) (s : Fin 4)
    (sink : SinkSingleton I s) (diag : leading I .t s s = leading I .f s s)
    (x : V4) :
    wordSpace (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin x 1 ≤
      (componentInclude (threeStateEmbedding s)).range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  let y := word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w x
  have hy : y s = 0 := by
    change word _ _ w x s = 0
    induction w with
    | nil => simp at hw
    | cons b w ih =>
      cases b
      · change (leading I .f).mulVecLin _ s = 0
        rw [sink_digit_coordinate I s sink .f trivial]
        exact mul_eq_zero.mpr (Or.inr (ih (by simpa using hw)))
      · change ((leading I .t - leading I .f) *ᵥ _) s = 0
        rw [Matrix.sub_mulVec, Pi.sub_apply]
        change (leading I .t).mulVecLin _ s - (leading I .f).mulVecLin _ s = 0
        rw [sink_digit_coordinate I s sink .t trivial, sink_digit_coordinate I s sink .f trivial,
          diag, sub_self]
  refine ⟨componentProject (threeStateEmbedding s) y, ?_⟩
  change componentInclude _ _ = y
  funext i
  by_cases hi : i = s
  · subst i
    exact (componentInclude_out _ _ (fun ⟨j, hj⟩ => s.succAbove_ne j hj)).trans hy.symm
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    exact componentInclude_at (threeStateEmbedding s) _ j

/-- A ternary digit on the left annihilates every leading word with at least three
differences when the sink has equal binary diagonals and its complement has regular binaries. -/
theorem strict_sink_three_state_trit_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (diag : leading I .t s s = leading I .f s s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (c : Fin 3) (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    (leading I (tritSym c)).mulVecLin
      (word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w x) = 0 := by
  let D := threeStateDigit I s
  let J := componentInclude (threeStateEmbedding s)
  let F := (leading I .f).mulVecLin
  let E := (leading I .t - leading I .f).mulVecLin
  let P := (leading I (tritSym c)).mulVecLin
  obtain ⟨rank, compl, _, kill⟩ := strict_persistent_three_state_component_structure I hw h00 hs
    s o hc hf ht (strict_three_state_persistent_of_matching_singleton I hw h00 hs s o hc diag)
  have rel := componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  obtain ⟨_, kB, kC, kF, kT, _⟩ := ternary_kernel_geometry (by simp : Module.finrank ℝ (Fin 3 → ℝ) = 3)
    rel (threeStateDigit_bijective I s o hc .f hf) (threeStateDigit_bijective I s o hc .t ht) rank
  let L := (D .d0).ker
  have stay (u : List Bool) (v : Fin 3 → ℝ) (hv : v ∈ L) : word (D .f) (D .t - D .f) u v ∈ L := by
    induction u with
    | nil => exact hv
    | cons b u ih =>
      cases b
      · exact kF.le (Submodule.mem_map_of_mem ih)
      · exact L.sub_mem (kT.le (Submodule.mem_map_of_mem ih)) (kF.le (Submodule.mem_map_of_mem ih))
  have inLine (u : List Bool) (hu : 2 ≤ u.count true) (v : Fin 3 → ℝ) :
      word (D .f) (D .t - D .f) u v ∈ L := by
    obtain ⟨p, hp, l, hl, rfl⟩ := Submodule.mem_sup.mp (show v ∈ (D .d0).range ⊔ L by
      rw [compl.sup_eq_top]; trivial)
    rw [map_add, kill u hu p hp, zero_add]
    exact stay u l hl
  have kernel : (D (tritSym c)).ker = L := by
    fin_cases c
    · rfl
    · exact kB
    · exact kC
  have incl (a : Sym) (ha : IsDigit a) (v) : J (D a v) = (leading I a).mulVecLin (J v) :=
    sink_componentInclude_digit I s sink a ha v
  have diff (v) : J ((D .t - D .f) v) = E (J v) := by
    change J (D .t v - D .f v) = (leading I .t - leading I .f) *ᵥ J v
    rw [map_sub, Matrix.sub_mulVec, incl .t trivial, incl .f trivial]
    rfl
  have step (y : V4) (hy : y ∈ J.range) : wordSpace F E y 2 ≤ P.ker := by
    obtain ⟨v, rfl⟩ := hy
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    rw [← word_intertwines (D .f) (D .t - D .f) F E J (incl .f trivial) diff]
    apply LinearMap.mem_ker.mpr
    change (leading I (tritSym c)).mulVecLin (J _) = 0
    rw [← incl _ (by fin_cases c <;> trivial)]
    have hk := kernel ▸ inLine u hu v
    rw [LinearMap.mem_ker.mp hk, map_zero]
  exact wordSpace_le_of_filtration F E x (sink_word_enters_component I s sink diag x) step
    (word_mem F E x 3 w hwc)

end
end LogicUnity.Lanes.AstraC4
