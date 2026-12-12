import LogicUnity.Lanes.AstraC4.SourceBothSingular
import LogicUnity.Lanes.AstraC4.SinkSingularGeometry
import LogicUnity.Lanes.AstraC4.SinkBinaryExclusion
import LogicUnity.Lanes.AstraC4.SinkQuotientDegree

/-! Common binary image planes and trit padding on a three-state sink complement. -/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module DifferenceSpace

noncomputable section

private theorem word_enters_common_binary_image {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F T : Module.End ℝ V) (same : T.range = F.range) (w : List Bool)
    (hw : 1 ≤ w.count true) (x : V) : word F (T-F) w x ∈ F.range := by
  cases w with
  | nil => simp at hw
  | cons b u =>
    cases b
    · exact LinearMap.mem_range_self _ _
    · exact F.range.sub_mem (same ▸ LinearMap.mem_range_self T _) (LinearMap.mem_range_self F _)

/-- Persistence excludes a common binary plane filled by the middle trit. -/
theorem strict_sink_not_full_middle_on_common_binary_image (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) :
    let D := threeStateDigit I s
    ¬ ((D .t).range = (D .f).range ∧ (D .f).range.map (D .d1) = (D .f).range) := by
  let D := threeStateDigit I s
  have rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) :=
    componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  change ¬ ((D .t).range = (D .f).range ∧ (D .f).range.map (D .d1) = (D .f).range)
  rintro ⟨same,bp⟩
  obtain ⟨_, rf, ff, _⟩ := strict_sink_three_state_singular_f_split I hw h00 hs s o sink hc hf
  have fp : (D .f).range.map (D .f) = (D .f).range := by
    apply Submodule.eq_of_le_of_finrank_le LinearMap.map_le_range
    rw [← LinearMap.range_comp]
    exact (rf.trans ff.symm).le
  obtain ⟨w,hwc,hn⟩ := componentMinor_persistent_of_local I o (threeStateEmbedding s)
    (threeState_class_range I s o hc) (strict_sink_three_state_persistent I hw h00 hs s o sink hc) 3
  apply hn
  apply LinearMap.ext
  intro x
  exact word_mem_then_zero (D .f) (D .t-D .f) x (D .f).range 1 2
    (fun u hu => word_enters_common_binary_image _ _ same u hu x)
    (fun y hy u hu => binary_plane_word_zero rel rf fp same bp u hu y hy) w hwc

/-- With both binary digits singular, each ternary endpoint is singular on the complement. -/
theorem strict_sink_both_singular_ternary_endpoints (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det = 0) :
    (localDigit I o .d0).det = 0 ∧ (localDigit I o .d2).det = 0 := by
  let D := threeStateDigit I s
  have rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) :=
    componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  have rf := strict_singular_three_state_rank_two I hw h00 hs s o hc .f trivial hf
  have rt := strict_singular_three_state_rank_two I hw h00 hs s o hc .t trivial ht
  have forbid := strict_sink_not_full_middle_on_common_binary_image I hw h00 hs s o sink hc hf
  constructor
  · by_contra ha
    exact forbid (regular_endpoint_images rel (threeStateDigit_bijective I s o hc .d0 ha)
      (rf.trans rt.symm))
  · by_contra hC
    obtain ⟨eq, bp⟩ := regular_endpoint_images rel.reverse_digits
      (threeStateDigit_bijective I s o hc .d2 hC) (rt.trans rf.symm)
    exact forbid ⟨eq.symm, eq.symm ▸ bp⟩

/-- When both binary digits and the middle trit are singular, the binaries have
a common image plane and the four indicated mixed products have rank one. -/
theorem strict_sink_singular_mixed_ranks (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det = 0)
    (hb : (localDigit I o .d1).det = 0) :
    let D := threeStateDigit I s
    (D .t).range = (D .f).range ∧ finrank ℝ (D .t * D .t).range = 2 ∧
      finrank ℝ (D .f * D .d1).range = 1 ∧ finrank ℝ (D .f * D .d2).range = 1 ∧
      finrank ℝ (D .t * D .d0).range = 1 ∧ finrank ℝ (D .t * D .d1).range = 1 := by
  let D := threeStateDigit I s
  have rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) :=
    componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  obtain ⟨_, rf, ff, _⟩ := strict_sink_three_state_singular_f_split I hw h00 hs s o sink hc hf
  obtain ⟨ha,hc'⟩ := strict_sink_both_singular_ternary_endpoints I hw h00 hs s o sink hc hf ht
  have rank := strict_singular_three_state_rank_two I hw h00 hs s o hc
  exact singular_component_mixed_ranks D rel rf (rank .t trivial ht) (rank .d0 trivial ha)
    (rank .d1 trivial hb) (rank .d2 trivial hc') ff
    (strict_sink_not_full_middle_on_common_binary_image I hw h00 hs s o sink hc hf)

/-- At a matching sink, the first difference clears the sink coordinate, the next
enters the binary plane, and one further difference lies in each ternary kernel. -/
theorem strict_sink_singular_matched_trit_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det = 0)
    (hb : (localDigit I o .d1).det = 0)
    (diag : leading I .t s s = leading I .f s s) (c : Fin 3) (x : V4)
    (w : List Bool) (hwc : 3 ≤ w.count true) :
    (leading I (tritSym c)).mulVecLin
      (word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin w x) = 0 := by
  let D := threeStateDigit I s
  have rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) :=
    componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  obtain ⟨_, rf, ff, _⟩ := strict_sink_three_state_singular_f_split I hw h00 hs s o sink hc hf
  obtain ⟨same, tt, fb, _⟩ := strict_sink_singular_mixed_ranks I hw h00 hs s o sink hc hf ht hb
  let F := (leading I .f).mulVecLin
  let E := (leading I .t - leading I .f).mulVecLin
  let J := componentInclude (threeStateEmbedding s)
  let G := (leading I (tritSym c)).mulVecLin
  have inner (v : Fin 3 → ℝ) : wordSpace (D .f) (D .t-D .f) v 2 ≤ (D (tritSym c)).ker := by
    apply wordSpace_le_of_filtration (k := 1) (l := 1) (S := (D .f).range)
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      exact word_enters_common_binary_image _ _ same u hu v
    · intro y hy
      apply Submodule.span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      exact (common_binary_plane_trit_bounds D rel rf ff same tt fb c y hy u hu).2
  have step (y : V4) (hy : y ∈ J.range) : wordSpace F E y 2 ≤ G.ker := by
    obtain ⟨v,rfl⟩ := hy
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    rw [← sink_included_word I s sink u v]
    change (leading I (tritSym c)).mulVecLin (J _) = 0
    rw [← sink_componentInclude_digit I s sink _ (by fin_cases c <;> trivial)]
    rw [LinearMap.mem_ker.mp (inner v (word_mem _ _ v 2 u hu)), map_zero]
  exact wordSpace_le_of_filtration F E x (sink_word_enters_component I s sink diag x) step
    (word_mem F E x 3 w hwc)

/-- Two middle trits and two differences annihilate the column. The rightmost trit
clears the sink, and the adjacent binary letter exchanges across the other trit. -/
theorem strict_sink_both_singular_two_middle_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det = 0)
    (hb : (localDigit I o .d1).det = 0)
    (hz : leading I .d1 s s = 0) (x : V4) (w : List Bool) (hwc : 2 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin w
      ((leading I .d1).mulVecLin ((leading I .d1).mulVecLin x)) = 0 := by
  let D := threeStateDigit I s
  have rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) :=
    componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  obtain ⟨_, rf, ff, _⟩ := strict_sink_three_state_singular_f_split I hw h00 hs s o sink hc hf
  obtain ⟨same, tt, fb, _⟩ := strict_sink_singular_mixed_ranks I hw h00 hs s o sink hc hf ht hb
  obtain ⟨v,hv⟩ := sink_zero_digit_included I s sink .d1 trivial hz x
  rw [← hv, ← sink_componentInclude_digit I s sink .d1 trivial, ← sink_included_word I s sink]
  suffices h : word (D .f) (D .t-D .f) w (D .d1 v) = 0 by rw [h, map_zero]
  induction w using List.reverseRecOn with
  | nil => simp at hwc
  | append_singleton u b _ =>
    have hu : 1 ≤ u.count true := by
      rw [List.count_append] at hwc
      have bound : [b].count true ≤ 1 := by cases b <;> decide
      omega
    have kf := (common_binary_plane_trit_bounds D rel rf ff same tt fb 2 (D .f v)
      (LinearMap.mem_range_self _ _) u hu).1
    have kt := (common_binary_plane_trit_bounds D rel rf ff same tt fb 0 (D .t v)
      (same ▸ LinearMap.mem_range_self _ _) u hu).1
    have ef : D .f (D .d1 v) = D .d0 (D .t v) := LinearMap.congr_fun rel.f1 v
    have et : D .t (D .d1 v) = D .d2 (D .f v) := LinearMap.congr_fun rel.t1 v
    rw [word_append, Module.End.mul_apply]
    cases b
    · change word _ _ u (D .f (D .d1 v)) = 0
      rw [ef]
      exact kt
    · change word _ _ u (D .t (D .d1 v) - D .f (D .d1 v)) = 0
      rw [et, ef, map_sub]
      exact sub_eq_zero.mpr (kf.trans kt.symm)

/-- For two singular binary digits and invertible middle trit, the binary digits
and ternary zero have the same kernel. Each image is disjoint from that kernel. -/
theorem regular_middle_common_kernel {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {F T A B C : Module.End ℝ V} (rel : LinearRadix F T A B C)
    (bb : Function.Bijective B) (rf : finrank ℝ F.range = 2) (rt : finrank ℝ T.range = 2)
    (ra : finrank ℝ A.range = 2) (rc : finrank ℝ C.range = 2) (df : Disjoint F.range F.ker) :
    T.ker = F.ker ∧ A.ker = F.ker ∧ Disjoint T.range F.ker ∧ Disjoint A.range F.ker := by
  have full (G H L : Module.End ℝ V) (eq : G * B = H * L)
      (dim : finrank ℝ G.range = finrank ℝ H.range) : G.range = H.range := by
    apply Submodule.eq_of_le_of_finrank_le _ dim.ge
    have eq' : G.comp B = H.comp L := eq
    rw [← LinearMap.range_comp_of_range_eq_top G (LinearMap.range_eq_top.mpr bb.2), eq']
    exact LinearMap.range_comp_le_range _ _
  have af := (full F A T rel.f1 (rf.trans ra.symm)).symm
  have ct := (full T C F rel.t1 (rt.trans rc.symm)).symm
  have fa : F.ker ≤ A.ker := by
    intro x hx
    have mem : A x ∈ F.ker := by
      change F (A x) = 0
      rw [show F (A x) = A (F x) from LinearMap.congr_fun rel.f0 x, show F x = 0 from hx, map_zero]
    exact (Submodule.disjoint_def.mp df) _ (af ▸ LinearMap.mem_range_self A x) mem
  have at' : A.ker ≤ T.ker := by
    intro x hx
    apply bb.1
    change B (T x) = B 0
    rw [show B (T x) = T (A x) from LinearMap.congr_fun rel.t0.symm x, show A x = 0 from hx, map_zero, map_zero]
  have fdim := F.finrank_range_add_finrank_ker
  have tdim := T.finrank_range_add_finrank_ker
  have adim := A.finrank_range_add_finrank_ker
  have dt : Disjoint T.range F.ker := by
    apply Submodule.disjoint_ker_of_finrank_le
    rw [← ct, ← LinearMap.range_comp, show F.comp C = B.comp F from rel.f2,
      LinearMap.range_comp, (Submodule.equivMapOfInjective B bb.1 F.range).finrank_eq.symm]
    omega
  exact ⟨(Submodule.eq_of_le_of_finrank_le (fa.trans at') (by omega)).symm,
    (Submodule.eq_of_le_of_finrank_le fa (by omega)).symm, dt, af.symm ▸ df⟩

/-- A strict sink with two singular binary component digits has regular middle trit. -/
theorem strict_sink_both_singular_middle_regular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det = 0) :
    (localDigit I o .d1).det ≠ 0 := by
  intro hb
  by_cases diag : leading I .t s s = leading I .f s s
  · exact no_strict_of_sink_padded_bit_model I hw h00 (sink_pad_model_of_trit_word_zero I 5 2
      (strict_sink_singular_matched_trit_word_zero I hw h00 hs s o sink hc hf ht hb diag)) r hs
  have hz := (sinkSingleton_unequal_ternary I s sink hw diag).1
  have pad : linearWord I (([1,1] : List (Fin 3)).map tritSym) =
      leading I .d1 * leading I .d1 := by
    change (I.eval [.d1,.d1]).submatrix Fin.castSucc Fin.castSucc = _
    rw [leading_eval]
    simp
  have model := pad_bit_model_of_right_context_where I 6 2 1 (List.map tritSym)
    (fun c => c == [1,1]) (by
      intro c _ allowed w hwc x
      rw [beq_iff_eq.mp allowed, pad, ← Matrix.mulVec_mulVec, ← difference_word_apply]
      exact strict_sink_both_singular_two_middle_word_zero I hw h00 hs s o sink hc hf ht hb hz x w
        (by omega))
  exact no_strict_of_sink_middle_padded_bit_model I hw h00 model r hs

/-- Two singular binary digits on the three-state complement of a sink singleton
are incompatible with strict orientation. -/
theorem no_strict_of_sink_both_singular_binaries (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det = 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  let D := threeStateDigit I s
  have rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) :=
    componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  have hb := strict_sink_both_singular_middle_regular I hw h00 hs s o sink hc hf ht
  obtain ⟨ha,hc'⟩ := strict_sink_both_singular_ternary_endpoints I hw h00 hs s o sink hc hf ht
  obtain ⟨_,rf,_,split⟩ := strict_sink_three_state_singular_f_split I hw h00 hs s o sink hc hf
  have rank := strict_singular_three_state_rank_two I hw h00 hs s o hc
  obtain ⟨tk,ak,dt,da⟩ := regular_middle_common_kernel rel (threeStateDigit_bijective I s o hc .d1 hb)
    rf (rank .t trivial ht) (rank .d0 trivial ha) (rank .d2 trivial hc') split.disjoint
  obtain ⟨w,hwc,hn⟩ := componentMinor_persistent_of_local I o (threeStateEmbedding s)
    (threeState_class_range I s o hc) (strict_sink_three_state_persistent I hw h00 hs s o sink hc) 3
  exact hn (rel.three_differences_zero_of_common_kernel rf tk ak split.disjoint dt da w hwc)

end
end LogicUnity.Lanes.AstraC4
