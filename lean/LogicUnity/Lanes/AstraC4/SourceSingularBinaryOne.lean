import LogicUnity.Lanes.AstraC4.OneSingularBinaryStability
import LogicUnity.Lanes.AstraC4.SourceRegularExclusion

/-! A ternary pad on a source component with singular binary one. -/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module DifferenceSpace

noncomputable section

/-- On the binary-one image plane, two differences kill every column when
binary zero is regular and ternary one also has rank two. -/
theorem LinearRadix.two_differences_zero_on_binary_one_range
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {F T A B C : Module.End ℝ V} (rel : LinearRadix F T A B C) (hf : Function.Bijective F)
    (rt : finrank ℝ T.range = 2) (rb : finrank ℝ B.range = 2)
    (w : List Bool) (hw : 2 ≤ w.count true) (x : V) (hx : x ∈ T.range) :
    word F (T - F) w x = 0 := by
  let P := T.range
  have split := rel.reverse_digits.image_ker_compl_of_regular_binary_one hf (rt.trans rb.symm)
  obtain ⟨cr, br, _, _, fp, _, ap, _⟩ := rel.reverse_digits.regular_binary_one_geometry hf (rt.trans rb.symm)
  have tp : P.map T ≤ P := LinearMap.map_le_range
  have bp : P.map B ≤ P := LinearMap.map_le_range.trans br.le
  have cp : P.map C ≤ P := LinearMap.map_le_range.trans cr.le
  let f := ternaryRestrict P F fp.le
  let t := ternaryRestrict P T tp
  have uf : IsUnit f := (Module.End.isUnit_iff _).mpr
    (ternaryRestrictEquiv P (LinearEquiv.ofBijective F hf) fp).bijective
  have ut : IsUnit t := ternaryRestrict_isUnit_of_disjoint P tp split.disjoint
  have ha : Disjoint P A.ker := Submodule.disjoint_ker_of_finrank_le A (by rw [show P.map A = P from ap])
  have ua := ternaryRestrict_isUnit_of_disjoint P ap.le ha
  have zero := (rel.restrict P fp.le tp ap.le bp cp).two_differences_zero_dim_two rt uf ut ua w hw
  have eq := word_intertwines f (t - f) F (T - F) P.subtype (fun _ => rfl) (fun _ => rfl) w ⟨x, hx⟩
  change word f (t - f) w = 0 at zero
  rw [zero, LinearMap.zero_apply, map_zero] at eq
  exact eq.symm

/-- A projected column in the image of binary one is killed by three
differences on the full four-dimensional space. -/
theorem strict_source_singular_t_padded_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0)
    (x : V4) (hx : componentProject (threeStateEmbedding s) x ∈ (threeStateDigit I s .t).range)
    (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w x = 0 := by
  let D := threeStateDigit I s
  have rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) :=
    componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  have bf := threeStateDigit_bijective I s o hc .f hf
  have rt : finrank ℝ (D .t).range = 2 := strict_singular_three_state_rank_two I hw h00 hs s o hc .t trivial ht
  have rb : finrank ℝ (D .d1).range = 2 := strict_source_component_middle_rank_two I hw h00 hs s o source hc
  exact source_word_zero_of_projected_word_zero I s source
    (sourceSingleton_binary_eq I s source h00 hw hs) x 2
    (fun u hu => rel.two_differences_zero_on_binary_one_range bf rt rb u hu _ hx) w hwc

/-- A single binary one on the right puts every column in the padded domain. -/
theorem strict_source_singular_t_binary_pad_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0)
    (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I .t).mulVecLin x) = 0 := by
  apply strict_source_singular_t_padded_word_zero I hw h00 hs s o source hc hf ht _ _ w hwc
  rw [source_componentProject_digit I s source .t trivial]
  exact LinearMap.mem_range_self _ _

/-- Three differences kill a right trit pad whenever binary one and ternary
zero are singular and binary zero is regular on the source complement. -/
theorem strict_source_singular_t_trit_pad_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0)
    (hA : (localDigit I o .d0).det = 0)
    (c : Fin 3) (x : V4) (w : List Bool) (hwc : 3 ≤ w.count true) :
    word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w
      ((leading I (tritSym c)).mulVecLin x) = 0 := by
  let D := threeStateDigit I s
  have rel : LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) :=
    componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  have bf := threeStateDigit_bijective I s o hc .f hf
  have rt : finrank ℝ (D .t).range = 2 := strict_singular_three_state_rank_two I hw h00 hs s o hc .t trivial ht
  have rb : finrank ℝ (D .d1).range = 2 := strict_source_component_middle_rank_two I hw h00 hs s o source hc
  have ra : finrank ℝ (D .d0).range = 2 := strict_singular_three_state_rank_two I hw h00 hs s o hc .d0 trivial hA
  obtain ⟨cr, br, _, _, _, _, ap, _⟩ := rel.reverse_digits.regular_binary_one_geometry bf (rt.trans rb.symm)
  have ar : (D .d0).range = (D .t).range := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le _ (ra.trans rt.symm).le
    rw [← ap]
    exact LinearMap.map_le_range
  apply strict_source_singular_t_padded_word_zero I hw h00 hs s o source hc hf ht _ _ w hwc
  rw [source_componentProject_digit I s source _ (by fin_cases c <;> trivial)]
  have mem := LinearMap.mem_range_self (D (tritSym c)) (componentProject (threeStateEmbedding s) x)
  fin_cases c
  · exact ar ▸ mem
  · exact br ▸ mem
  · exact cr ▸ mem

/-- In every strict source candidate with regular binary zero and singular
binary one, ternary zero is regular on the complementary component. -/
theorem strict_source_regular_f_singular_t_ternary_zero_regular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0) :
    (localDigit I o .d0).det ≠ 0 := by
  intro hA
  have model := pad_bit_model_of_single_trit I 5 2
    (fun c x w hwc => strict_source_singular_t_trit_pad_zero I hw h00 hs s o source hc hf ht hA c x w (by omega))
  exact no_strict_of_source_padded_bit_model I hw h00 model r hs

end
end LogicUnity.Lanes.AstraC4
