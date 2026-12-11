import LogicUnity.Lanes.AstraC4.ComponentRestriction
import LogicUnity.Lanes.AstraC4.SourceBlockDegree

/-! Exact radix geometry in the three coordinates complementary to a source singleton. -/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

noncomputable section

/-- Enumerate the three coordinates distinct from `s`, in their original order. -/
abbrev threeStateEmbedding (s : Fin 4) : Fin 3 ↪ Fin 4 := s.succAboveEmb

/-- A complementary support class is the range of its three-coordinate enumeration. -/
theorem threeState_class_range (I : MatrixInterp 4) (s o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ≠ s) (i : Fin 4) :
    InClass I o i ↔ i ∈ Set.range (threeStateEmbedding s) := by
  rw [hc]
  exact ⟨Fin.exists_succAbove_eq, fun ⟨j, hj⟩ => hj ▸ s.succAbove_ne j⟩

/-- The linear action of the original digit on the three complementary coordinates. -/
abbrev threeStateDigit (I : MatrixInterp 4) (s : Fin 4) (a : Sym) :
    Module.End ℝ (Fin 3 → ℝ) :=
  (componentMinor I (threeStateEmbedding s) a).mulVecLin

/-- Projection drops the source coordinate and intertwines every leading digit. -/
theorem source_componentProject_digit (I : MatrixInterp 4) (s : Fin 4)
    (source : SourceSingleton I s) (a : Sym) (ha : IsDigit a) (x : V4) :
    componentProject (threeStateEmbedding s) ((leading I a).mulVecLin x) =
      threeStateDigit I s a (componentProject (threeStateEmbedding s) x) := by
  classical
  funext i
  change ∑ j, leading I a (s.succAbove i) j * x j =
    ∑ j, leading I a (s.succAbove i) (s.succAbove j) * x (s.succAbove j)
  symm
  apply Fintype.sum_of_injective (threeStateEmbedding s) (threeStateEmbedding s).injective
  · intro j hj
    have eq : j = s := by
      by_contra ne
      exact hj (Fin.exists_succAbove_eq ne)
    subst j
    rw [source a ha _ (s.succAbove_ne i), zero_mul]
  · intro j
    rfl

/-- Regularity of a padded digit gives bijectivity of its actual three-state action. -/
theorem threeStateDigit_bijective (I : MatrixInterp 4) (s o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i ≠ s) (a : Sym) (reg : (localDigit I o a).det ≠ 0) :
    Function.Bijective (threeStateDigit I s a) := by
  rw [local_det_minor I s o hc] at reg
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr reg)
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit, Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩

/-- For regular binary digits on this three-state component, strictness forces the
common ternary image to be a plane. All five actions satisfy the exact radix equations. -/
theorem strict_source_three_state_geometry (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0) :
    let D := threeStateDigit I s
    LinearRadix (D .f) (D .t) (D .d0) (D .d1) (D .d2) ∧
      Function.Bijective (D .f) ∧ Function.Bijective (D .t) ∧
      Module.finrank ℝ (D .d0).range = 2 := by
  have rel := componentMinor_linearRadix I o (threeStateEmbedding s)
    (threeState_class_range I s o hc) hw
  have bf := threeStateDigit_bijective I s o hc .f hf
  have bt := threeStateDigit_bijective I s o hc .t ht
  refine ⟨rel, bf, bt, ?_⟩
  rw [← (rel.common_image bf bt).1]
  exact strict_source_component_middle_rank_two I hw h00 hs s o source hc

end
end LogicUnity.Lanes.AstraC4
