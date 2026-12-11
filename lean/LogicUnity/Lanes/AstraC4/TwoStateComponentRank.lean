import LogicUnity.Lanes.AstraC3.LocalBlocks
import LogicUnity.Lanes.AstraC3.Rank

/-! Determinant and rank of the original two-state principal block of a digit. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix
noncomputable section

variable (I : MatrixInterp 4) (o : Fin 4) (e : Fin 2 ↪ Fin 4)
    (hclass : ∀ j, InClass I o j ↔ j ∈ Set.range e)
include hclass

/-- Reordering the coordinates exhibits the original digit minor and its identity padding. -/
theorem twoState_local_det_minor (a : Sym) :
    (localDigit I o a).det = ((leading I a).submatrix e e).det := by
  classical
  let S := Set.range e
  let q : Fin 2 ⊕ ↥(Sᶜ) ≃ Fin 4 :=
    ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl S)
  let A := (leading I a).submatrix e e
  have left (u : Fin 2) : q (.inl u) = e u := rfl
  have right (v : ↥(Sᶜ)) : q (.inr v) = v.val := rfl
  have inside (u : Fin 2) : InClass I o (e u) := (hclass _).mpr ⟨u, rfl⟩
  have outside (v : ↥(Sᶜ)) : ¬ InClass I o v.val := fun h => v.prop ((hclass _).mp h)
  have disjoint (u : Fin 2) (v : ↥(Sᶜ)) : e u ≠ v.val := fun h => v.prop ⟨u,h⟩
  have block : (localDigit I o a).submatrix q q =
      Matrix.fromBlocks A 0 0 (1 : Matrix ↥(Sᶜ) ↥(Sᶜ) ℝ) := by
    ext (u | v) (u' | v')
    · simp [Matrix.submatrix_apply, left, localDigit, localBlock, inside, A]
    · simp [Matrix.submatrix_apply, left, right, localDigit, localBlock, outside]
      exact Matrix.one_apply_ne (disjoint u v')
    · simp [Matrix.submatrix_apply, left, right, localDigit, localBlock, outside]
      exact Matrix.one_apply_ne (disjoint u' v).symm
    · simp [Matrix.submatrix_apply, right, localDigit, localBlock, outside,
        Matrix.one_apply, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self q (localDigit I o a), block,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- The two complementary identity coordinates add at most two to the minor's rank. -/
theorem twoState_local_rank_le_minor_add_two (a : Sym) :
    (localDigit I o a).rank ≤ ((leading I a).submatrix e e).rank + 2 := by
  classical
  let E : Matrix (Fin 4) (Fin 2) ℝ := fun i u => if e u = i then 1 else 0
  let A := (leading I a).submatrix e e
  let d : Fin 4 → ℝ := fun i => if i ∈ Set.range e then 0 else 1
  have dz (u : Fin 2) : d (e u) = 0 := if_pos ⟨u,rfl⟩
  have done (i : Fin 4) (hi : i ∉ Set.range e) : d i = 1 := if_neg hi
  have out (i : Fin 4) (hi : i ∉ Set.range e) (v : Fin 2) : (E * A) i v = 0 := by
    have neq (u : Fin 2) : e u ≠ i := fun h => hi ⟨u,h⟩
    simp [Matrix.mul_apply, E, neq]
  have pad : localDigit I o a = E * A * Eᵀ + Matrix.diagonal d := by
    ext i j
    by_cases hi : i ∈ Set.range e
    · obtain ⟨u, rfl⟩ := hi
      by_cases hj : j ∈ Set.range e
      · obtain ⟨v, rfl⟩ := hj
        simp [localDigit, localBlock, hclass, Matrix.mul_apply, E, A, Matrix.diagonal,
          dz, mul_ite, ite_mul]
      · have neq (v : Fin 2) : e v ≠ j := fun h => hj ⟨v,h⟩
        simp [localDigit, localBlock, hclass, hj, Matrix.one_apply_ne (neq u),
          Matrix.diagonal, Matrix.mul_apply, E, neq u, neq]
    · simp only [Matrix.add_apply, Matrix.mul_apply, out i hi, zero_mul, Finset.sum_const_zero,
        zero_add]
      simp [localDigit, localBlock, hclass, hi, Matrix.diagonal, Matrix.one_apply, done i hi]
  have count : (Matrix.diagonal d).rank = 2 := by
    rw [Matrix.rank_diagonal]
    have equiv : {i // d i ≠ 0} ≃ ↥((Set.range e)ᶜ) :=
      Equiv.subtypeEquivRight fun i => by
        change d i ≠ 0 ↔ i ∉ Set.range e
        by_cases h : i ∈ Set.range e
        · obtain ⟨u,rfl⟩ := h
          simp only [dz, ne_self_iff_false, Set.mem_range_self, not_true_eq_false]
        · exact ⟨fun _ => h, fun _ => (done i h).trans_ne one_ne_zero⟩
    rw [Fintype.card_congr equiv, Fintype.card_compl_set, Fintype.card_range]
    decide
  have bound : (E * A * Eᵀ).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [pad, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add bound count.le))

/-- Every strict candidate acts nontrivially on each two-state component for each digit. -/
theorem twoState_strict_minor_rank_ge_one (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) {a} (hd : IsDigit a) :
    1 ≤ ((leading I a).submatrix e e).rank := by
  have lower : 3 ≤ (localDigit I o a).rank := (strict_rank_ge_three I hw h00 hs hd).trans
    (rank_localBlock I o _ (leading_supported I hd))
  have upper := twoState_local_rank_le_minor_add_two I o e hclass a
  omega

/-- A singular padded digit in a strict candidate has rank exactly one on its two-state component. -/
theorem twoState_strict_singular_minor_rank_one (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) {a} (hd : IsDigit a)
    (sing : (localDigit I o a).det = 0) : ((leading I a).submatrix e e).rank = 1 := by
  let A := (leading I a).submatrix e e
  have lower := twoState_strict_minor_rank_ge_one I o e hclass hw h00 hs hd
  rw [twoState_local_det_minor I o e hclass] at sing
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr sing
  let K := LinearMap.ker A.mulVecLin
  have mem : v ∈ K := hz
  haveI : Nontrivial K := ⟨⟨⟨v,mem⟩,0,fun eq => hv (congrArg Subtype.val eq)⟩⟩
  have pos := Module.finrank_pos (R := ℝ) (M := K)
  have dim := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℝ K = Module.finrank ℝ (Fin 2 → ℝ) at dim
  rw [Module.finrank_fin_fun] at dim
  change 1 ≤ A.rank at lower
  change A.rank = 1
  omega

/-- A regular padded digit acts bijectively on the two coordinates of its component. -/
theorem twoState_minor_bijective_of_regular (a : Sym) (reg : (localDigit I o a).det ≠ 0) :
    Function.Bijective ((leading I a).submatrix e e).mulVecLin := by
  rw [twoState_local_det_minor I o e hclass] at reg
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr reg)
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit, Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.twoState_local_det_minor
#print axioms LogicUnity.Lanes.AstraC4.twoState_local_rank_le_minor_add_two
#print axioms LogicUnity.Lanes.AstraC4.twoState_strict_minor_rank_ge_one
#print axioms LogicUnity.Lanes.AstraC4.twoState_strict_singular_minor_rank_one
#print axioms LogicUnity.Lanes.AstraC4.twoState_minor_bijective_of_regular
