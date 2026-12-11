import LogicUnity.Lanes.AstraC3.SquareSpectrum
import LogicUnity.Lanes.AstraC3.NoRegularMiddle
import LogicUnity.Lanes.AstraC4.SourceSingleton

/-! Rank constraints on the three-state component complementary to a source singleton. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix
noncomputable section

/-- A matrix with a zero row and column factors through the complementary principal minor. -/
private theorem rank_le_minor (M : Block) (s : Fin 4)
    (row : ∀ j, M s j = 0) (col : ∀ i, M i s = 0) :
    M.rank ≤ (M.submatrix s.succAbove s.succAbove).rank := by
  let E : Matrix (Fin 4) (Fin 3) ℝ := fun i j => if s.succAbove j = i then 1 else 0
  let N := M.submatrix s.succAbove s.succAbove
  have left (i : Fin 4) (k : Fin 3) : (E * N) i k = M i (s.succAbove k) := by
    by_cases hi : i = s
    · subst i
      simp [E, Matrix.mul_apply, Fin.succAbove_ne, row]
    · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hi
      simp [E, N, Matrix.mul_apply, ite_mul]
  have fact : E * N * Eᵀ = M := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [left, Matrix.transpose_apply]
    by_cases hj : j = s
    · subst j
      simp [E, Fin.succAbove_ne, col]
    · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hj
      simp [E, mul_ite]
  exact (congrArg Matrix.rank fact).symm.le.trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

/-- Laplace expansion at a column supported on its diagonal. -/
private theorem det_pivot (M : Block) (s : Fin 4) (col : ∀ i, i ≠ s → M i s = 0) :
    M.det = M s s * (M.submatrix s.succAbove s.succAbove).det := by
  rw [Matrix.det_succ_column M s, Finset.sum_eq_single s]
  · simp [pow_add, ← mul_pow]
  · intro i _ hi
    simp [col i hi]
  · simp

variable (I : MatrixInterp 4) (s o : Fin 4) (hsrc : SourceSingleton I s)
    (hcomp : ∀ i, InClass I o i ↔ i ≠ s)

include hcomp in
/-- Identity padding leaves the complementary principal determinant unchanged. -/
theorem local_det_minor (a : Sym) :
    (localDigit I o a).det = ((leading I a).submatrix s.succAbove s.succAbove).det := by
  classical
  have out : ¬ InClass I o s := by simp [hcomp]
  have col (i : Fin 4) (hi : i ≠ s) : localDigit I o a i s = 0 := by
    simp [localDigit, localBlock, out, Matrix.one_apply_ne hi]
  have same : (localDigit I o a).submatrix s.succAbove s.succAbove =
      (leading I a).submatrix s.succAbove s.succAbove := by
    ext i j
    simp [localDigit, localBlock, hcomp, Fin.succAbove_ne]
  rw [det_pivot _ s col, same]
  simp [localDigit, localBlock, out]

include hcomp in
/-- Identity padding adds at most one to the rank of the three-state minor. -/
theorem local_rank_le_minor_add_one (a : Sym) :
    (localDigit I o a).rank ≤ ((leading I a).submatrix s.succAbove s.succAbove).rank + 1 := by
  classical
  let e : Fin 4 → ℝ := Pi.single s 1
  let P := Matrix.vecMulVec e e
  let M := localDigit I o a - P
  have row (j : Fin 4) : M s j = 0 := by
    by_cases hj : j = s <;>
      simp [M, P, e, localDigit, localBlock, hcomp, Matrix.vecMulVec,
        Pi.single_apply, hj, Ne.symm]
  have col (i : Fin 4) : M i s = 0 := by
    by_cases hi : i = s <;>
      simp [M, P, e, localDigit, localBlock, hcomp, Matrix.vecMulVec,
        Pi.single_apply, hi]
  have same : M.submatrix s.succAbove s.succAbove = (leading I a).submatrix s.succAbove s.succAbove := by
    ext i j
    simp [M, P, e, localDigit, localBlock, hcomp, Matrix.vecMulVec, Pi.single_apply,
      Fin.succAbove_ne]
  have bound := rank_le_minor M s row col
  rw [same] at bound
  have add : localDigit I o a = M + P := (sub_add_cancel _ _).symm
  rw [add, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add bound (Matrix.rank_vecMulVec_le e e)))

include hsrc hcomp

/-- If the source binary-zero scalar vanishes, the complementary binary-zero block is regular. -/
theorem source_local_f_det_ne_zero_of_zero
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) (hw : I.WeaklyOrients) {r : Rule} (hs : I.StrictlyOrients r)
    (hf : leading I .f s s = 0) : (localDigit I o .f).det ≠ 0 := by
  classical
  let M := componentDigit I .f
  let N := (leading I .f).submatrix s.succAbove s.succAbove
  have row (j : Fin 4) : M s j = 0 := by
    by_cases hj : j = s
    · subst j
      simp [M, componentDigit, componentPart, hf]
    · have cj := (hcomp j).mpr hj
      by_cases z : leading I .f s j = 0
      · simp [M, componentDigit, componentPart, z]
      · have sj := leading_supported I (a := .f) trivial s j z
        have back : ¬ returnsTo I j s := fun js =>
          ((hcomp s).mp ⟨returns_trans I sj cj.1, returns_trans I cj.2 js⟩) rfl
        simp [M, componentDigit, componentPart, back]
  have col (i : Fin 4) : M i s = 0 := by
    by_cases hi : i = s
    · subst i; exact row s
    · simp [M, componentDigit, componentPart, hsrc .f trivial i hi]
  have same : M.submatrix s.succAbove s.succAbove = N := by
    ext i j
    have cj := (hcomp _).mpr (s.succAbove_ne j)
    have ci := (hcomp _).mpr (s.succAbove_ne i)
    simp [M, N, componentDigit, componentPart, returns_trans I cj.1 ci.2]
  have hN := (strict_compressed_f_rank I h00 hw hs).trans (rank_le_minor M s row col)
  rw [same] at hN
  have full : N.mulVecLin.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change N.rank = _
    rw [Module.finrank_fin_fun]
    exact (Matrix.rank_le_width N).antisymm hN
  rw [local_det_minor I s o hcomp]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det N).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp full)))

/-- A positive source binary scalar forces the complementary middle ternary block singular. -/
theorem source_local_middle_det_zero_of_pos
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) (hw : I.WeaklyOrients) {r : Rule} (hs : I.StrictlyOrients r)
    (hf : 0 < leading I .f s s) : (localDigit I o .d1).det = 0 := by
  have hb := (sourceSingleton_ternary_of_pos I s hsrc h00 hw hs hf).2.2
  have sing : (leading I .d1).det = 0 := by
    by_contra h
    exact no_strict_of_regular_middle I h00 hw h r hs
  rw [det_pivot _ s (hsrc .d1 trivial)] at sing
  rw [local_det_minor I s o hcomp]
  exact (mul_eq_zero.mp sing).resolve_left hb.ne'

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.local_det_minor
#print axioms LogicUnity.Lanes.AstraC4.local_rank_le_minor_add_one
#print axioms LogicUnity.Lanes.AstraC4.source_local_f_det_ne_zero_of_zero
#print axioms LogicUnity.Lanes.AstraC4.source_local_middle_det_zero_of_pos
