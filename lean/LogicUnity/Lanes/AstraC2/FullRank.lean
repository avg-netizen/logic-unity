import LogicUnity.Lanes.AstraC2.RankPaths
import LogicUnity.Lanes.AstraC2.Residual
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace LogicUnity.Lanes.AstraC2

open LogicUnity.TrackC Matrix
noncomputable section

private theorem det_of_separators (A : Mat3) (hp : ∀ i, 0 < A i 0)
    (sep : ∀ i : Fin 3, ∃ v, ∀ j, if j = i then 0 < (A *ᵥ v) j else (A *ᵥ v) j < 0) :
    A.det ≠ 0 := by
  intro hd
  obtain ⟨u, hu, hk⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have ev (v : Fin 3 → ℝ) : u ⬝ᵥ (A *ᵥ v) = 0 := by rw [dotProduct_mulVec, hk, zero_dotProduct]
  have pos : ∃ i, 0 < u i := by
    by_contra! no
    have h0 := congrFun hk 0
    change (∑ i, u i * A i 0) = 0 at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg (no i) (hp i).le)).1 h0
    apply hu
    funext i
    exact (mul_eq_zero.mp (hall i (Finset.mem_univ _))).resolve_right (hp i).ne'
  have neg : ∃ i, u i < 0 := by
    by_contra! no
    obtain ⟨i,hi⟩ := pos
    have h0 := congrFun hk 0
    change (∑ i, u i * A i 0) = 0 at h0
    have hle := Finset.single_le_sum (fun j _ => mul_nonneg (no j) (hp j).le) (Finset.mem_univ i)
    exact (mul_pos hi (hp i)).not_ge (hle.trans h0.le)
  have single (z : Fin 3 → ℝ) (zeroes : ∀ v, z ⬝ᵥ (A *ᵥ v) = 0)
      (i : Fin 3) (hi : 0 < z i) (hs : ∀ j, j ≠ i → z j ≤ 0) : False := by
    obtain ⟨v,hv⟩ := sep i
    have e := zeroes v
    have hn (j : Fin 3) : 0 ≤ z j * (A *ᵥ v) j := by
      by_cases h : j = i
      · subst j; exact mul_nonneg hi.le (le_of_lt (by simpa using hv i))
      · exact mul_nonneg_of_nonpos_of_nonpos (hs j h) (le_of_lt (by simpa [h] using hv j))
    have hle := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    exact (mul_pos hi (by simpa using hv i)).not_ge (hle.trans e.le)
  obtain ⟨i,hi⟩ := pos
  obtain ⟨j,hj⟩ := neg
  by_cases h : ∀ k, k ≠ i → u k ≤ 0
  · exact single u ev i hi h
  · push Not at h
    obtain ⟨k,hki,hk'⟩ := h
    have hji : j ≠ i := fun e => (e ▸ hj).not_gt hi
    have hjk : j ≠ k := fun e => (e ▸ hj).not_gt hk'
    apply single (-u) (by intro v; rw [neg_dotProduct, ev, neg_zero]) j (neg_pos.mpr hj)
    intro l hlj
    have alt : l = i ∨ l = k := by omega
    rcases alt with rfl | rfl <;> simp [hi.le,hk'.le]

theorem strict_two_nonsingular (I : MatrixInterp 3) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r} (hs : I.StrictlyOrients r) :
    (leading I .d2).det ≠ 0 := by
  let U : Mat3 := fun i j => linearWord I (rankPrefix i) 0 j
  let A := U * leading I .d2
  have row (i j : Fin 3) : A i j = linearWord I (rankPrefix i ++ [.d2]) 0 j := by
    rw [linear_append]
    simp [A, U, linearWord, leading, Matrix.mul_apply, MatrixInterp.eval]
  have pos (i : Fin 3) : 0 < A i 0 := by
    rw [row]; exact zero_lt_one.trans_le (I.eval_first h00 _)
  have gap (i : Fin 3) (x y : List Sym) :
      (A *ᵥ (fun j => I.eval x j.castSucc 3 - I.eval y j.castSucc 3)) i =
        I.eval (rankWord i x) 0 3 - I.eval (rankWord i y) 0 3 := by
    let p := rankPrefix i ++ [.d2]
    have endval (w : List Sym) : I.eval (p ++ w) 0 3 =
        (∑ j : Fin 3, I.eval p 0 j.castSucc * I.eval w j.castSucc 3) + I.eval p 0 3 := by
      rw [I.eval_append, Matrix.mul_apply, Fin.sum_univ_castSucc, I.eval_bottom]
      simp
    change _ = I.eval (p ++ x) 0 3 - I.eval (p ++ y) 0 3
    rw [endval, endval, add_sub_add_right_eq_sub]
    simp only [Matrix.mulVec, dotProduct, row, linearWord, Matrix.submatrix_apply, mul_sub,
      Finset.sum_sub_distrib]
    rfl
  have hn := det_of_separators A pos (by
    intro j
    use (fun m => I.eval (rankX j) m.castSucc 3 - I.eval (rankY j) m.castSucc 3)
    intro i
    rw [gap]
    exact rank_path_signs I hw h00 hs i j)
  exact fun hz => hn (by simp [A,Matrix.det_mul,hz])

theorem strict_all_nonsingular (I : MatrixInterp 3) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r} (hs : I.StrictlyOrients r) :
    ∀ a, IsDigit a → (leading I a).det ≠ 0 := by
  obtain ⟨_,hc,reg,_,_⟩ := strict_digit_spectra I hw h00 hs
  have h2 := strict_two_nonsingular I hw h00 hs
  have h1 := hc ▸ h2
  obtain ⟨ht,ha⟩ := reg h1
  have hf : (leading I .f).det ≠ 0 := by
    rw [leading_det_three]; exact (LogicUnity.Lanes.AstraC.dim3_strict_residual I h00 hw hs).2.ne
  intro a h
  cases a <;> first | exact False.elim h | assumption | exact ht.trans_ne hf | exact ha.trans_ne h1

end
end LogicUnity.Lanes.AstraC2

#print axioms LogicUnity.Lanes.AstraC2.strict_two_nonsingular
#print axioms LogicUnity.Lanes.AstraC2.strict_all_nonsingular
