import LogicUnity.Lanes.AstraC2.Components
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

private theorem independent_from_three {d : ℕ} [NeZero d] (A : Matrix (Fin 3) (Fin d) ℝ)
    (hp : ∀ i, 0 < A i 0)
    (sep : ∀ i : Fin 3, ∃ v, ∀ j, if j = i then 0 < (A *ᵥ v) j else (A *ᵥ v) j ≤ 0) :
    LinearIndependent ℝ A.row := by
  apply Matrix.vecMul_injective_iff.mp
  intro x y he
  apply sub_eq_zero.mp
  let u := x-y
  have hk : u ᵥ* A = 0 := by simp [u, Matrix.sub_vecMul, he]
  change u = 0
  by_contra hu
  have ev (v : Fin d → ℝ) : u ⬝ᵥ (A *ᵥ v) = 0 := by rw [dotProduct_mulVec, hk, zero_dotProduct]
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
  have single (z : Fin 3 → ℝ) (zeroes : ∀ v : Fin d → ℝ, z ⬝ᵥ (A *ᵥ v) = 0)
      (i : Fin 3) (hi : 0 < z i) (hs : ∀ j, j ≠ i → z j ≤ 0) : False := by
    obtain ⟨v,hv⟩ := sep i
    have e := zeroes v
    have hn (j : Fin 3) : 0 ≤ z j * (A *ᵥ v) j := by
      by_cases h : j = i
      · subst j; exact mul_nonneg hi.le (le_of_lt (by simpa using hv i))
      · exact mul_nonneg_of_nonpos_of_nonpos (hs j h) (by simpa [h] using hv j)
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

private def headWord {d : ℕ} (I : MatrixInterp d) (w : List Sym) :=
  (I.eval w).submatrix Fin.castSucc Fin.castSucc

private theorem head_append {d : ℕ} (I : MatrixInterp d) (u v : List Sym) :
    headWord I (u ++ v) = headWord I u * headWord I v := by
  ext i j
  simp only [headWord, Matrix.submatrix_apply, I.eval_append, Matrix.mul_apply, Fin.sum_univ_castSucc,
    I.eval_bottom, Fin.castSucc_ne_last, if_false, mul_zero, add_zero]

/-- Three suffix comparisons give a rank bound in any positive dimension. Only the
isolated row in each comparison group needs a strict derivation. -/
theorem rank_from_three_cuts {d : ℕ} (I : MatrixInterp (d+1)) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (s : Sym) (p x y : Fin 3 → List Sym)
    (sep : ∀ i j : Fin 3,
      let gap := I.eval ((p i ++ [s]) ++ x j) 0 (Fin.last (d+1)) -
        I.eval ((p i ++ [s]) ++ y j) 0 (Fin.last (d+1))
      if i=j then 0 < gap else gap ≤ 0) : 3 ≤ (leading I s).rank := by
  let U : Matrix (Fin 3) (Fin (d+1)) ℝ := fun i j => headWord I (p i) 0 j
  let A := U * leading I s
  have row (i : Fin 3) (j : Fin (d+1)) : A i j = headWord I (p i ++ [s]) 0 j := by
    rw [head_append]
    simp [A,U,headWord,leading,Matrix.mul_apply,MatrixInterp.eval]
  have pos (i : Fin 3) : 0 < A i 0 := by
    rw [row]; exact zero_lt_one.trans_le (I.eval_first h00 _)
  have gap (i : Fin 3) (u v : List Sym) :
      (A *ᵥ (fun j => I.eval u j.castSucc (Fin.last _) - I.eval v j.castSucc (Fin.last _))) i =
        I.eval ((p i ++ [s]) ++ u) 0 (Fin.last _) - I.eval ((p i ++ [s]) ++ v) 0 (Fin.last _) := by
    let q := p i ++ [s]
    have endval (w : List Sym) : I.eval (q ++ w) 0 (Fin.last _) =
        (∑ j : Fin (d+1), I.eval q 0 j.castSucc * I.eval w j.castSucc (Fin.last _)) + I.eval q 0 (Fin.last _) := by
      rw [I.eval_append, Matrix.mul_apply, Fin.sum_univ_castSucc, I.eval_bottom]
      simp
    rw [show p i ++ [s] = q from rfl, endval, endval, add_sub_add_right_eq_sub]
    simp only [Matrix.mulVec, dotProduct, row, headWord, Matrix.submatrix_apply, mul_sub,
      Finset.sum_sub_distrib]
    rfl
  have ind := independent_from_three A pos (by
    intro j
    use (fun m => I.eval (x j) m.castSucc (Fin.last _) - I.eval (y j) m.castSucc (Fin.last _))
    intro i
    rw [gap]
    exact sep i j)
  exact (show 3 = A.rank from ind.rank_matrix.symm).le.trans (Matrix.rank_mul_le_right _ _)

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.rank_from_three_cuts
