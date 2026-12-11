import LogicUnity.Lanes.AstraC2.Components
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix

noncomputable section

/-- The first row of the leading block of the left marker, as a functional. -/
def leftMarkerRow {d : ℕ} (I : MatrixInterp (d + 1)) : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun v := leading I .lmark 0 ⬝ᵥ v
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

/-- The affine column of a word with its homogeneous coordinate removed. -/
def suffixColumn {d : ℕ} (I : MatrixInterp (d + 1)) (w : List Sym) : Fin (d + 1) → ℝ :=
  fun i => I.eval w i.castSucc (Fin.last (d + 1))

/-- The leading block of a word is the product of its symbols' leading blocks. -/
theorem leading_eval {d : ℕ} (I : MatrixInterp (d + 1)) (w : List Sym) :
    (I.eval w).submatrix Fin.castSucc Fin.castSucc = (w.map (leading I)).prod := by
  induction w with
  | nil =>
    ext i j
    simp [MatrixInterp.eval, Matrix.one_apply]
  | cons s w ih =>
    ext i j
    change (I.mat s * I.eval w) i.castSucc j.castSucc =
      (leading I s * (w.map (leading I)).prod) i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, I.eval_bottom,
      if_neg (Fin.castSucc_ne_last _), mul_zero, add_zero, ← ih, Matrix.mul_apply]
    rfl

/-- A common marked prefix carries an affine gap by its leading linear action. -/
theorem marked_gap_eq {d : ℕ} (I : MatrixInterp (d + 1)) (p u v : List Sym) :
    I.eval (([.lmark] ++ p) ++ u) 0 (Fin.last (d + 1)) -
      I.eval (([.lmark] ++ p) ++ v) 0 (Fin.last (d + 1)) =
    leftMarkerRow I ((p.map (leading I)).prod *ᵥ (suffixColumn I u - suffixColumn I v)) := by
  let q : List Sym := [.lmark] ++ p
  change I.eval (q ++ u) 0 _ - I.eval (q ++ v) 0 _ = _
  have endval (w : List Sym) : I.eval (q ++ w) 0 (Fin.last (d + 1)) =
      (∑ j : Fin (d + 1), I.eval q 0 j.castSucc * suffixColumn I w j) +
        I.eval q 0 (Fin.last (d + 1)) := by
    rw [I.eval_append, Matrix.mul_apply, Fin.sum_univ_castSucc, I.eval_bottom]
    simp [suffixColumn]
  have row (j : Fin (d + 1)) : I.eval q 0 j.castSucc =
      (leading I .lmark * (p.map (leading I)).prod) 0 j :=
    congrFun (congrFun (leading_eval I q) 0) j
  rw [endval, endval, add_sub_add_right_eq_sub]
  change _ = (leading I .lmark *ᵥ ((p.map (leading I)).prod *ᵥ _)) 0
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, row]

/-- Three separating cuts and one point where all rows are positive force independence. -/
theorem independent_from_three_cuts {H : Type*} [AddCommGroup H] [Module ℝ H]
    (α : Fin 3 → H →ₗ[ℝ] ℝ) (e : H) (z : Fin 3 → H)
    (hpos : ∀ i, 0 < α i e)
    (hsep : ∀ i j, if i = j then 0 < α i (z j) else α i (z j) ≤ 0) :
    LinearIndependent ℝ α := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  by_contra! nonzero
  have eval (x : H) : ∑ i, c i * α i x = 0 := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      using LinearMap.congr_fun hc x
  have pos : ∃ i, 0 < c i := by
    by_contra! nonpos
    obtain ⟨i, hi⟩ := nonzero
    have hall := (Finset.sum_eq_zero_iff_of_nonpos
      (fun j _ => mul_nonpos_of_nonpos_of_nonneg (nonpos j) (hpos j).le)).1 (eval e)
    exact hi ((mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_right (hpos i).ne')
  have neg : ∃ i, c i < 0 := by
    by_contra! nonneg
    obtain ⟨i, hi⟩ := pos
    have hle := Finset.single_le_sum (fun j _ => mul_nonneg (nonneg j) (hpos j).le)
      (Finset.mem_univ i)
    exact (mul_pos hi (hpos i)).not_ge (hle.trans (eval e).le)
  have single (b : Fin 3 → ℝ) (hb : ∀ x, ∑ i, b i * α i x = 0)
      (i : Fin 3) (hi : 0 < b i) (ho : ∀ j, j ≠ i → b j ≤ 0) : False := by
    have diag : 0 < α i (z i) := by simpa using hsep i i
    have nonneg (j : Fin 3) : 0 ≤ b j * α j (z i) := by
      by_cases hj : j = i
      · subst j
        exact mul_nonneg hi.le diag.le
      · exact mul_nonneg_of_nonpos_of_nonpos (ho j hj) (by simpa [hj] using hsep j i)
    have hle := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)
    exact (mul_pos hi diag).not_ge (hle.trans (hb (z i)).le)
  obtain ⟨i, hi⟩ := pos
  obtain ⟨j, hj⟩ := neg
  by_cases onlyPos : ∀ k, k ≠ i → c k ≤ 0
  · exact single c eval i hi onlyPos
  · push Not at onlyPos
    obtain ⟨k, hki, hk⟩ := onlyPos
    have hji : j ≠ i := fun h => (h ▸ hj).not_gt hi
    have hjk : j ≠ k := fun h => (h ▸ hj).not_gt hk
    refine single (fun l => -c l) ?_ j (neg_pos.mpr hj) ?_
    · intro x
      simp only [neg_mul, Finset.sum_neg_distrib, eval, neg_zero]
    · intro l hlj
      have hl : l = i ∨ l = k := by omega
      rcases hl with rfl | rfl
      · exact neg_nonpos.mpr hi.le
      · exact neg_nonpos.mpr hk.le

/-- The three cut functionals restricted to the range force the factoring map to have rank at least
three. The scalar signs suffice in any finite-dimensional real space. -/
theorem rank_from_factored_three_cuts {H : Type*} [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ H] (M : Module.End ℝ H) (α : Fin 3 → H →ₗ[ℝ] ℝ) (e : H)
    (z : Fin 3 → H) (hpos : ∀ i, 0 < α i (M e))
    (hsep : ∀ i j, if i = j then 0 < α i (M (z j)) else α i (M (z j)) ≤ 0) :
    3 ≤ Module.finrank ℝ (LinearMap.range M) := by
  let β (i : Fin 3) : Module.Dual ℝ (LinearMap.range M) :=
    (α i).comp (LinearMap.range M).subtype
  have ind := independent_from_three_cuts β (M.rangeRestrict e)
    (fun j => M.rangeRestrict (z j)) hpos hsep
  simpa using ind.fintype_card_le_finrank

/-- Matrix form of the factored three-cut bound. -/
theorem matrix_rank_from_factored_three_cuts {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (A : Matrix (Fin 3) n ℝ) (e : n → ℝ) (z : Fin 3 → n → ℝ)
    (hpos : ∀ i, 0 < (A *ᵥ (M *ᵥ e)) i)
    (hsep : ∀ i j, if i = j then 0 < (A *ᵥ (M *ᵥ z j)) i else (A *ᵥ (M *ᵥ z j)) i ≤ 0) :
    3 ≤ M.rank := by
  let α (i : Fin 3) : (n → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i).comp A.mulVecLin
  exact rank_from_factored_three_cuts M.mulVecLin α e z hpos hsep

end

end LogicUnity.Lanes.AstraC4
