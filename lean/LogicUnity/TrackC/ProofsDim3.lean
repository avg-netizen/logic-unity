import LogicUnity.TrackC.ProofsEnds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# LogicUnity.TrackC.ProofsDim3

Real dimension 3 against the two end conditions of `ProofsEnds` (notes C-R12).

* `escape_example` — an explicit real interpretation of dimension 3 that orients all eleven
  rules weakly, has first diagonal entries 1, and violates **both** end conditions: so the
  end conditions do not follow from weak orientation in dimension 3.
* `dim3_no_isolated_col`, `dim3_no_isolated_row` — but such an interpretation cannot have
  a strict rule: if an intermediate state `m` receives no entry from the other states (its
  column vanishes outside the diagonal), or sends none (its row does), the interpretation
  restricts to dimension 2, where `target_dim2General` applies.

So a real interpretation of dimension 3 with a strict rule has both intermediate states
connected in both directions, and it is only for such interpretations that the end
conditions remain to be derived.
-/

namespace LogicUnity.TrackC

open Matrix

/-! ### Restriction to the states other than `m` -/

/-- The interpretation of dimension 2 on the states other than `m`. -/
def restrict (I : MatrixInterp 3) (m : Fin 4) (hml : m ≠ Fin.last 3) : MatrixInterp 2 where
  mat σ := fun i j => I.mat σ (m.succAbove i) (m.succAbove j)
  nonneg σ i j := I.nonneg σ _ _
  bottom_row σ j := by
    show I.mat σ (m.succAbove (Fin.last 2)) (m.succAbove j) = _
    rw [Fin.succAbove_ne_last_last hml, I.bottom_row]
    by_cases hj : j = Fin.last 2
    · subst hj; rw [Fin.succAbove_ne_last_last hml]; simp
    · rw [if_neg hj, if_neg]
      intro h
      exact hj (Fin.succAbove_right_inj.1 (h.trans (Fin.succAbove_ne_last_last hml).symm))

/-- Row `m` stays zero outside the diagonal. -/
theorem eval_row_zero (I : MatrixInterp 3) (m : Fin 4)
    (hrow : ∀ σ j, j ≠ m → I.mat σ m j = 0) :
    ∀ (w : List Sym) (j : Fin 4), j ≠ m → I.eval w m j = 0
  | [], j, hj => Matrix.one_apply_ne (Ne.symm hj)
  | σ :: w, j, hj => by
    show (I.mat σ * I.eval w) m j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = m
    · rw [hk, eval_row_zero I m hrow w j hj, mul_zero]
    · rw [hrow σ k hk, zero_mul]

/-- If each product loses nothing at `m`, evaluation commutes with restriction. -/
theorem eval_restrict (I : MatrixInterp 3) (m : Fin 4) (hml : m ≠ Fin.last 3)
    (hskip : ∀ σ (w : List Sym) (i j : Fin 3),
      I.mat σ (m.succAbove i) m * I.eval w m (m.succAbove j) = 0) :
    ∀ (w : List Sym) (i j : Fin 3),
      (restrict I m hml).eval w i j = I.eval w (m.succAbove i) (m.succAbove j)
  | [], i, j => by
    show (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) _ _
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun h' => h (Fin.succAbove_right_inj.1 h'))]
  | σ :: w, i, j => by
    show ((restrict I m hml).mat σ * (restrict I m hml).eval w) i j =
      (I.mat σ * I.eval w) (m.succAbove i) (m.succAbove j)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succAbove _ m, hskip σ w i j, zero_add]
    exact Finset.sum_congr rfl fun k _ => by
      rw [eval_restrict I m hml hskip w k j]; rfl

/-- A strict rule of `I` is a strict rule of the restriction. -/
theorem no_strict_of_restrict (I : MatrixInterp 3) (m : Fin 4) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last 3) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hskip : ∀ σ (w : List Sym) (i j : Fin 3),
      I.mat σ (m.succAbove i) m * I.eval w m (m.succAbove j) = 0) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  intro r hs
  have hev := eval_restrict I m hml hskip
  have h0 : m.succAbove (0 : Fin 3) = 0 := Fin.succAbove_ne_zero_zero hm0
  have hl : m.succAbove (Fin.last 2) = Fin.last 3 := Fin.succAbove_ne_last_last hml
  refine target_dim2General (restrict I m hml) ?_ ?_ r ?_
  · intro σ
    show 1 ≤ I.mat σ (m.succAbove 0) (m.succAbove 0)
    rw [h0]; exact h00 σ
  · intro r' i j
    rw [hev, hev]
    exact hw r' _ _
  · show (restrict I m hml).eval r.rhs 0 (Fin.last 2) < (restrict I m hml).eval r.lhs 0 (Fin.last 2)
    rw [hev, hev, h0, hl]
    exact hs

/-- **No strict rule if an intermediate state receives nothing.** -/
theorem dim3_no_isolated_col (I : MatrixInterp 3) (m : Fin 4) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last 3) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hcol : ∀ σ i, i ≠ m → I.mat σ i m = 0) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  no_strict_of_restrict I m hm0 hml h00 hw fun σ _ i _ => by
    rw [hcol σ _ (Fin.succAbove_ne m i), zero_mul]

/-- **No strict rule if an intermediate state sends nothing.** -/
theorem dim3_no_isolated_row (I : MatrixInterp 3) (m : Fin 4) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last 3) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hrow : ∀ σ j, j ≠ m → I.mat σ m j = 0) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  no_strict_of_restrict I m hm0 hml h00 hw fun σ w _ j => by
    rw [eval_row_zero I m hrow w _ (Fin.succAbove_ne m j), mul_zero]



/-! ### An interpretation that escapes both end conditions -/

/-- Digits: state 1 is halved. -/
noncomputable def exDigit : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1/2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- `f` and `t`: state 2 is halved. -/
noncomputable def exFT : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1/2, 0; 0, 0, 0, 1]

/-- Right marker: last column `(0, 1, 0, 1)` — state 1 is seen from the right only. -/
noncomputable def exR : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 1]

/-- Left marker: first row `(1, 0, 1, 0)` — state 2 is seen from the left only. -/
noncomputable def exL : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

noncomputable def exMat : Sym → Matrix (Fin 4) (Fin 4) ℝ
  | .d0 | .d1 | .d2 => exDigit
  | .f | .t => exFT
  | .lmark => exL
  | .rmark => exR

noncomputable def escapeInterp : MatrixInterp 3 where
  mat := exMat
  nonneg σ i j := by
    cases σ <;> fin_cases i <;> fin_cases j <;>
      simp [exMat, exDigit, exFT, exL, exR]
  bottom_row σ j := by
    cases σ <;> fin_cases j <;>
      simp [exMat, exDigit, exFT, exL, exR, Fin.last, Fin.ext_iff]

theorem escape_weak : escapeInterp.WeaklyOrients := by
  intro r i j
  cases r <;> fin_cases i <;> fin_cases j <;>
    simp [MatrixInterp.eval, Rule.lhs, Rule.rhs, escapeInterp, exMat, exDigit, exFT, exL, exR,
      Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- **The end conditions do not follow from weak orientation in dimension 3.** -/
theorem escape_example : ∃ I : MatrixInterp 3,
    (∀ σ, 1 ≤ I.mat σ 0 0) ∧ I.WeaklyOrients ∧
    ¬ (∀ j, I.mat .rmark j (Fin.last 3) ≤ (I.mat .d2 * I.mat .rmark) j (Fin.last 3)) ∧
    ¬ ((∀ j, I.mat .lmark 0 j ≤ (I.mat .lmark * I.mat .f) 0 j) ∧
       (∀ j, I.mat .lmark 0 j ≤ (I.mat .lmark * I.mat .t) 0 j)) := by
  refine ⟨escapeInterp, ?_, escape_weak, ?_, ?_⟩
  · intro σ
    cases σ <;> simp [escapeInterp, exMat, exDigit, exFT, exL, exR]
  · intro h
    have h1 := h 1
    simp [escapeInterp, exMat, exDigit, exR, Matrix.mul_apply, Fin.sum_univ_four, Fin.last] at h1
    norm_num at h1
  · intro h
    have h2 := h.1 2
    simp [escapeInterp, exMat, exFT, exL, Matrix.mul_apply, Fin.sum_univ_four] at h2
    norm_num at h2

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.dim3_no_isolated_col
#print axioms LogicUnity.TrackC.dim3_no_isolated_row
#print axioms LogicUnity.TrackC.escape_example
