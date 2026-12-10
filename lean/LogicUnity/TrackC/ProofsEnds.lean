import LogicUnity.TrackC.ProofsDim2Real

/-!
# LogicUnity.TrackC.ProofsEnds

Two sufficient conditions at the ends of a string, in every dimension over the reals
(notes C-R11).  Write `K` for the last column of `D_▷` and `L` for the first row of `D_◁`.

* `theorem_right_col` : if `D₂ K ≥ K` entrywise — appending the digit `2` before `▷` never
  lowers the last column — then no rule is strict.  (Then also `D_t K ≥ D₂ K ≥ K` by the
  rule `t▷ → 2▷`, and `D_f K ≥ K` always.)  Certificate `27 → 251`.
* `theorem_left_row` : if `L D_f ≥ L` and `L D_t ≥ L` entrywise — inserting `f` or `t`
  after `◁` never lowers the first row — then no rule is strict.  (Then the three rules at
  `◁` give the same for `0`, `1`, `2`.)  Certificate `47 → 425`.

These contain `theorem_marker_right`, `theorem_marker_left` and the last step of
`target_dim2General`.
-/

namespace LogicUnity.TrackC

open Matrix

variable {d : ℕ}

/-- If appending `2` before `▷` does not lower the last column, no rule is strict. -/
theorem theorem_right_col (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hK : ∀ j, I.mat .rmark j (Fin.last d) ≤ (I.mat .d2 * I.mat .rmark) j (Fin.last d)) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  apply no_strict_of_cert I hw h00 cert27 s27 e251 cert27_runs cert27Pos cert27_mem
  have hK2 : ∀ j, I.mat .rmark j (Fin.last d) ≤
      (I.mat .d2 * (I.mat .d2 * I.mat .rmark)) j (Fin.last d) := by
    intro j
    refine (hK j).trans ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hK k) (I.nonneg _ _ _)
  have hR' : I.eval [.rmark] = I.mat .rmark := by simp [MatrixInterp.eval]
  have es : I.eval s27 = I.eval [.lmark, .d0, .d0, .d0] * I.mat .rmark := by
    rw [← hR', ← I.eval_append]; rfl
  have ee : I.eval e251 =
      I.eval [.lmark, .d0, .d0, .d0] * (I.mat .d2 * (I.mat .d2 * I.mat .rmark)) := by
    have : I.eval [.d2, .d2, .rmark] = I.mat .d2 * (I.mat .d2 * I.mat .rmark) := by
      simp [MatrixInterp.eval]
    rw [← this, ← I.eval_append]; rfl
  rw [es, ee, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hK2 k) (I.eval_nonneg _ _ _)

/-- If inserting `f` or `t` after `◁` does not lower the first row, no rule is strict. -/
theorem theorem_left_row (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hf : ∀ j, I.mat .lmark 0 j ≤ (I.mat .lmark * I.mat .f) 0 j)
    (ht : ∀ j, I.mat .lmark 0 j ≤ (I.mat .lmark * I.mat .t) 0 j) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  apply no_strict_of_dominating I hw h00
  -- the rule ◁0 → ◁t: row of ◁0 dominates L
  have h0 : ∀ j, I.mat .lmark 0 j ≤ (I.mat .lmark * I.mat .d0) 0 j := by
    intro j
    have := hw .l0 0 j
    have e1 : I.eval Rule.l0.lhs = I.mat .lmark * I.mat .d0 := by simp [Rule.lhs, MatrixInterp.eval]
    have e2 : I.eval Rule.l0.rhs = I.mat .lmark * I.mat .t := by simp [Rule.rhs, MatrixInterp.eval]
    rw [e1, e2] at this
    exact (ht j).trans this
  -- the rule ◁2 → ◁ft: row of ◁2 dominates L
  have h2 : ∀ j, I.mat .lmark 0 j ≤ (I.mat .lmark * I.mat .d2) 0 j := by
    intro j
    have := hw .l2 0 j
    have e1 : I.eval Rule.l2.lhs = I.mat .lmark * I.mat .d2 := by simp [Rule.lhs, MatrixInterp.eval]
    have e2 : I.eval Rule.l2.rhs = I.mat .lmark * I.mat .f * I.mat .t := by
      simp [Rule.rhs, MatrixInterp.eval, Matrix.mul_assoc]
    rw [e1, e2] at this
    refine le_trans ((ht j).trans ?_) this
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hf k) (I.nonneg _ _ _)
  -- hence the row of ◁20 dominates L
  have h20 : ∀ j, I.mat .lmark 0 j ≤ (I.mat .lmark * I.mat .d2 * I.mat .d0) 0 j := by
    intro j
    refine (h0 j).trans ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h2 k) (I.nonneg _ _ _)
  have es : I.eval s47 = I.mat .lmark * I.eval [.d2, .d0, .d2, .rmark] := rfl
  have ee : I.eval e425 = I.mat .lmark * I.mat .d2 * I.mat .d0 * I.eval [.d2, .d0, .d2, .rmark] := by
    have e : I.eval [.lmark, .d2, .d0] = I.mat .lmark * I.mat .d2 * I.mat .d0 := by
      simp [MatrixInterp.eval, Matrix.mul_assoc]
    rw [← e, ← I.eval_append]; rfl
  rw [es, ee, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h20 k) (I.eval_nonneg _ _ _)

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.theorem_right_col
#print axioms LogicUnity.TrackC.theorem_left_row
