import LogicUnity.Lanes.OpusC6.TopIsolate

/-!
# LogicUnity.Lanes.OpusC6.FRRow

The row-0 through-`m` condition of `top_WS_iff` for rule `fR` (`f▷ → ▷`): whenever `fR` is
not strict, `f(0,m)·▷(m,last) = 0`, so the `fR` row-0 condition holds. Any dimension, any
intermediate state `m ≠ 0`, no triangularity, only `f(0,0) ≥ 1`.
-/

namespace LogicUnity.Lanes.OpusC6

open LogicUnity.TrackC LogicUnity.Lanes.OpusC4 Matrix

variable {d : ℕ}

theorem fR_through_rhs (I : MatrixInterp d) (m : Fin (d + 1)) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last d) : throughTop I m hml Rule.fR.rhs 0 = 0 := by
  simp only [throughTop, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, isolate_mat]
  rw [if_neg (by rintro (h | h); exacts [hm0 h.symm, hml h.symm])]
  ring

theorem fR_through_lhs (I : MatrixInterp d) (m : Fin (d + 1)) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last d) :
    throughTop I m hml Rule.fR.lhs 0 = I.mat .f 0 m * I.mat .rmark m (Fin.last d) := by
  unfold throughTop
  rw [show Rule.fR.lhs = [.f, .rmark] from rfl,
    eval_pair_through I m hml .f .rmark 0 (Fin.last d) (Ne.symm hm0) (Ne.symm hml)]
  ring

/-- **`fR`, row 0.** If `f(0,0) ≥ 1` and `fR` is not strict, the lhs of `fR` loses nothing
through `m` at `(0, last)`: `f(0,m)·▷(m,last) = 0`. -/
theorem fR_through_zero (I : MatrixInterp d) (m : Fin (d + 1)) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last d) (h00 : 1 ≤ I.mat .f 0 0) (hns : ¬ I.StrictlyOrients .fR) :
    I.mat .f 0 m * I.mat .rmark m (Fin.last d) = 0 ∧
      throughTop I m hml Rule.fR.lhs 0 ≤ throughTop I m hml Rule.fR.rhs 0 := by
  have hle : I.eval [.f, .rmark] 0 (Fin.last d) ≤ I.eval [.rmark] 0 (Fin.last d) :=
    not_lt.mp hns
  have hsum : I.eval [.f, .rmark] 0 (Fin.last d) =
      ∑ k, I.mat .f 0 k * I.mat .rmark k (Fin.last d) := by
    simp only [MatrixInterp.eval, Matrix.mul_one, Matrix.mul_apply]
  have hr : I.eval [.rmark] 0 (Fin.last d) = I.mat .rmark 0 (Fin.last d) := by
    simp only [MatrixInterp.eval, Matrix.mul_one]
  have hpair : I.mat .f 0 0 * I.mat .rmark 0 (Fin.last d) +
      I.mat .f 0 m * I.mat .rmark m (Fin.last d) ≤
      ∑ k, I.mat .f 0 k * I.mat .rmark k (Fin.last d) := by
    rw [← Finset.sum_pair (f := fun k => I.mat .f 0 k * I.mat .rmark k (Fin.last d))
      (Ne.symm hm0)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => mul_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _))
  have h1 : I.mat .rmark 0 (Fin.last d) ≤ I.mat .f 0 0 * I.mat .rmark 0 (Fin.last d) := by
    nlinarith [I.nonneg .rmark 0 (Fin.last d)]
  have hp : 0 ≤ I.mat .f 0 m * I.mat .rmark m (Fin.last d) :=
    mul_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _)
  have hz : I.mat .f 0 m * I.mat .rmark m (Fin.last d) = 0 := by linarith
  refine ⟨hz, ?_⟩
  rw [fR_through_lhs I m hm0 hml, fR_through_rhs I m hm0 hml, hz]

end LogicUnity.Lanes.OpusC6

#print axioms LogicUnity.Lanes.OpusC6.fR_through_rhs
#print axioms LogicUnity.Lanes.OpusC6.fR_through_lhs
#print axioms LogicUnity.Lanes.OpusC6.fR_through_zero
