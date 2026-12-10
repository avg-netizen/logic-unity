import LogicUnity.TrackC.ProofsReal
import Mathlib.LinearAlgebra.Matrix.Trace

namespace LogicUnity.Lanes.AstraC2

open LogicUnity.TrackC Matrix

noncomputable section

variable {d : ℕ} (I : MatrixInterp d)

def binarySum := I.mat .f + I.mat .t
def ternarySum := I.mat .d0 + I.mat .d1 + I.mat .d2
def digitSum := binarySum I + ternarySum I

def ruleGap (r : Rule) := I.eval r.lhs - I.eval r.rhs

def DigitRule : Rule → Prop
  | .f0 | .f1 | .f2 | .t0 | .t1 | .t2 => True
  | _ => False

private def totalGap := ruleGap I .f0 + ruleGap I .f1 + ruleGap I .f2 +
  ruleGap I .t0 + ruleGap I .t1 + ruleGap I .t2

theorem digit_balance :
    totalGap I = binarySum I * digitSum I - digitSum I * binarySum I := by
  simp only [totalGap, ruleGap, Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one,
    binarySum, digitSum, ternarySum, Matrix.mul_add, Matrix.add_mul]
  abel

private theorem gap_le_total (hw : I.WeaklyOrients) {r : Rule} (hr : DigitRule r)
    (i j : Fin (d+1)) :
    0 ≤ ruleGap I r i j ∧ ruleGap I r i j ≤ totalGap I i j := by
  have h (q : Rule) : 0 ≤ ruleGap I q i j := sub_nonneg.mpr (hw q i j)
  refine ⟨h _, ?_⟩
  simp only [totalGap, Matrix.add_apply]
  have := h .f0
  have := h .f1
  have := h .f2
  have := h .t0
  have := h .t1
  have := h .t2
  cases r <;> first | exact False.elim hr | linarith

theorem digit_trace_balance (k : ℕ) : ((totalGap I) * digitSum I ^ k).trace = 0 := by
  rw [digit_balance, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.trace_mul_cycle (digitSum I) (binarySum I) (digitSum I ^ k),
    Matrix.mul_assoc, ← pow_succ', ← pow_succ, Matrix.trace_mul_comm]
  exact sub_self _

private theorem power_nonnegative (k : ℕ) (i j : Fin (d+1)) : 0 ≤ (digitSum I ^ k) i j := by
  induction k generalizing i j with
  | zero => simpa using (one_entry_nonneg i j)
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l)
      (add_nonneg (add_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _))
        (add_nonneg (add_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _)) (I.nonneg _ _ _)))

/-- A positive return walk in the union of the digit supports forces equality of
each of the six digit rules at the forward entry. This includes the empty walk. -/
theorem digit_eq_of_return (hw : I.WeaklyOrients) {r : Rule} (hr : DigitRule r)
    {i j : Fin (d+1)} {k : ℕ} (hret : 0 < (digitSum I ^ k) j i) :
    I.eval r.lhs i j = I.eval r.rhs i j := by
  have hn (a b : Fin (d+1)) : 0 ≤ totalGap I a b :=
    le_trans (gap_le_total I hw (r := .f0) trivial a b).1
      (gap_le_total I hw (r := .f0) trivial a b).2
  have hterm (a b : Fin (d+1)) : 0 ≤ totalGap I a b * (digitSum I ^ k) b a :=
    mul_nonneg (hn a b) (power_nonnegative I k b a)
  have hrow (a : Fin (d+1)) : 0 ≤ ∑ b, totalGap I a b * (digitSum I ^ k) b a :=
    Finset.sum_nonneg fun b _ => hterm a b
  have hbound := calc
    totalGap I i j * (digitSum I ^ k) j i ≤ ∑ b, totalGap I i b * (digitSum I ^ k) b i :=
      Finset.single_le_sum (fun b _ => hterm i b) (Finset.mem_univ j)
    _ ≤ ∑ a, ∑ b, totalGap I a b * (digitSum I ^ k) b a :=
      Finset.single_le_sum (fun a _ => hrow a) (Finset.mem_univ i)
    _ = 0 := by simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply] using digit_trace_balance I k
  have ht : totalGap I i j ≤ 0 := nonpos_of_mul_nonpos_left hbound hret
  exact sub_eq_zero.mp (le_antisymm ((gap_le_total I hw hr i j).2.trans ht)
    (gap_le_total I hw hr i j).1)

theorem digit_eq_diagonal (hw : I.WeaklyOrients) {r : Rule} (hr : DigitRule r)
    (i : Fin (d+1)) : I.eval r.lhs i i = I.eval r.rhs i i :=
  digit_eq_of_return I hw hr (k := 0) (by simp)

end
end LogicUnity.Lanes.AstraC2

#print axioms LogicUnity.Lanes.AstraC2.digit_balance
#print axioms LogicUnity.Lanes.AstraC2.digit_trace_balance
#print axioms LogicUnity.Lanes.AstraC2.digit_eq_of_return
#print axioms LogicUnity.Lanes.AstraC2.digit_eq_diagonal
