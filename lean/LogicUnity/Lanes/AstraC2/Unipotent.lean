import LogicUnity.Lanes.AstraC2.Radix

namespace LogicUnity.Lanes.AstraC2

open Matrix
noncomputable section

private def minorSum (X : Mat3) :=
  X 0 0 * X 1 1 - X 0 1 * X 1 0 + (X 0 0 * X 2 2 - X 0 2 * X 2 0)
    + (X 1 1 * X 2 2 - X 1 2 * X 2 1)

private theorem trace_square (X : Mat3) :
    (X^2).trace = X.trace^2 - 2 * minorSum X := by
  simp [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply, Fin.sum_univ_three, minorSum]
  ring

private theorem trace_cube (X : Mat3) :
    (X^3).trace = X.trace^3 - 3 * X.trace * minorSum X + 3 * X.det := by
  simp [Matrix.trace, Matrix.diag, pow_succ, Matrix.mul_apply, Fin.sum_univ_three,
    minorSum, Matrix.det_fin_three]
  ring

private theorem cayley_three (X : Mat3) :
    X^3 - X.trace • X^2 + minorSum X • X - X.det • (1 : Mat3) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, pow_succ, Matrix.mul_apply, Fin.sum_univ_three,
      minorSum, Matrix.det_fin_three] <;> ring

private theorem trace_transfer {X P : Mat3} {n : ℕ} (hp : P.det ≠ 0)
    (h : X * P = P * X^n) : (X^n).trace = X.trace := by
  have he : X = P * (X^n * P⁻¹) := by
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hp)]
  conv_rhs => rw [he, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp), Matrix.mul_one]

/-- A nonsingular real 3 by 3 matrix conjugate to its square and cube is unipotent. -/
theorem translation_unipotent {X F A : Mat3} (hx : X.det ≠ 0) (hf : F.det ≠ 0)
    (ha : A.det ≠ 0) (h2 : X * F = F * X^2) (h3 : X * A = A * X^3) :
    (X - 1)^3 = 0 := by
  have e := congrArg Matrix.det h2
  simp only [Matrix.det_mul, Matrix.det_pow] at e
  have hxx : X.det = X.det^2 := mul_right_cancel₀ hf (e.trans (mul_comm _ _))
  have hd : X.det = 1 := by
    exact mul_left_cancel₀ hx (by rw [mul_one, ← pow_two, ← hxx])
  have es := trace_transfer hf h2
  have ec := trace_transfer ha h3
  rw [trace_square] at es
  rw [trace_cube, hd] at ec
  have eq : (X.trace - 3) * (X.trace^2 + 2) = 0 := by
    linear_combination 3 * X.trace * es - 2 * ec
  have ht : X.trace = 3 := by
    rcases mul_eq_zero.mp eq with h | h
    · linarith
    · nlinarith [sq_nonneg X.trace]
  have hm : minorSum X = 3 := by rw [ht] at es; linarith
  have ch := cayley_three X
  rw [ht, hm, hd, one_smul] at ch
  rw [show (3 : ℝ) • X^2 = (3 : ℕ) • X^2 by norm_cast,
      show (3 : ℝ) • X = (3 : ℕ) • X by norm_cast] at ch
  calc (X - 1)^3 = X^3 - (3 : ℕ) • X^2 + (3 : ℕ) • X - 1 := by noncomm_ring
       _ = 0 := ch

/-- Truncated binomial expansion, valid also when the nilpotent has smaller index. -/
theorem translation_power {X : Mat3} (hu : (X - 1)^3 = 0) (k : ℕ) :
    X^k = 1 + k • (X-1) + k.choose 2 • (X-1)^2 := by
  let W := X - 1
  change X^k = 1 + k • W + k.choose 2 • W^2
  have hw : W^2 * W = 0 := hu
  have hx : X = 1 + W := by dsimp [W]; abel
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs => rhs; rw [hx]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, ← sq, hw, smul_zero,
      add_zero, Nat.choose_succ_succ, Nat.choose_one_right, add_nsmul, succ_nsmul]
    abel

end
end LogicUnity.Lanes.AstraC2

#print axioms LogicUnity.Lanes.AstraC2.translation_unipotent
#print axioms LogicUnity.Lanes.AstraC2.translation_power
