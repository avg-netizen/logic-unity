import LogicUnity.Lanes.AstraC2.Radix
import Mathlib.Algebra.Polynomial.Roots

namespace LogicUnity.Lanes.AstraC3
open Matrix LogicUnity.TrackC LogicUnity.Lanes.AstraC2
noncomputable section

abbrev Block := Matrix (Fin 4) (Fin 4) ℝ

section
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {X F : Matrix n n ℝ}

/-- Intertwining with the square makes the F-weighted power traces constant. -/
theorem weighted_power_trace (hx : X.det ≠ 0) (h : X * F = F * X^2) (k : ℕ) :
    (F * X^k).trace = F.trace := by
  have hu := isUnit_iff_ne_zero.mpr hx
  have e : X * F * X⁻¹ = F * X := by
    rw [h, pow_two, ← Matrix.mul_assoc, Matrix.mul_assoc _ X X⁻¹,
      Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  induction k with
  | zero => simp
  | succ k ih =>
    have sim : F * X^(k+1) = X * (F * X^k) * X⁻¹ := by
      calc F * X^(k+1) = (F * X) * X^k := by rw [pow_succ', Matrix.mul_assoc]
           _ = (X * F * X⁻¹) * X^k := by rw [e]
           _ = X * (F * X^k) * X⁻¹ := by
             have invco : Commute X⁻¹ X := by
               change X⁻¹ * X = X * X⁻¹
               rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu]
             have co := invco.pow_right k
             simp only [Matrix.mul_assoc, co.eq]
    rw [sim, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, ih]

private theorem power_trace_transfer {P : Matrix n n ℝ} {k : ℕ} (hp : P.det ≠ 0)
    (h : X * P = P * X^k) : (X^k).trace = X.trace := by
  have he : X = P * (X^k * P⁻¹) := by
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hp)]
  conv_rhs => rw [he, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp), Matrix.mul_one]

end

private def second (M : Block) : ℝ :=
  M 0 0 * M 1 1
    - M 0 1 * M 1 0
    + M 0 0 * M 2 2
    - M 0 2 * M 2 0
    + M 0 0 * M 3 3
    - M 0 3 * M 3 0
    + M 1 1 * M 2 2
    - M 1 2 * M 2 1
    + M 1 1 * M 3 3
    - M 1 3 * M 3 1
    + M 2 2 * M 3 3
    - M 2 3 * M 3 2

private def third (M : Block) : ℝ :=
  M 0 0 * M 1 1 * M 2 2
    - M 0 0 * M 1 2 * M 2 1
    - M 0 1 * M 1 0 * M 2 2
    + M 0 1 * M 1 2 * M 2 0
    + M 0 2 * M 1 0 * M 2 1
    - M 0 2 * M 1 1 * M 2 0
    + M 0 0 * M 1 1 * M 3 3
    - M 0 0 * M 1 3 * M 3 1
    - M 0 1 * M 1 0 * M 3 3
    + M 0 1 * M 1 3 * M 3 0
    + M 0 3 * M 1 0 * M 3 1
    - M 0 3 * M 1 1 * M 3 0
    + M 0 0 * M 2 2 * M 3 3
    - M 0 0 * M 2 3 * M 3 2
    - M 0 2 * M 2 0 * M 3 3
    + M 0 2 * M 2 3 * M 3 0
    + M 0 3 * M 2 0 * M 3 2
    - M 0 3 * M 2 2 * M 3 0
    + M 1 1 * M 2 2 * M 3 3
    - M 1 1 * M 2 3 * M 3 2
    - M 1 2 * M 2 1 * M 3 3
    + M 1 2 * M 2 3 * M 3 1
    + M 1 3 * M 2 1 * M 3 2
    - M 1 3 * M 2 2 * M 3 1

private theorem det4 (M : Block) : M.det =
    (-1)^0 * M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) +
    (-1)^1 * M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
    (-1)^2 * M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) +
    (-1)^3 * M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  rfl

private theorem quartic (M : Block) :
    M.charpoly = Polynomial.X^4 - Polynomial.C M.trace * Polynomial.X^3 +
      Polynomial.C (second M) * Polynomial.X^2 - Polynomial.C (third M) * Polynomial.X +
      Polynomial.C M.det := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, det4, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_four, second, third]
  norm_num [Fin.ext_iff]
  ring

private theorem trace_two (M : Block) :
    (M^2).trace = M.trace^2 - 2 * second M := by
  simp [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply, Fin.sum_univ_four, second]
  ring

private theorem trace_three (M : Block) :
    (M^3).trace = M.trace^3 - 3 * M.trace * second M + 3 * third M := by
  simp [Matrix.trace, Matrix.diag, pow_succ, Matrix.mul_apply, Fin.sum_univ_four, second, third]
  ring

private theorem quartic_ch (M : Block) :
    M^4 - M.trace • M^3 + second M • M^2 - third M • M + M.det • (1 : Block) = 0 := by
  have h := M.aeval_self_charpoly
  rw [quartic] at h
  simpa [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc] using h

/-- A real four-dimensional translation normalized by nonsingular binary and ternary
dilations is unipotent whenever the binary dilation has nonzero trace. -/
theorem translation_unipotent {X F A : Block} (hx : X.det ≠ 0) (hf : F.det ≠ 0)
    (ha : A.det ≠ 0) (htrace : F.trace ≠ 0) (h2 : X * F = F * X^2)
    (h3 : X * A = A * X^3) : (X-1)^4 = 0 := by
  have deteq := congrArg Matrix.det h2
  simp only [Matrix.det_mul, Matrix.det_pow] at deteq
  have hxx : X.det = X.det^2 := mul_right_cancel₀ hf (deteq.trans (mul_comm _ _))
  have hd : X.det = 1 := mul_left_cancel₀ hx (by rw [mul_one, ← pow_two, ← hxx])
  have p2 := power_trace_transfer hf h2
  have p3 := power_trace_transfer ha h3
  have h22 : X^2 * F = F * (X^2)^2 := by
    calc X^2 * F = X * (X * F) := by rw [pow_two, Matrix.mul_assoc]
         _ = F * X^2 * X^2 := by rw [h2, ← Matrix.mul_assoc, h2]
         _ = _ := by rw [pow_two (X^2), Matrix.mul_assoc]
  have p4 : (X^4).trace = X.trace := by
    rw [show X^4 = (X^2)^2 by rw [← pow_mul]]
    exact (power_trace_transfer hf h22).trans p2
  have ch := quartic_ch X
  rw [hd, one_smul] at ch
  have w1 := weighted_power_trace hx h2
  have w := congrArg (fun Z : Block => (F * Z).trace) ch
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul,
    w1, show (F*X).trace = F.trace by simpa using w1 1] at w
  have p : 1 - X.trace + second X - third X + 1 = 0 := by
    apply (mul_eq_zero.mp (show (1-X.trace+second X-third X+1) * F.trace = 0 by
      linear_combination w)).resolve_right htrace
  have t := congrArg Matrix.trace ch
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_zero,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, p2, p3, p4] at t
  have tr : X.trace = 4 := by linear_combination X.trace * p - t
  have b := trace_two X
  have c := trace_three X
  rw [p2, tr] at b
  have e2 : second X = 6 := by linarith
  rw [p3, tr, e2] at c
  have e3 : third X = 4 := by linarith
  rw [tr,e2,e3] at ch
  rw [show (4:ℝ) • X^3 = (4:ℕ) • X^3 by norm_cast,
      show (6:ℝ) • X^2 = (6:ℕ) • X^2 by norm_cast,
      show (4:ℝ) • X = (4:ℕ) • X by norm_cast] at ch
  calc (X-1)^4 = X^4 - (4:ℕ) • X^3 + (6:ℕ) • X^2 - (4:ℕ) • X + 1 := by noncomm_ring
       _ = 0 := ch

theorem compressed_digit_trace_pos (I : MatrixInterp 4) (s : Sym) (h00 : ∀ s, 1 ≤ I.mat s 0 0) :
    0 < (componentDigit I s).trace := by
  have d (i : Fin 4) : componentDigit I s i i = I.mat s i.castSucc i.castSucc := by
    simp [componentDigit, componentPart, returns_refl, leading]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, d]
  have hfirst : 1 ≤ I.mat s (0 : Fin 4).castSucc (0 : Fin 4).castSucc := h00 s
  linarith [hfirst, I.nonneg s (1 : Fin 4).castSucc (1 : Fin 4).castSucc,
    I.nonneg s (2 : Fin 4).castSucc (2 : Fin 4).castSucc,
    I.nonneg s (3 : Fin 4).castSucc (3 : Fin 4).castSucc]

theorem compressed_f_trace_pos (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0) :
    0 < (componentDigit I .f).trace := compressed_digit_trace_pos I .f h00

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.weighted_power_trace
#print axioms LogicUnity.Lanes.AstraC3.compressed_f_trace_pos

#print axioms LogicUnity.Lanes.AstraC3.translation_unipotent
