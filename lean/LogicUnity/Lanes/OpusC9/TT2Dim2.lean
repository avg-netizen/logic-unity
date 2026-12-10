import LogicUnity.Lanes.OpusC8.Row0b
import LogicUnity.TrackC.ProofsDim2Real

/-!
# LogicUnity.Lanes.OpusC9.TT2Dim2

Lane `lanes/opus/C-row0b`, conjecture LU-C-row0-tt2 in dimension 2 (single intermediate
state `m = 1`).

* `mul_apply_three'` — `(A*B) i j` as a three-term sum on `Fin (2+1)`.
* `tt2_dim2` — dimension 2, kind (B) at state 1 (`t(1,1) = 2(1,1) = 0`), first entries ≥ 1:
  `t(0,1) ≤ 2(0,1)` unconditionally (rule `t2` at `(0,1)`, with
  `t(0,0) ≤ f(0,0)·t(0,0) ≤ 2(0,0)` from rule `l2` at `(0,0)`).
* `tR_t2_row0_dim2` — hence the `tR` and `t2` row-0 conditions of top-state isolation hold
  in dimension 2.
-/

namespace LogicUnity.Lanes.OpusC9

open LogicUnity.TrackC LogicUnity.Lanes.OpusC4 LogicUnity.Lanes.OpusC6 Matrix

theorem mul_apply_three' (A B : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) (i j : Fin (2 + 1)) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

theorem tt2_dim2 (I : MatrixInterp 2) (hT : I.IsUpperTriangular) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (ht : I.mat .t 1 1 = 0) (h2 : I.mat .d2 1 1 = 0) :
    I.mat .t 0 1 ≤ I.mat .d2 0 1 := by
  have z10 : ∀ σ, I.mat σ 1 0 = 0 := fun σ => hT σ 1 0 (by decide)
  have z20 : ∀ σ, I.mat σ 2 0 = 0 := fun σ => hT σ 2 0 (by decide)
  have z21 : ∀ σ, I.mat σ 2 1 = 0 := fun σ => hT σ 2 1 (by decide)
  have hl2 := hw .l2 0 0
  have ht2 := hw .t2 0 1
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one] at hl2 ht2
  simp only [mul_apply_three'] at hl2 ht2
  simp only [z10, z20, z21, ht, h2, mul_zero, zero_mul, add_zero] at hl2 ht2
  have hL := h00 .lmark
  have hF := h00 .f
  have hTt := h00 .t
  have h2t : I.mat .t 0 0 ≤ I.mat .d2 0 0 := by
    have : I.mat .lmark 0 0 * (I.mat .f 0 0 * I.mat .t 0 0) ≤
        I.mat .lmark 0 0 * I.mat .d2 0 0 := by nlinarith
    have h' := le_of_mul_le_mul_left this (by linarith)
    nlinarith
  have hc := I.nonneg .t 0 1
  have h3 : I.mat .t 0 0 * I.mat .t 0 1 ≤ I.mat .t 0 0 * I.mat .d2 0 1 := by nlinarith
  exact le_of_mul_le_mul_left h3 (by linarith)

theorem tR_t2_row0_dim2 (I : MatrixInterp 2) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (ht : I.mat .t 1 1 = 0) (h2 : I.mat .d2 1 1 = 0) :
    throughTop I 1 (by decide) Rule.tR.lhs 0 ≤ throughTop I 1 (by decide) Rule.tR.rhs 0 ∧
      throughTop I 1 (by decide) Rule.t2.lhs 0 ≤ throughTop I 1 (by decide) Rule.t2.rhs 0 :=
  LogicUnity.Lanes.OpusC8.tR_t2_row0_of_le I hT hw 1 (by decide) (by decide)
    (fun b hb => by fin_cases b <;> simp_all [Fin.last])
    ht h2 (tt2_dim2 I hT hw h00 ht h2)

end LogicUnity.Lanes.OpusC9

#print axioms LogicUnity.Lanes.OpusC9.mul_apply_three'
#print axioms LogicUnity.Lanes.OpusC9.tt2_dim2
#print axioms LogicUnity.Lanes.OpusC9.tR_t2_row0_dim2
