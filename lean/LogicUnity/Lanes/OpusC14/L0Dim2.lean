import LogicUnity.Lanes.OpusC9.TT2Dim2

/-!
# LogicUnity.Lanes.OpusC14.L0Dim2

Lane `lanes/opus/C-l0cert`, conjecture LU-C-row0-l0 in dimension 2 (single intermediate
state `m = 1`, kind (B): `t(1,1) = 2(1,1) = 0`).

Notation `a_σ = σ(0,0)`, `c_σ = σ(0,1)`, `v_σ = σ(0,2)`, `s_σ = σ(1,1)`, `e_σ = σ(1,2)`.

* `v2_le_vt_dim2` — rule `tR` at `(0,2)` with `a_t ≤ a_2`, `c_t ≤ c_2` (OpusC9): `v_2 ≤ v_t`.
* `l0_dim2` — if `c_◁ > 0` then `e_0 + s_0·e_t ≤ e_t`, in particular `e_0 ≤ e_t`.
  Chain: `e_0 + s_0 e_t ≤ s_f e_1 + e_f` (rule `f1` at `(1,2)`) `≤ s_f e_t + e_f`
  (`t0` at `(1,2)`: `e_1 ≤ e_t`) `≤ e_2` (weak orientation of rule `l2` at `(0,2)`:
  `a_◁(a_f v_t + c_f e_t + v_f) + c_◁(s_f e_t + e_f) ≤ a_◁ v_2 + c_◁ e_2`, with `v_2 ≤ v_t`,
  `a_f ≥ 1`, then cancel `c_◁ > 0`) `≤ e_t` (`t1` at `(1,2)`).
  Only weak orientation is used; no-strictness (`target_dim2General`) is not needed.
* `l0_dim2_le` — `e_0 ≤ e_t`.
* `l0_row0_dim2` — hence the `l0` row-0 condition of top-state isolation holds in `d = 2`.
-/

namespace LogicUnity.Lanes.OpusC14

open LogicUnity.TrackC LogicUnity.Lanes.OpusC4 LogicUnity.Lanes.OpusC6 Matrix
open LogicUnity.Lanes.OpusC9 (mul_apply_three')

theorem v2_le_vt_dim2 (I : MatrixInterp 2) (hT : I.IsUpperTriangular) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (ht : I.mat .t 1 1 = 0) (h2 : I.mat .d2 1 1 = 0) :
    I.mat .d2 0 2 ≤ I.mat .t 0 2 := by
  have z10 : ∀ σ, I.mat σ 1 0 = 0 := fun σ => hT σ 1 0 (by decide)
  have z20 : ∀ σ, I.mat σ 2 0 = 0 := fun σ => hT σ 2 0 (by decide)
  have z21 : ∀ σ, I.mat σ 2 1 = 0 := fun σ => hT σ 2 1 (by decide)
  have z22 : ∀ σ, I.mat σ 2 2 = 1 := fun σ => by
    have := I.bottom_row σ 2
    simpa using this
  have hl2 := hw .l2 0 0
  have htR := hw .tR 0 2
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one] at hl2 htR
  simp only [mul_apply_three'] at hl2 htR
  simp only [z10, z20, z21, z22, mul_zero, zero_mul, add_zero, mul_one] at hl2 htR
  have hL := h00 .lmark
  have hF := h00 .f
  have hTt := h00 .t
  have h2t : I.mat .t 0 0 ≤ I.mat .d2 0 0 := by
    have : I.mat .lmark 0 0 * (I.mat .f 0 0 * I.mat .t 0 0) ≤
        I.mat .lmark 0 0 * I.mat .d2 0 0 := by nlinarith
    have h' := le_of_mul_le_mul_left this (by linarith)
    nlinarith
  have hc := LogicUnity.Lanes.OpusC9.tt2_dim2 I hT hw h00 ht h2
  have hv := I.nonneg .rmark 0 2
  have he := I.nonneg .rmark 1 2
  have p1 : I.mat .t 0 0 * I.mat .rmark 0 2 ≤ I.mat .d2 0 0 * I.mat .rmark 0 2 :=
    mul_le_mul_of_nonneg_right h2t hv
  have p2 : I.mat .t 0 1 * I.mat .rmark 1 2 ≤ I.mat .d2 0 1 * I.mat .rmark 1 2 :=
    mul_le_mul_of_nonneg_right hc he
  linarith

theorem l0_dim2 (I : MatrixInterp 2) (hT : I.IsUpperTriangular) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (ht : I.mat .t 1 1 = 0) (h2 : I.mat .d2 1 1 = 0)
    (hC : 0 < I.mat .lmark 0 1) :
    I.mat .d0 1 2 + I.mat .d0 1 1 * I.mat .t 1 2 ≤ I.mat .t 1 2 := by
  have z10 : ∀ σ, I.mat σ 1 0 = 0 := fun σ => hT σ 1 0 (by decide)
  have z20 : ∀ σ, I.mat σ 2 0 = 0 := fun σ => hT σ 2 0 (by decide)
  have z21 : ∀ σ, I.mat σ 2 1 = 0 := fun σ => hT σ 2 1 (by decide)
  have z22 : ∀ σ, I.mat σ 2 2 = 1 := fun σ => by
    have := I.bottom_row σ 2
    simpa using this
  have hl2 := hw .l2 0 2
  have hf1 := hw .f1 1 2
  have ht0 := hw .t0 1 2
  have ht1 := hw .t1 1 2
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one] at hl2 hf1 ht0 ht1
  simp only [mul_apply_three'] at hl2 hf1 ht0 ht1
  simp only [z10, z20, z21, z22, ht, h2, zero_mul, add_zero, zero_add, mul_one]
    at hl2 hf1 ht0 ht1
  have hv := v2_le_vt_dim2 I hT hw h00 ht h2
  have hA := I.nonneg .lmark 0 0
  have hF := h00 .f
  have hvt := I.nonneg .t 0 2
  have hcf := I.nonneg .f 0 1
  have het := I.nonneg .t 1 2
  have hvf := I.nonneg .f 0 2
  have hsf := I.nonneg .f 1 1
  have hs1 := I.nonneg .d1 1 1
  have he1 := I.nonneg .d1 1 2
  -- rule l2 at (0,2), equality part, gives c_◁ (s_f e_t + e_f) ≤ c_◁ e_2
  have key : I.mat .lmark 0 1 * (I.mat .f 1 1 * I.mat .t 1 2 + I.mat .f 1 2) ≤
      I.mat .lmark 0 1 * I.mat .d2 1 2 := by
    have h1 : I.mat .lmark 0 0 * I.mat .t 0 2 ≤
        I.mat .lmark 0 0 * (I.mat .f 0 0 * I.mat .t 0 2) := by
      apply mul_le_mul_of_nonneg_left _ hA; nlinarith
    have h3 : I.mat .lmark 0 0 * I.mat .d2 0 2 ≤ I.mat .lmark 0 0 * I.mat .t 0 2 :=
      mul_le_mul_of_nonneg_left hv hA
    have h4 : 0 ≤ I.mat .lmark 0 0 * (I.mat .f 0 1 * I.mat .t 1 2) :=
      mul_nonneg hA (mul_nonneg hcf het)
    have h5 : 0 ≤ I.mat .lmark 0 0 * I.mat .f 0 2 := mul_nonneg hA hvf
    linear_combination hl2 + h1 + h3 + h4 + h5
  have key' : I.mat .f 1 1 * I.mat .t 1 2 + I.mat .f 1 2 ≤ I.mat .d2 1 2 :=
    le_of_mul_le_mul_left key hC
  have hse : I.mat .f 1 1 * I.mat .d1 1 2 ≤ I.mat .f 1 1 * I.mat .t 1 2 := by
    apply mul_le_mul_of_nonneg_left _ hsf; nlinarith
  nlinarith

theorem l0_dim2_le (I : MatrixInterp 2) (hT : I.IsUpperTriangular) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (ht : I.mat .t 1 1 = 0) (h2 : I.mat .d2 1 1 = 0)
    (hC : 0 < I.mat .lmark 0 1) :
    I.mat .d0 1 2 ≤ I.mat .t 1 2 := by
  have h := l0_dim2 I hT hw h00 ht h2 hC
  have := mul_nonneg (I.nonneg .d0 1 1) (I.nonneg .t 1 2)
  linarith

/-- LU-C-row0-l0 in dimension 2: the `l0` row-0 condition of top-state isolation at `m = 1`. -/
theorem l0_row0_dim2 (I : MatrixInterp 2) (hT : I.IsUpperTriangular) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (ht : I.mat .t 1 1 = 0) (h2 : I.mat .d2 1 1 = 0)
    (hC : 0 < I.mat .lmark 0 1) :
    throughTop I 1 (by decide) Rule.l0.lhs 0 ≤ throughTop I 1 (by decide) Rule.l0.rhs 0 :=
  LogicUnity.Lanes.OpusC8.l0_row0_of_le I 1 (by decide) (by decide)
    (l0_dim2_le I hT hw h00 ht h2 hC)

end LogicUnity.Lanes.OpusC14

#print axioms LogicUnity.Lanes.OpusC14.v2_le_vt_dim2
#print axioms LogicUnity.Lanes.OpusC14.l0_dim2
#print axioms LogicUnity.Lanes.OpusC14.l0_dim2_le
#print axioms LogicUnity.Lanes.OpusC14.l0_row0_dim2
