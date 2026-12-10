import LogicUnity.Lanes.OpusC10.Path

/-!
# LogicUnity.Lanes.OpusC11.HPath

Per-letter ingredients of the hand argument for `hpath` (C-digitentry REPORT, CONJECTURE).

* `t01_le` — rule `t0` at `(0,1)` with `0_1 = 0`: `1(0,0)·t(0,1) ≤ t(0,0)·0(0,1)`.
* `t01_mul_zero` — hence `0(0,1)·p = 0 ⇒ t(0,1)·p = 0` (using `1 ≤ 1(0,0)`).
* `eval_snoc_01`, `eval_snoc_02` — last-letter expansions of `(uσ)(0,1)`, `(uσ)(0,2)` in an
  upper-triangular dimension-3 interpretation.
* `snoc_P` — the `P` step: `u(0,2) = 0`, `u(0,1)·σ(1,2) = 0`, `σ(0,2) = 0` ⇒ `(uσ)(0,2) = 0`.
-/

namespace LogicUnity.Lanes.OpusC11

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC10

theorem eval_snoc_01 (J : MatrixInterp 3) (hT : J.IsUpperTriangular) (u : List Sym) (σ : Sym) :
    J.eval (u ++ [σ]) 0 1 = J.eval u 0 0 * J.mat σ 0 1 + J.eval u 0 1 * J.mat σ 1 1 := by
  rw [J.eval_append, eval_single, Matrix.mul_apply, Fin.sum_univ_four]
  rw [hT σ 2 1 (by decide), hT σ 3 1 (by decide)]
  ring

theorem eval_snoc_02 (J : MatrixInterp 3) (hT : J.IsUpperTriangular) (u : List Sym) (σ : Sym) :
    J.eval (u ++ [σ]) 0 2 = J.eval u 0 0 * J.mat σ 0 2 + J.eval u 0 1 * J.mat σ 1 2
      + J.eval u 0 2 * J.mat σ 2 2 := by
  rw [J.eval_append, eval_single, Matrix.mul_apply, Fin.sum_univ_four]
  rw [hT σ 3 2 (by decide)]
  ring

theorem snoc_P (J : MatrixInterp 3) (hT : J.IsUpperTriangular) (u : List Sym) (σ : Sym)
    (hz : J.mat σ 0 2 = 0) (hP : J.eval u 0 2 = 0) (hQ : J.eval u 0 1 * J.mat σ 1 2 = 0) :
    J.eval (u ++ [σ]) 0 2 = 0 := by
  rw [eval_snoc_02 J hT, hz, hP, hQ]; ring

theorem t01_le (J : MatrixInterp 3) (hT : J.IsUpperTriangular) (hw : J.WeaklyOrients)
    (z1 : J.mat .d0 1 1 = 0) :
    J.mat .d1 0 0 * J.mat .t 0 1 ≤ J.mat .t 0 0 * J.mat .d0 0 1 := by
  have h := rule2 J hw .t0 .t .d0 .d1 .t rfl rfl 1
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four] at h
  rw [hT .d0 2 1 (by decide), hT .d0 3 1 (by decide), hT .t 2 1 (by decide),
    hT .t 3 1 (by decide), z1] at h
  have : 0 ≤ J.mat .d1 0 1 * J.mat .t 1 1 := mul_nonneg (J.nonneg _ _ _) (J.nonneg _ _ _)
  nlinarith

theorem t01_mul_zero (J : MatrixInterp 3) (hT : J.IsUpperTriangular) (hw : J.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ J.mat σ 0 0) (z1 : J.mat .d0 1 1 = 0) (p : ℝ) (hp : 0 ≤ p)
    (h0 : J.mat .d0 0 1 * p = 0) : J.mat .t 0 1 * p = 0 := by
  have hle := t01_le J hT hw z1
  have ht := J.nonneg .t 0 1
  have h1 := h00 .d1
  have key : J.mat .d1 0 0 * J.mat .t 0 1 * p ≤ J.mat .t 0 0 * (J.mat .d0 0 1 * p) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hle hp
  rw [h0, mul_zero] at key
  have hge : J.mat .t 0 1 * p ≤ J.mat .d1 0 0 * J.mat .t 0 1 * p := by
    rw [mul_assoc]
    have : 0 ≤ J.mat .t 0 1 * p := mul_nonneg ht hp
    nlinarith
  exact le_antisymm (le_trans hge key) (mul_nonneg ht hp)

end LogicUnity.Lanes.OpusC11

#print axioms LogicUnity.Lanes.OpusC11.eval_snoc_01
#print axioms LogicUnity.Lanes.OpusC11.eval_snoc_02
#print axioms LogicUnity.Lanes.OpusC11.snoc_P
#print axioms LogicUnity.Lanes.OpusC11.t01_le
#print axioms LogicUnity.Lanes.OpusC11.t01_mul_zero
