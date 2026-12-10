import LogicUnity.Lanes.OpusC5.KindBEdge

/-!
# LogicUnity.Lanes.OpusC7.NoEdge

Partial and full no-edge lemmas for adjacent states `m`, `i = m + 1` of an upper triangular
weakly orienting interpretation, from the six digit rules at entry `(m, i)`.

Notation: at `m` the diagonal is `f, t, z0, z1, z2`; at `i` it is `F, T, Z0, Z1, Z2`; the edges
are `p0, p1, p2, pf, pt = σ(m, i)`.

* `kindA_kindA_digits` — kind (A) → kind (A): `p0 = p1 = 0`, `z2 · pf = 0`,
  `(z2 - Z2) · pt ≤ (t - T) · p2`.
* `kindA_kindA_no_edge` — kind (A) → kind (A) with `t < T` and `Z2 < z2`: all five edges vanish.
* `kindB0_kindA_digits` — kind (B) with `z0 = 0` → kind (A): `p0 = p1 = 0`, `p2 · T ≤ pt · Z2`.
* `kindB0_kindC_digits` — kind (B) with `z0 = 0` → kind (C): `p0 = p1 = p2 = 0`.
* `equal0_kindC_digits` — equal diagonal `f = t = e`, `ζ = 0` → kind (C) with `e < F` or
  `e < T`: `p0 = p1 = p2 = 0`.
* `equal0_kindA_digits` — equal diagonal, `ζ = 0` → kind (A) with `e < T`: `p0 = p1 = 0`,
  `(T - e) · p2 ≤ pt · Z2`.
* `kindA_kindC_digits` — kind (A), any `2_m` → kind (C): `p0 = p1 = p2 = 0`.
* `dim3_kindA_kindA_second` — dimension 3: kind (A) at 1 and at 2 with `t_1 < t_2`,
  `2_2 < 2_1`, `t_2 > 1`: state 2 is not reachable after `normMarkers`.
-/

namespace LogicUnity.Lanes.OpusC7

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC3 LogicUnity.Lanes.OpusC5

variable {d : ℕ}

/-- The six digit rules at an adjacent entry `(m, i)`, expanded. -/
theorem adj_six (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (m i : Fin (d + 1)) (hm : i.val = m.val + 1) :
    J.mat .d0 m m * J.mat .f m i + J.mat .d0 m i * J.mat .f i i ≤
        J.mat .f m m * J.mat .d0 m i + J.mat .f m i * J.mat .d0 i i ∧
    J.mat .d0 m m * J.mat .t m i + J.mat .d0 m i * J.mat .t i i ≤
        J.mat .f m m * J.mat .d1 m i + J.mat .f m i * J.mat .d1 i i ∧
    J.mat .d1 m m * J.mat .f m i + J.mat .d1 m i * J.mat .f i i ≤
        J.mat .f m m * J.mat .d2 m i + J.mat .f m i * J.mat .d2 i i ∧
    J.mat .d1 m m * J.mat .t m i + J.mat .d1 m i * J.mat .t i i ≤
        J.mat .t m m * J.mat .d0 m i + J.mat .t m i * J.mat .d0 i i ∧
    J.mat .d2 m m * J.mat .f m i + J.mat .d2 m i * J.mat .f i i ≤
        J.mat .t m m * J.mat .d1 m i + J.mat .t m i * J.mat .d1 i i ∧
    J.mat .d2 m m * J.mat .t m i + J.mat .d2 m i * J.mat .t i i ≤
        J.mat .t m m * J.mat .d2 m i + J.mat .t m i * J.mat .d2 i i := by
  have am := adj_mul J hT m i hm
  have x1 := hw .f0 m i
  have x2 := hw .f1 m i
  have x3 := hw .f2 m i
  have x4 := hw .t0 m i
  have x5 := hw .t1 m i
  have x6 := hw .t2 m i
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, am] at x1 x2 x3 x4 x5 x6
  exact ⟨x1, x2, x3, x4, x5, x6⟩

/-- **Kind (A) → kind (A), adjacent: the digit rules at `(m, i)`.** -/
theorem kindA_kindA_digits (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (m i : Fin (d + 1)) (hm : i.val = m.val + 1)
    (kf : J.mat .f m m = 0) (k0 : J.mat .d0 m m = 0) (k1 : J.mat .d1 m m = 0)
    (af : J.mat .f i i = 0) (a0 : J.mat .d0 i i = 0) (a1 : J.mat .d1 i i = 0)
    (aT : 0 < J.mat .t i i) :
    J.mat .d0 m i = 0 ∧ J.mat .d1 m i = 0 ∧ J.mat .d2 m m * J.mat .f m i = 0 ∧
      (J.mat .d2 m m - J.mat .d2 i i) * J.mat .t m i ≤
        (J.mat .t m m - J.mat .t i i) * J.mat .d2 m i := by
  obtain ⟨_, x2, _, x4, x5, x6⟩ := adj_six J hT hw m i hm
  simp only [kf, k0, k1, af, a0, a1, zero_mul, mul_zero, zero_add, add_zero] at x2 x4 x5 x6
  have n0 := J.nonneg .d0 m i
  have n1 := J.nonneg .d1 m i
  have nf := J.nonneg .f m i
  have nz := J.nonneg .d2 m m
  have e0 : J.mat .d0 m i = 0 := by nlinarith
  rw [e0, mul_zero] at x4
  have e1 : J.mat .d1 m i = 0 := by nlinarith
  rw [e1, mul_zero] at x5
  refine ⟨e0, e1, le_antisymm x5 (mul_nonneg nz nf), by nlinarith⟩

/-- **Kind (A) → kind (A) with `t_m < t_i` and `2_i < 2_m`: no direct edge.** -/
theorem kindA_kindA_no_edge (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (m i : Fin (d + 1)) (hm : i.val = m.val + 1)
    (kf : J.mat .f m m = 0) (k0 : J.mat .d0 m m = 0) (k1 : J.mat .d1 m m = 0)
    (af : J.mat .f i i = 0) (a0 : J.mat .d0 i i = 0) (a1 : J.mat .d1 i i = 0)
    (htt : J.mat .t m m < J.mat .t i i) (hzz : J.mat .d2 i i < J.mat .d2 m m) :
    J.mat .d0 m i = 0 ∧ J.mat .d1 m i = 0 ∧ J.mat .d2 m i = 0 ∧ J.mat .f m i = 0 ∧
      J.mat .t m i = 0 := by
  have nt := J.nonneg .t m m
  have nZ := J.nonneg .d2 i i
  obtain ⟨e0, e1, ef, h⟩ := kindA_kindA_digits J hT hw m i hm kf k0 k1 af a0 a1 (by linarith)
  have n2 := J.nonneg .d2 m i
  have npt := J.nonneg .t m i
  have nf := J.nonneg .f m i
  have e2 : J.mat .d2 m i = 0 := by nlinarith
  rw [e2, mul_zero] at h
  have et : J.mat .t m i = 0 := by nlinarith
  have ef' : J.mat .f m i = 0 := by
    rcases mul_eq_zero.mp ef with h' | h'
    · linarith
    · exact h'
  exact ⟨e0, e1, e2, ef', et⟩

/-- **Kind (B) with `0_m = 0` → kind (A), adjacent: the digit rules at `(m, i)`.** -/
theorem kindB0_kindA_digits (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (m i : Fin (d + 1)) (hm : i.val = m.val + 1)
    (bt : J.mat .t m m = 0) (b0 : J.mat .d0 m m = 0) (b1 : J.mat .d1 m m = 0)
    (b2 : J.mat .d2 m m = 0)
    (af : J.mat .f i i = 0) (a0 : J.mat .d0 i i = 0) (a1 : J.mat .d1 i i = 0)
    (aT : 0 < J.mat .t i i) :
    J.mat .d0 m i = 0 ∧ J.mat .d1 m i = 0 ∧
      J.mat .d2 m i * J.mat .t i i ≤ J.mat .t m i * J.mat .d2 i i := by
  obtain ⟨_, x2, _, x4, _, x6⟩ := adj_six J hT hw m i hm
  simp only [bt, b0, b1, b2, a0, a1, zero_mul, mul_zero, zero_add, add_zero] at x2 x4 x6
  have n0 := J.nonneg .d0 m i
  have n1 := J.nonneg .d1 m i
  have nfm := J.nonneg .f m m
  have e1 : J.mat .d1 m i = 0 := by nlinarith
  rw [e1, mul_zero] at x2
  have e0 : J.mat .d0 m i = 0 := by nlinarith
  exact ⟨e0, e1, by linarith⟩

/-- **Kind (B) with `0_m = 0` → kind (C), adjacent: no digit edge.** -/
theorem kindB0_kindC_digits (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (m i : Fin (d + 1)) (hm : i.val = m.val + 1)
    (bt : J.mat .t m m = 0) (b0 : J.mat .d0 m m = 0) (b1 : J.mat .d1 m m = 0)
    (b2 : J.mat .d2 m m = 0)
    (cf : 0 < J.mat .f i i) (ct : 0 < J.mat .t i i)
    (c0 : J.mat .d0 i i = 0) (c1 : J.mat .d1 i i = 0) (c2 : J.mat .d2 i i = 0) :
    J.mat .d0 m i = 0 ∧ J.mat .d1 m i = 0 ∧ J.mat .d2 m i = 0 := by
  obtain ⟨_, x2, _, x4, x5, _⟩ := adj_six J hT hw m i hm
  simp only [bt, b0, b1, b2, c0, c1, zero_mul, mul_zero, zero_add, add_zero] at x2 x4 x5
  have n0 := J.nonneg .d0 m i
  have n1 := J.nonneg .d1 m i
  have n2 := J.nonneg .d2 m i
  have nfm := J.nonneg .f m m
  have e1 : J.mat .d1 m i = 0 := by nlinarith
  rw [e1, mul_zero] at x2
  have e0 : J.mat .d0 m i = 0 := by nlinarith
  have e2 : J.mat .d2 m i = 0 := by nlinarith
  exact ⟨e0, e1, e2⟩

/-- **Equal diagonal with `ζ = 0` → kind (C) with `f_m < f_i` or `f_m < t_i`: no digit edge.** -/
theorem equal0_kindC_digits (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (m i : Fin (d + 1)) (hm : i.val = m.val + 1)
    (hft : J.mat .f m m = J.mat .t m m) (z0 : J.mat .d0 m m = 0) (z1 : J.mat .d1 m m = 0)
    (z2 : J.mat .d2 m m = 0)
    (cf : 0 < J.mat .f i i) (ct : 0 < J.mat .t i i)
    (c0 : J.mat .d0 i i = 0) (c1 : J.mat .d1 i i = 0) (c2 : J.mat .d2 i i = 0)
    (hbig : J.mat .t m m < J.mat .f i i ∨ J.mat .t m m < J.mat .t i i) :
    J.mat .d0 m i = 0 ∧ J.mat .d1 m i = 0 ∧ J.mat .d2 m i = 0 := by
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := adj_six J hT hw m i hm
  simp only [hft, z0, z1, z2, c0, c1, c2, zero_mul, mul_zero, zero_add, add_zero]
    at x1 x2 x3 x4 x5 x6
  have n0 := J.nonneg .d0 m i
  have n1 := J.nonneg .d1 m i
  have n2 := J.nonneg .d2 m i
  have ne := J.nonneg .t m m
  rcases hbig with h | h
  · have e0 : J.mat .d0 m i = 0 := by nlinarith
    rw [e0, mul_zero] at x4
    have e1 : J.mat .d1 m i = 0 := by nlinarith
    rw [e1, mul_zero] at x5
    have e2 : J.mat .d2 m i = 0 := by nlinarith
    exact ⟨e0, e1, e2⟩
  · have e2 : J.mat .d2 m i = 0 := by nlinarith
    rw [e2, mul_zero] at x3
    have e1 : J.mat .d1 m i = 0 := by nlinarith
    rw [e1, mul_zero] at x2
    have e0 : J.mat .d0 m i = 0 := by nlinarith
    exact ⟨e0, e1, e2⟩

/-- **Equal diagonal with `ζ = 0` → kind (A) with `t_m < t_i`: `p0 = p1 = 0`.** -/
theorem equal0_kindA_digits (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (m i : Fin (d + 1)) (hm : i.val = m.val + 1)
    (hft : J.mat .f m m = J.mat .t m m) (z0 : J.mat .d0 m m = 0) (z1 : J.mat .d1 m m = 0)
    (z2 : J.mat .d2 m m = 0)
    (af : J.mat .f i i = 0) (a0 : J.mat .d0 i i = 0) (a1 : J.mat .d1 i i = 0)
    (hbig : J.mat .t m m < J.mat .t i i) :
    J.mat .d0 m i = 0 ∧ J.mat .d1 m i = 0 ∧
      (J.mat .t i i - J.mat .t m m) * J.mat .d2 m i ≤ J.mat .t m i * J.mat .d2 i i := by
  obtain ⟨_, x2, _, x4, _, x6⟩ := adj_six J hT hw m i hm
  simp only [hft, z0, z1, z2, a0, a1, zero_mul, mul_zero, zero_add, add_zero] at x2 x4 x6
  have n0 := J.nonneg .d0 m i
  have n1 := J.nonneg .d1 m i
  have ne := J.nonneg .t m m
  -- x2 : p0 T ≤ e p1, x4 : p1 T ≤ e p0
  have e0 : J.mat .d0 m i = 0 := by
    have hs : J.mat .d0 m i * J.mat .t i i * J.mat .t i i ≤
        J.mat .t m m * J.mat .t m m * J.mat .d0 m i := by
      have := mul_le_mul_of_nonneg_left x4 ne
      have := mul_le_mul_of_nonneg_right x2 (le_of_lt (lt_of_le_of_lt ne hbig))
      nlinarith
    nlinarith [mul_pos (lt_of_le_of_lt ne hbig) (lt_of_le_of_lt ne hbig)]
  rw [e0, mul_zero] at x4
  have e1 : J.mat .d1 m i = 0 := by nlinarith
  exact ⟨e0, e1, by linarith⟩

/-- **Kind (A) (any `2_m`) → kind (C), adjacent: no digit edge.** (The full lemma
`kindA_kindC_no_edge` needs `2_m > 0`; with `2_m = 0` the letter edges survive, see `Cex`.) -/
theorem kindA_kindC_digits (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (m i : Fin (d + 1)) (hm : i.val = m.val + 1)
    (kf : J.mat .f m m = 0) (k0 : J.mat .d0 m m = 0) (k1 : J.mat .d1 m m = 0)
    (cf : 0 < J.mat .f i i) (ct : 0 < J.mat .t i i)
    (c0 : J.mat .d0 i i = 0) (c1 : J.mat .d1 i i = 0) :
    J.mat .d0 m i = 0 ∧ J.mat .d1 m i = 0 ∧ J.mat .d2 m i = 0 := by
  obtain ⟨_, x2, _, x4, x5, _⟩ := adj_six J hT hw m i hm
  simp only [kf, k0, k1, c0, c1, zero_mul, mul_zero, zero_add, add_zero] at x2 x4 x5
  have n0 := J.nonneg .d0 m i
  have n1 := J.nonneg .d1 m i
  have n2 := J.nonneg .d2 m i
  have nf := J.nonneg .f m i
  have nz := J.nonneg .d2 m m
  have e0 : J.mat .d0 m i = 0 := by nlinarith
  rw [e0, mul_zero] at x4
  have e1 : J.mat .d1 m i = 0 := by nlinarith
  rw [e1, mul_zero] at x5
  have e2 : J.mat .d2 m i = 0 := by nlinarith
  exact ⟨e0, e1, e2⟩

/-- **Dimension 3: kind (A) at 1 and at 2, `t_1 < t_2`, `2_2 < 2_1`, `t_2 > 1`: state 2 is not
reachable.** -/
theorem dim3_kindA_kindA_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (kf : I.mat .f 1 1 = 0) (k0 : I.mat .d0 1 1 = 0) (k1 : I.mat .d1 1 1 = 0)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (htt : I.mat .t 1 1 < I.mat .t 2 2) (hzz : I.mat .d2 2 2 < I.mat .d2 1 1)
    (het : 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  have hTJ := normMarkers_triangular I hT
  have hwJ := normMarkers_weak I hw
  have ndJ : ∀ σ : Sym, σ ≠ .lmark ∧ σ ≠ .rmark → ∀ a b,
      (normMarkers I).mat σ a b = I.mat σ a b := fun σ hσ a b => nd I σ hσ a b
  obtain ⟨e0, e1, e2, ef, et⟩ := kindA_kindA_no_edge (normMarkers I) hTJ hwJ 1 2 rfl
    (by rw [ndJ .f (by decide)]; exact kf) (by rw [ndJ .d0 (by decide)]; exact k0)
    (by rw [ndJ .d1 (by decide)]; exact k1) (by rw [ndJ .f (by decide)]; exact af)
    (by rw [ndJ .d0 (by decide)]; exact a0) (by rw [ndJ .d1 (by decide)]; exact a1)
    (by rw [ndJ .t (by decide), ndJ .t (by decide)]; exact htt)
    (by rw [ndJ .d2 (by decide), ndJ .d2 (by decide)]; exact hzz)
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  refine kindA_entry_dead' (normMarkers I) hTJ (normMarkers_first I h00) hwJ 2 h20
    (dim3_entryClean2 I ?_) (norm_rmark_col I 2 h20 h2l 0) ?_ ?_ ?_ ?_
  · intro σ hσ
    cases σ
    case lmark => exact absurd rfl hσ.1
    case rmark => exact absurd rfl hσ.2
    · exact e0
    · exact e1
    · exact e2
    · exact ef
    · exact et
  · rw [ndJ .f (by decide)]; exact af
  · rw [ndJ .d0 (by decide)]; exact a0
  · rw [ndJ .d1 (by decide)]; exact a1
  · rw [ndJ .t (by decide)]; exact het

end LogicUnity.Lanes.OpusC7

#print axioms LogicUnity.Lanes.OpusC7.adj_six
#print axioms LogicUnity.Lanes.OpusC7.kindA_kindA_digits
#print axioms LogicUnity.Lanes.OpusC7.kindA_kindA_no_edge
#print axioms LogicUnity.Lanes.OpusC7.kindB0_kindA_digits
#print axioms LogicUnity.Lanes.OpusC7.kindB0_kindC_digits
#print axioms LogicUnity.Lanes.OpusC7.equal0_kindC_digits
#print axioms LogicUnity.Lanes.OpusC7.equal0_kindA_digits
#print axioms LogicUnity.Lanes.OpusC7.kindA_kindC_digits
#print axioms LogicUnity.Lanes.OpusC7.dim3_kindA_kindA_second
