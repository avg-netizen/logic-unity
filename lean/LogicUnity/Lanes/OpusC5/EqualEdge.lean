import LogicUnity.Lanes.OpusC5.KindBEdge

/-!
# LogicUnity.Lanes.OpusC5.EqualEdge

**An equal-diagonal state `m` (`f_m = t_m = e`, `0_m = 1_m = 2_m = ζ > 0`) has no direct edge
into the next state `i` when `i` is of kind (C) with `f_i > e` or `t_i > e`.**

* `equal_kindC_no_edge` — the edge lemma (any dimension, adjacent states).
* `dim3_equal_kindC_second` — dimension 3: state 1 of equal diagonal `e` with `ζ > 0`, state 2 of
  kind (C) with `max(f_2, t_2) > max(1, e)` (stated as two disjunctions): state 2 is not
  reachable after `normMarkers`.
-/

namespace LogicUnity.Lanes.OpusC5

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC3

variable {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem equal_kindC_no_edge (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (m i : Fin (d + 1)) (hm : i.val = m.val + 1)
    (hft : J.mat .f m m = J.mat .t m m) (z01 : J.mat .d0 m m = J.mat .d1 m m)
    (z12 : J.mat .d1 m m = J.mat .d2 m m) (hz : 0 < J.mat .d0 m m)
    (cf : 0 < J.mat .f i i) (ct : 0 < J.mat .t i i)
    (c0 : J.mat .d0 i i = 0) (c1 : J.mat .d1 i i = 0) (c2 : J.mat .d2 i i = 0)
    (hbig : J.mat .t m m < J.mat .f i i ∨ J.mat .t m m < J.mat .t i i) :
    J.mat .d0 m i = 0 ∧ J.mat .d1 m i = 0 ∧ J.mat .d2 m i = 0 ∧ J.mat .f m i = 0 ∧
      J.mat .t m i = 0 := by
  have am := adj_mul J hT m i hm
  have x1 := hw .f0 m i
  have x2 := hw .f1 m i
  have x3 := hw .f2 m i
  have x4 := hw .t0 m i
  have x5 := hw .t1 m i
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, am] at x1 x2 x3 x4 x5
  simp only [c0, c1, c2, zero_mul, mul_zero, zero_add, add_zero] at x1 x2 x3 x4 x5
  have h1 : J.mat .d1 m m = J.mat .d0 m m := z01.symm
  have h2 : J.mat .d2 m m = J.mat .d0 m m := by rw [← z12, ← z01]
  simp only [hft, h1, h2] at x1 x2 x3 x4 x5
  have ne : 0 ≤ J.mat .t m m := J.nonneg _ _ _
  have nfi : 0 ≤ J.mat .f i i := J.nonneg _ _ _
  have n0 := J.nonneg .d0 m i
  have n1 := J.nonneg .d1 m i
  have n2 := J.nonneg .d2 m i
  have nf := J.nonneg .f m i
  have nt := J.nonneg .t m i
  generalize J.mat .t m m = e at *
  generalize J.mat .d0 m m = ζ at *
  generalize J.mat .d0 m i = p0 at *
  generalize J.mat .d1 m i = p1 at *
  generalize J.mat .d2 m i = p2 at *
  generalize J.mat .f m i = pf at *
  generalize J.mat .t m i = pt at *
  generalize J.mat .f i i = ef at *
  generalize J.mat .t i i = et at *
  have q1 := mul_nonneg hz.le nf
  have q2 := mul_nonneg hz.le nt
  rcases hbig with h | h
  · -- f_i > e
    have e0 : p0 = 0 := by
      have : p0 * (ef - e) ≤ 0 := by nlinarith
      by_contra hne
      have : 0 < p0 * (ef - e) := mul_pos (lt_of_le_of_ne n0 (Ne.symm hne)) (by linarith)
      linarith
    subst e0
    have ef0 : pf = 0 := by
      by_contra hne
      have : 0 < ζ * pf := mul_pos hz (lt_of_le_of_ne nf (Ne.symm hne))
      linarith
    subst ef0
    have a3 : p1 * ef ≤ e * p2 := by linarith
    have a5 : p2 * ef ≤ e * p1 := by linarith
    have b1 : p2 * ef * ef ≤ e * p1 * ef := mul_le_mul_of_nonneg_right a5 nfi
    have b2 : e * (p1 * ef) ≤ e * (e * p2) := mul_le_mul_of_nonneg_left a3 ne
    have e2 : p2 = 0 := by
      by_contra hne
      have hp : 0 < p2 := lt_of_le_of_ne n2 (Ne.symm hne)
      have : e * e < ef * ef := by nlinarith
      nlinarith
    subst e2
    have e1 : p1 = 0 := by
      by_contra hne
      have hp : 0 < p1 := lt_of_le_of_ne n1 (Ne.symm hne)
      have : 0 < p1 * ef := mul_pos hp (by linarith)
      linarith
    subst e1
    have et0 : pt = 0 := by
      by_contra hne
      have : 0 < ζ * pt := mul_pos hz (lt_of_le_of_ne nt (Ne.symm hne))
      linarith
    exact ⟨rfl, rfl, rfl, rfl, et0⟩
  · -- t_i > e
    have a2 : p0 * et ≤ e * p1 := by linarith
    have a4 : p1 * et ≤ e * p0 := by linarith
    have b1 : p0 * et * et ≤ e * p1 * et := mul_le_mul_of_nonneg_right a2 ct.le
    have b2 : e * (p1 * et) ≤ e * (e * p0) := mul_le_mul_of_nonneg_left a4 ne
    have e0 : p0 = 0 := by
      by_contra hne
      have hp : 0 < p0 := lt_of_le_of_ne n0 (Ne.symm hne)
      have : e * e < et * et := by nlinarith
      nlinarith
    subst e0
    have e1 : p1 = 0 := by
      by_contra hne
      have hp : 0 < p1 := lt_of_le_of_ne n1 (Ne.symm hne)
      have : 0 < p1 * et := mul_pos hp ct
      linarith
    subst e1
    have et0 : pt = 0 := by
      by_contra hne
      have : 0 < ζ * pt := mul_pos hz (lt_of_le_of_ne nt (Ne.symm hne))
      linarith
    subst et0
    have e2 : p2 = 0 := by
      by_contra hne
      have : 0 < p2 * ef := mul_pos (lt_of_le_of_ne n2 (Ne.symm hne)) cf
      linarith
    subst e2
    have ef0 : pf = 0 := by
      by_contra hne
      have : 0 < ζ * pf := mul_pos hz (lt_of_le_of_ne nf (Ne.symm hne))
      linarith
    exact ⟨rfl, rfl, rfl, ef0, rfl⟩

/-- **Dimension 3: state 1 of equal diagonal `e = f_1 = t_1` with ternary diagonal `ζ > 0`;
state 2 of kind (C) with `f_2` or `t_2` above `e`, and `f_2` or `t_2` above `1`: state 2 is not
reachable.** -/
theorem dim3_equal_kindC_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hft : I.mat .f 1 1 = I.mat .t 1 1) (z01 : I.mat .d0 1 1 = I.mat .d1 1 1)
    (z12 : I.mat .d1 1 1 = I.mat .d2 1 1) (hz : 0 < I.mat .d0 1 1)
    (cf : 0 < I.mat .f 2 2) (ct : 0 < I.mat .t 2 2)
    (c0 : I.mat .d0 2 2 = 0) (c1 : I.mat .d1 2 2 = 0) (c2 : I.mat .d2 2 2 = 0)
    (hbigE : I.mat .t 1 1 < I.mat .f 2 2 ∨ I.mat .t 1 1 < I.mat .t 2 2)
    (hbig : 1 < I.mat .f 2 2 ∨ 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  have hTJ := normMarkers_triangular I hT
  have hwJ := normMarkers_weak I hw
  have ndJ : ∀ σ : Sym, σ ≠ .lmark ∧ σ ≠ .rmark → ∀ a b,
      (normMarkers I).mat σ a b = I.mat σ a b := fun σ hσ a b => nd I σ hσ a b
  obtain ⟨e0, e1, e2, ef, et⟩ := equal_kindC_no_edge (normMarkers I) hTJ hwJ 1 2 rfl
    (by rw [ndJ .f (by decide), ndJ .t (by decide)]; exact hft)
    (by rw [ndJ .d0 (by decide), ndJ .d1 (by decide)]; exact z01)
    (by rw [ndJ .d1 (by decide), ndJ .d2 (by decide)]; exact z12)
    (by rw [ndJ .d0 (by decide)]; exact hz)
    (by rw [ndJ .f (by decide)]; exact cf) (by rw [ndJ .t (by decide)]; exact ct)
    (by rw [ndJ .d0 (by decide)]; exact c0) (by rw [ndJ .d1 (by decide)]; exact c1)
    (by rw [ndJ .d2 (by decide)]; exact c2)
    (by rw [ndJ .f (by decide), ndJ .t (by decide)]; exact hbigE)
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  refine kindC_entry_dead' (normMarkers I) hTJ (normMarkers_first I h00) hwJ 2 h20
    (dim3_entryClean2 I ?_) (norm_rmark_col I 2 h20 h2l 0) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    cases σ
    case lmark => exact absurd rfl hσ.1
    case rmark => exact absurd rfl hσ.2
    · exact e0
    · exact e1
    · exact e2
    · exact ef
    · exact et
  · rw [ndJ .t (by decide)]; exact ct
  · rw [ndJ .d0 (by decide)]; exact c0
  · rw [ndJ .d1 (by decide)]; exact c1
  · rw [ndJ .d2 (by decide)]; exact c2
  · rw [ndJ .f (by decide), ndJ .t (by decide)]; exact hbig

end LogicUnity.Lanes.OpusC5

#print axioms LogicUnity.Lanes.OpusC5.equal_kindC_no_edge
#print axioms LogicUnity.Lanes.OpusC5.dim3_equal_kindC_second
