import LogicUnity.Lanes.OpusC5.EntryClean

/-!
# LogicUnity.Lanes.OpusC5.KindBEdge

**A kind-(B) state with `0_m > 0` has no direct edge into the next state when that state has
`0_i = 1_i = 0` and `t_i > 0`** (every kind-(A) and every kind-(C) state). Hence in dimension 3 a
kind-(B) state 1 with `0_1 > 0` leaves state 2 entry-clean, and the entry-side theorems apply
to state 2.

* `kindB_no_edge` — the edge lemma (any dimension, adjacent states).
* `dim3_kindB_kindC_second` — dimension 3: state 1 with `t_1 = 1_1 = 2_1 = 0 < 0_1`, state 2 of
  kind (C) with `f_2 > 1` or `t_2 > 1`: state 2 is not reachable after `normMarkers`.
* `dim3_kindB_kindA_second` — the same with state 2 of kind (A) and `t_2 > 1`.
-/

namespace LogicUnity.Lanes.OpusC5

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC3

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem kindB_no_edge (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (m i : Fin (d + 1)) (hm : i.val = m.val + 1)
    (bt : J.mat .t m m = 0) (b1 : J.mat .d1 m m = 0) (b2 : J.mat .d2 m m = 0)
    (b0 : 0 < J.mat .d0 m m)
    (c0 : J.mat .d0 i i = 0) (c1 : J.mat .d1 i i = 0) (ct : 0 < J.mat .t i i) :
    J.mat .d0 m i = 0 ∧ J.mat .d1 m i = 0 ∧ J.mat .d2 m i = 0 ∧ J.mat .f m i = 0 ∧
      J.mat .t m i = 0 := by
  have am := adj_mul J hT m i hm
  have x1 := hw .f0 m i
  have x2 := hw .f1 m i
  have x4 := hw .t0 m i
  have x6 := hw .t2 m i
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, am] at x1 x2 x4 x6
  simp only [bt, b1, b2, c0, c1, zero_mul, mul_zero, zero_add, add_zero] at x1 x2 x4 x6
  have n0 := J.nonneg .d0 m i
  have n1 := J.nonneg .d1 m i
  have n2 := J.nonneg .d2 m i
  have nf := J.nonneg .f m i
  have nt := J.nonneg .t m i
  have nfm := J.nonneg .f m m
  have nfi := J.nonneg .f i i
  have nzi := J.nonneg .d2 i i
  have e1 : J.mat .d1 m i = 0 := by nlinarith
  rw [e1, mul_zero] at x2
  have e0 : J.mat .d0 m i = 0 := by nlinarith
  have et : J.mat .t m i = 0 := by nlinarith
  rw [e0, mul_zero] at x1
  have ef : J.mat .f m i = 0 := by nlinarith
  rw [et, zero_mul] at x6
  have e2 : J.mat .d2 m i = 0 := by nlinarith
  exact ⟨e0, e1, e2, ef, et⟩

/-- Dimension 3: entry-cleanness of state 2 from a no-edge fact `1 → 2`. -/
theorem dim3_entryClean2 (I : MatrixInterp 3)
    (e : ∀ σ : Sym, σ ≠ .lmark ∧ σ ≠ .rmark → (normMarkers I).mat σ 1 2 = 0) :
    EntryClean (normMarkers I) 2 := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h1l : (1 : Fin 4) ≠ Fin.last 3 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  intro m h1 h2
  have hm1 : m = 1 := by
    rw [Fin.lt_def] at h1 h2
    simp at h1 h2
    ext; simp; omega
  subst hm1
  left
  intro σ
  cases σ
  case lmark => exact norm_lmark_row I 1 h10 h1l 2
  case rmark => exact norm_rmark_col I 2 h20 h2l 1
  all_goals exact e _ (by decide)

/-- **Dimension 3: kind (B) at 1 with `0_1 > 0`, kind (C) at 2 with `f_2 > 1` or `t_2 > 1`:
state 2 is not reachable.** -/
theorem dim3_kindB_kindC_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (bt : I.mat .t 1 1 = 0) (b1 : I.mat .d1 1 1 = 0) (b2 : I.mat .d2 1 1 = 0)
    (b0 : 0 < I.mat .d0 1 1)
    (ct : 0 < I.mat .t 2 2)
    (c0 : I.mat .d0 2 2 = 0) (c1 : I.mat .d1 2 2 = 0) (c2 : I.mat .d2 2 2 = 0)
    (hbig : 1 < I.mat .f 2 2 ∨ 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  have hTJ := normMarkers_triangular I hT
  have hwJ := normMarkers_weak I hw
  have ndJ : ∀ σ : Sym, σ ≠ .lmark ∧ σ ≠ .rmark → ∀ a b,
      (normMarkers I).mat σ a b = I.mat σ a b := fun σ hσ a b => nd I σ hσ a b
  obtain ⟨e0, e1, e2, ef, et⟩ := kindB_no_edge (normMarkers I) hTJ hwJ 1 2 rfl
    (by rw [ndJ .t (by decide)]; exact bt) (by rw [ndJ .d1 (by decide)]; exact b1)
    (by rw [ndJ .d2 (by decide)]; exact b2) (by rw [ndJ .d0 (by decide)]; exact b0)
    (by rw [ndJ .d0 (by decide)]; exact c0) (by rw [ndJ .d1 (by decide)]; exact c1)
    (by rw [ndJ .t (by decide)]; exact ct)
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

/-- **Dimension 3: kind (B) at 1 with `0_1 > 0`, kind (A) at 2 with `t_2 > 1`: state 2 is not
reachable.** -/
theorem dim3_kindB_kindA_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (bt : I.mat .t 1 1 = 0) (b1 : I.mat .d1 1 1 = 0) (b2 : I.mat .d2 1 1 = 0)
    (b0 : 0 < I.mat .d0 1 1)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (het : 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  have hTJ := normMarkers_triangular I hT
  have hwJ := normMarkers_weak I hw
  have ndJ : ∀ σ : Sym, σ ≠ .lmark ∧ σ ≠ .rmark → ∀ a b,
      (normMarkers I).mat σ a b = I.mat σ a b := fun σ hσ a b => nd I σ hσ a b
  obtain ⟨e0, e1, e2, ef, et⟩ := kindB_no_edge (normMarkers I) hTJ hwJ 1 2 rfl
    (by rw [ndJ .t (by decide)]; exact bt) (by rw [ndJ .d1 (by decide)]; exact b1)
    (by rw [ndJ .d2 (by decide)]; exact b2) (by rw [ndJ .d0 (by decide)]; exact b0)
    (by rw [ndJ .d0 (by decide)]; exact a0) (by rw [ndJ .d1 (by decide)]; exact a1)
    (by rw [ndJ .t (by decide)]; linarith)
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

end LogicUnity.Lanes.OpusC5

#print axioms LogicUnity.Lanes.OpusC5.kindB_no_edge
#print axioms LogicUnity.Lanes.OpusC5.dim3_kindB_kindC_second
#print axioms LogicUnity.Lanes.OpusC5.dim3_kindB_kindA_second
