import LogicUnity.Lanes.OpusC7.NoEdge

/-!
# LogicUnity.Lanes.OpusC7.DeadFirst

`EntryClean` has a second disjunct, "`m` is not reachable", which needs no edge lemma at all.
In dimension 3 the only state between `0` and `2` is `1`, and the edge theorems of `EdgeNorm`
already make state 1 unreachable when it is of kind (C) with `max(f_1, t_1) > 1` or of kind (A)
with `t_1 > 1`. So in those cases state 2 is entry-clean whatever the edges `σ(1, 2)` are.

* `dim3_entryClean2_of_dead1` — `¬ Reach J 1 → EntryClean J 2` (after `normMarkers`).
* `dim3_dead1_kindA_second`, `dim3_dead1_kindC_second` — state 1 unreachable, state 2 of
  kind (A) with `t_2 > 1` / kind (C) with `max(f_2, t_2) > 1`: state 2 is unreachable.
* `dim3_bigA1_kindA_second`, `dim3_bigA1_kindC_second`, `dim3_bigC1_kindA_second`,
  `dim3_bigC1_kindC_second` — the four instantiations.
-/

namespace LogicUnity.Lanes.OpusC7

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC3 LogicUnity.Lanes.OpusC5

theorem dim3_entryClean2_of_dead1 (I : MatrixInterp 3) (h1 : ¬ Reach (normMarkers I) 1) :
    EntryClean (normMarkers I) 2 := by
  intro m hm1 hm2
  have : m = 1 := by
    rw [Fin.lt_def] at hm1 hm2
    simp at hm1 hm2
    ext; simp; omega
  subst this
  exact Or.inr h1

theorem dim3_dead1_kindA_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) (h1 : ¬ Reach (normMarkers I) 1)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (het : 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  have ndJ : ∀ σ : Sym, σ ≠ .lmark ∧ σ ≠ .rmark → ∀ a b,
      (normMarkers I).mat σ a b = I.mat σ a b := fun σ hσ a b => nd I σ hσ a b
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  refine kindA_entry_dead' (normMarkers I) (normMarkers_triangular I hT) (normMarkers_first I h00)
    (normMarkers_weak I hw) 2 h20 (dim3_entryClean2_of_dead1 I h1)
    (norm_rmark_col I 2 h20 h2l 0) ?_ ?_ ?_ ?_
  · rw [ndJ .f (by decide)]; exact af
  · rw [ndJ .d0 (by decide)]; exact a0
  · rw [ndJ .d1 (by decide)]; exact a1
  · rw [ndJ .t (by decide)]; exact het

theorem dim3_dead1_kindC_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) (h1 : ¬ Reach (normMarkers I) 1)
    (ct : 0 < I.mat .t 2 2)
    (c0 : I.mat .d0 2 2 = 0) (c1 : I.mat .d1 2 2 = 0) (c2 : I.mat .d2 2 2 = 0)
    (hbig : 1 < I.mat .f 2 2 ∨ 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  have ndJ : ∀ σ : Sym, σ ≠ .lmark ∧ σ ≠ .rmark → ∀ a b,
      (normMarkers I).mat σ a b = I.mat σ a b := fun σ hσ a b => nd I σ hσ a b
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  refine kindC_entry_dead' (normMarkers I) (normMarkers_triangular I hT) (normMarkers_first I h00)
    (normMarkers_weak I hw) 2 h20 (dim3_entryClean2_of_dead1 I h1)
    (norm_rmark_col I 2 h20 h2l 0) ?_ ?_ ?_ ?_ ?_
  · rw [ndJ .t (by decide)]; exact ct
  · rw [ndJ .d0 (by decide)]; exact c0
  · rw [ndJ .d1 (by decide)]; exact c1
  · rw [ndJ .d2 (by decide)]; exact c2
  · rw [ndJ .f (by decide), ndJ .t (by decide)]; exact hbig

theorem dim3_bigA1_kindA_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (kf : I.mat .f 1 1 = 0) (k0 : I.mat .d0 1 1 = 0) (k1 : I.mat .d1 1 1 = 0)
    (ht1 : 1 < I.mat .t 1 1)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (het : 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 :=
  dim3_dead1_kindA_second I hT h00 hw
    (state1_kindA_dead I hT h00 hw 1 rfl (by decide) kf k0 k1 ht1) af a0 a1 het

theorem dim3_bigA1_kindC_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (kf : I.mat .f 1 1 = 0) (k0 : I.mat .d0 1 1 = 0) (k1 : I.mat .d1 1 1 = 0)
    (ht1 : 1 < I.mat .t 1 1)
    (ct : 0 < I.mat .t 2 2)
    (c0 : I.mat .d0 2 2 = 0) (c1 : I.mat .d1 2 2 = 0) (c2 : I.mat .d2 2 2 = 0)
    (hbig : 1 < I.mat .f 2 2 ∨ 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 :=
  dim3_dead1_kindC_second I hT h00 hw
    (state1_kindA_dead I hT h00 hw 1 rfl (by decide) kf k0 k1 ht1) ct c0 c1 c2 hbig

theorem dim3_bigC1_kindA_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (ct1 : 0 < I.mat .t 1 1)
    (c01 : I.mat .d0 1 1 = 0) (c11 : I.mat .d1 1 1 = 0) (c21 : I.mat .d2 1 1 = 0)
    (hbig1 : 1 < I.mat .f 1 1 ∨ 1 < I.mat .t 1 1)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (het : 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 :=
  dim3_dead1_kindA_second I hT h00 hw
    (state1_kindC_dead I hT h00 hw 1 rfl (by decide) ct1 c01 c11 c21 hbig1) af a0 a1 het

theorem dim3_bigC1_kindC_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (ct1 : 0 < I.mat .t 1 1)
    (c01 : I.mat .d0 1 1 = 0) (c11 : I.mat .d1 1 1 = 0) (c21 : I.mat .d2 1 1 = 0)
    (hbig1 : 1 < I.mat .f 1 1 ∨ 1 < I.mat .t 1 1)
    (ct : 0 < I.mat .t 2 2)
    (c0 : I.mat .d0 2 2 = 0) (c1 : I.mat .d1 2 2 = 0) (c2 : I.mat .d2 2 2 = 0)
    (hbig : 1 < I.mat .f 2 2 ∨ 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 :=
  dim3_dead1_kindC_second I hT h00 hw
    (state1_kindC_dead I hT h00 hw 1 rfl (by decide) ct1 c01 c11 c21 hbig1) ct c0 c1 c2 hbig

end LogicUnity.Lanes.OpusC7

#print axioms LogicUnity.Lanes.OpusC7.dim3_entryClean2_of_dead1
#print axioms LogicUnity.Lanes.OpusC7.dim3_dead1_kindA_second
#print axioms LogicUnity.Lanes.OpusC7.dim3_dead1_kindC_second
#print axioms LogicUnity.Lanes.OpusC7.dim3_bigA1_kindA_second
#print axioms LogicUnity.Lanes.OpusC7.dim3_bigA1_kindC_second
#print axioms LogicUnity.Lanes.OpusC7.dim3_bigC1_kindA_second
#print axioms LogicUnity.Lanes.OpusC7.dim3_bigC1_kindC_second
