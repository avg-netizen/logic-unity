import LogicUnity.Lanes.OpusC5.Edge

/-!
# LogicUnity.Lanes.OpusC5.EdgeNorm

The edge results of `Edge.lean` for `normMarkers I`, at state `1` (entry side) and at state
`d - 1` (exit side), in every dimension `d`, with no hypothesis on the other states (any
number of live companions).

* `state1_kindC_dead` — state 1 of kind (C) with `f_1 > 1` or `t_1 > 1` is not reachable.
* `state1_kindA_dead` — state 1 of kind (A) with `t_1 > 1` is not reachable.
* `penult_kindA_dead` — state `d - 1` of kind (A) with `t ≤ 1 < 2` is not co-reachable.
-/

namespace LogicUnity.Lanes.OpusC5

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC3

variable {d : ℕ}

theorem norm_rmark_col (I : MatrixInterp d) (i : Fin (d + 1)) (hi0 : i ≠ 0)
    (hil : i ≠ Fin.last d) (k : Fin (d + 1)) : (normMarkers I).mat .rmark k i = 0 := by
  have hk : ¬ Kept i := fun h => h.elim hi0 hil
  simp [normMarkers, normMat, hk]

theorem norm_lmark_row (I : MatrixInterp d) (i : Fin (d + 1)) (hi0 : i ≠ 0)
    (hil : i ≠ Fin.last d) (k : Fin (d + 1)) : (normMarkers I).mat .lmark i k = 0 := by
  have hk : ¬ Kept i := fun h => h.elim hi0 hil
  simp [normMarkers, normMat, hk]

theorem nd (I : MatrixInterp d) (σ : Sym) (hσ : σ ≠ .lmark ∧ σ ≠ .rmark) (a b : Fin (d + 1)) :
    (normMarkers I).mat σ a b = I.mat σ a b := by
  rw [normMarkers_digit I σ hσ]

/-- **State 1 of kind (C) with `f_1 > 1` or `t_1 > 1` is not reachable**, every dimension,
whatever the other states do. -/
theorem state1_kindC_dead (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) (i : Fin (d + 1)) (hi : i.val = 1)
    (hil : i ≠ Fin.last d)
    (het : 0 < I.mat .t i i)
    (k0 : I.mat .d0 i i = 0) (k1 : I.mat .d1 i i = 0) (k2 : I.mat .d2 i i = 0)
    (hbig : 1 < I.mat .f i i ∨ 1 < I.mat .t i i) :
    ¬ Reach (normMarkers I) i := by
  have hi0 : i ≠ 0 := fun h => by simp [h] at hi
  refine kindC_entry_dead (normMarkers I) (normMarkers_triangular I hT) (normMarkers_first I h00)
    (normMarkers_weak I hw) i hi0 ?_ (norm_rmark_col I i hi0 hil 0) ?_ ?_ ?_ ?_ ?_
  · intro m h1 h2
    exfalso
    rw [Fin.lt_def] at h1 h2
    simp at h1
    omega
  · rw [nd I .t (by decide)]; exact het
  · rw [nd I .d0 (by decide)]; exact k0
  · rw [nd I .d1 (by decide)]; exact k1
  · rw [nd I .d2 (by decide)]; exact k2
  · rw [nd I .f (by decide), nd I .t (by decide)]; exact hbig

/-- **State 1 of kind (A) with `t_1 > 1` is not reachable**, every dimension. -/
theorem state1_kindA_dead (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) (i : Fin (d + 1)) (hi : i.val = 1)
    (hil : i ≠ Fin.last d)
    (kf : I.mat .f i i = 0) (k0 : I.mat .d0 i i = 0) (k1 : I.mat .d1 i i = 0)
    (het : 1 < I.mat .t i i) :
    ¬ Reach (normMarkers I) i := by
  have hi0 : i ≠ 0 := fun h => by simp [h] at hi
  refine kindA_entry_dead (normMarkers I) (normMarkers_triangular I hT) (normMarkers_first I h00)
    (normMarkers_weak I hw) i hi0 ?_ (norm_rmark_col I i hi0 hil 0) ?_ ?_ ?_ ?_
  · intro m h1 h2
    exfalso
    rw [Fin.lt_def] at h1 h2
    simp at h1
    omega
  · rw [nd I .f (by decide)]; exact kf
  · rw [nd I .d0 (by decide)]; exact k0
  · rw [nd I .d1 (by decide)]; exact k1
  · rw [nd I .t (by decide)]; exact het

/-- **State `d - 1` of kind (A) with `t ≤ 1 < 2` is not co-reachable**, every dimension. -/
theorem penult_kindA_dead (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1)) (hi : i.val + 1 = d) (hi0 : i ≠ 0)
    (kf : I.mat .f i i = 0) (k0 : I.mat .d0 i i = 0) (k1 : I.mat .d1 i i = 0)
    (het : I.mat .t i i ≤ 1) (hz : 1 < I.mat .d2 i i) :
    ¬ CoReach (normMarkers I) i := by
  have hil : i ≠ Fin.last d := fun h => by
    rw [h, Fin.val_last] at hi; omega
  refine kindA_exit_dead (normMarkers I) (normMarkers_triangular I hT)
    (normMarkers_weak I hw) i hil ?_ (norm_lmark_row I i hi0 hil _) ?_ ?_ ?_ ?_ ?_
  · intro m h1 h2
    exfalso
    rw [Fin.lt_def] at h1 h2
    rw [Fin.val_last] at h2
    omega
  · rw [nd I .f (by decide)]; exact kf
  · rw [nd I .d0 (by decide)]; exact k0
  · rw [nd I .d1 (by decide)]; exact k1
  · rw [nd I .t (by decide)]; exact het
  · rw [nd I .d2 (by decide)]; exact hz

end LogicUnity.Lanes.OpusC5

#print axioms LogicUnity.Lanes.OpusC5.state1_kindC_dead
#print axioms LogicUnity.Lanes.OpusC5.state1_kindA_dead
#print axioms LogicUnity.Lanes.OpusC5.penult_kindA_dead
