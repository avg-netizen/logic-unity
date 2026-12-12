import LogicUnity.Lanes.OpusC15.HPath
import LogicUnity.Lanes.OpusC5.EdgeNorm

/-!
# LogicUnity.Lanes.OpusC17.Cells

Remaining dimension-3 cells into a state 2 of kind (A).

* `second_kindA_of_dead1`, `second_kindC_of_dead1`: if state 1 is unreachable, state 2 of kind
  (A) with `t_2 > 1` (resp. kind (C) with `max(f_2,t_2) > 1`) is unreachable. No digit edge
  `1 → 2` is needed at all (DigitClean holds through the "unreachable" disjunct; here we use the
  older `kindA_entry_dead` which asks exactly that).
* `reach2_of_edge`: the converse obstruction. If state 1 is reachable and `2(1,2) > 0` then
  state 2 IS reachable. So for any cell where state 1 is reachable, `p2 = 0` is NECESSARY for
  `¬ Reach 2`; no entry argument at state 2 can avoid it.
* Cells: (A) → (A) with `t_1 > 1`; (A) → (A) with `t_1 < t_2`, `2_2 ≤ 2_1`;
  eq0 → (A) with `t_1 > 1` (any `2_2`).
-/

namespace LogicUnity.Lanes.OpusC17

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC5 LogicUnity.Lanes.OpusC10
  LogicUnity.Lanes.OpusC11 LogicUnity.Lanes.OpusC15

/-- **Dead state 1 ⇒ kind-(A) state 2 with `t_2 > 1` is unreachable**, no digit-edge hypothesis. -/
theorem second_kindA_of_dead1 (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (dead1 : ¬ Reach (normMarkers I) 1)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (het : 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  refine kindA_entry_dead (normMarkers I) (normMarkers_triangular I hT) (normMarkers_first I h00)
    (normMarkers_weak I hw) 2 h20 ?_ (norm_rmark_col I 2 h20 h2l 0) ?_ ?_ ?_ ?_
  · intro m h1 h2
    have : m = 1 := by
      rw [Fin.lt_def] at h1 h2
      ext; simp at h1 h2 ⊢; omega
    subst this; exact dead1
  · rw [nd I .f (by decide)]; exact af
  · rw [nd I .d0 (by decide)]; exact a0
  · rw [nd I .d1 (by decide)]; exact a1
  · rw [nd I .t (by decide)]; exact het

/-- **Dead state 1 ⇒ kind-(C) state 2 with `max(f_2,t_2) > 1` is unreachable.** -/
theorem second_kindC_of_dead1 (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (dead1 : ¬ Reach (normMarkers I) 1)
    (ct : 0 < I.mat .t 2 2)
    (c0 : I.mat .d0 2 2 = 0) (c1 : I.mat .d1 2 2 = 0) (c2 : I.mat .d2 2 2 = 0)
    (hbig : 1 < I.mat .f 2 2 ∨ 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  refine kindC_entry_dead (normMarkers I) (normMarkers_triangular I hT) (normMarkers_first I h00)
    (normMarkers_weak I hw) 2 h20 ?_ (norm_rmark_col I 2 h20 h2l 0) ?_ ?_ ?_ ?_ ?_
  · intro m h1 h2
    have : m = 1 := by
      rw [Fin.lt_def] at h1 h2
      ext; simp at h1 h2 ⊢; omega
    subst this; exact dead1
  · rw [nd I .t (by decide)]; exact ct
  · rw [nd I .d0 (by decide)]; exact c0
  · rw [nd I .d1 (by decide)]; exact c1
  · rw [nd I .d2 (by decide)]; exact c2
  · rw [nd I .f (by decide), nd I .t (by decide)]; exact hbig

/-- **The obstruction is real**: a reachable state 1 with `2(1,2) > 0` makes state 2 reachable.
Hence `p2 = 0` (or a dead state 1) is necessary for every `¬ Reach 2` cell. -/
theorem reach2_of_edge (I : MatrixInterp 3) (h1 : Reach (normMarkers I) 1)
    (hp : 0 < I.mat .d2 1 2) : Reach (normMarkers I) 2 :=
  reach_step (normMarkers I) h1 [.d2] (by rw [eval_single, nd I .d2 (by decide)]; exact hp)

/-- **Cell (A) → (A), `t_1 > 1`**: state 1 is dead (`state1_kindA_dead`), so state 2 of kind (A)
with `t_2 > 1` is unreachable. No hypothesis on `2(1,2)`. -/
theorem dim3_cell_A_A_t1big (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (kf : I.mat .f 1 1 = 0) (k0 : I.mat .d0 1 1 = 0) (k1 : I.mat .d1 1 1 = 0)
    (ht1 : 1 < I.mat .t 1 1)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (het : 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 :=
  second_kindA_of_dead1 I hT h00 hw
    (state1_kindA_dead I hT h00 hw 1 rfl (by decide) kf k0 k1 ht1) af a0 a1 het

/-- **Cell (A) → (A), `t_1 < t_2`, `2_2 ≤ 2_1`, `t_2 > 1`**: the pinned inequality forces
`2(1,2) = 0`. (Non-strict version of `OpusC7.kindA_kindA_no_edge` in the `2` slot.) -/
theorem dim3_cell_A_A_le (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (kf : I.mat .f 1 1 = 0) (k0 : I.mat .d0 1 1 = 0) (k1 : I.mat .d1 1 1 = 0)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (htt : I.mat .t 1 1 < I.mat .t 2 2) (hzz : I.mat .d2 2 2 ≤ I.mat .d2 1 1)
    (het : 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  obtain ⟨_, _, _, h⟩ := LogicUnity.Lanes.OpusC7.kindA_kindA_digits I hT hw 1 2 rfl
    kf k0 k1 af a0 a1 (by linarith)
  have n2 := I.nonneg .d2 1 2
  have npt := I.nonneg .t 1 2
  have hl : 0 ≤ (I.mat .d2 1 1 - I.mat .d2 2 2) * I.mat .t 1 2 :=
    mul_nonneg (by linarith) npt
  have p2 : I.mat .d2 1 2 = 0 := by
    have hpos : 0 < I.mat .t 2 2 - I.mat .t 1 1 := by linarith
    nlinarith
  exact dim3_cell_A_A I hT h00 hw kf k0 k1 af a0 a1 het p2

/-- **Cell equal diagonal (`f_1 = t_1`, `ζ = 0`) → (A), `t_1 > 1`, ANY `2_2`**: state 1 is kind
(C) with `max > 1`, hence dead (`state1_kindC_dead`). -/
theorem dim3_cell_eq0_A_t1big (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (z0 : I.mat .d0 1 1 = 0) (z1 : I.mat .d1 1 1 = 0) (z2 : I.mat .d2 1 1 = 0)
    (ht1 : 1 < I.mat .t 1 1)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (het : 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 :=
  second_kindA_of_dead1 I hT h00 hw
    (state1_kindC_dead I hT h00 hw 1 rfl (by decide) (by linarith) z0 z1 z2 (Or.inr ht1))
    af a0 a1 het

end LogicUnity.Lanes.OpusC17

#print axioms LogicUnity.Lanes.OpusC17.second_kindA_of_dead1
#print axioms LogicUnity.Lanes.OpusC17.second_kindC_of_dead1
#print axioms LogicUnity.Lanes.OpusC17.reach2_of_edge
#print axioms LogicUnity.Lanes.OpusC17.dim3_cell_A_A_t1big
#print axioms LogicUnity.Lanes.OpusC17.dim3_cell_A_A_le
#print axioms LogicUnity.Lanes.OpusC17.dim3_cell_eq0_A_t1big
