import LogicUnity.Lanes.OpusC10.DigitEntry
import LogicUnity.Lanes.OpusC7.NoEdge

/-!
# LogicUnity.Lanes.OpusC10.Path

Dimension 3, state 2. Once every first-row entry `σ(0, 2)` vanishes (`DigitEntry`), state 2 is
reachable only along `0 ⇝ 1 → 2`, i.e. through a word `u` with `u(0,1) > 0` followed by a letter
with a positive `(1,2)` entry. With the digit edges `0(1,2) = 1(1,2) = 2(1,2) = 0` (and the
normalized markers) that letter is `f` or `t`.

* `reach2_via1` — all `σ(0,2) = 0` and `u(0,1)·σ(1,2) = 0` for all words `u` and letters `σ`
  ⇒ state 2 unreachable.
* `dim3_kindC_second_digit`, `dim3_kindA_second_digit` — kind (C) with `max(f_2,t_2) > 1`
  (resp. kind (A) with `t_2 > 1`) at state 2, digit edges `(1,2)` zero, and the single residual
  hypothesis `hpath : ∀ u, eval u (0,1) · f(1,2) = 0 ∧ eval u (0,1) · t(1,2) = 0`
  ⇒ state 2 unreachable. No hypothesis at all on the kind of state 1.
-/

namespace LogicUnity.Lanes.OpusC10

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC3 LogicUnity.Lanes.OpusC5

theorem reach2_via1 (J : MatrixInterp 3) (hT : J.IsUpperTriangular)
    (hz : ∀ σ, J.mat σ 0 2 = 0) (hp : ∀ u σ, J.eval u 0 1 * J.mat σ 1 2 = 0) :
    ¬ Reach J 2 := by
  have key : ∀ w, J.eval w 0 2 = 0 := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp [MatrixInterp.eval, Matrix.one_apply]
    | append_singleton u σ ih =>
      rw [J.eval_append, eval_single, Matrix.mul_apply, Fin.sum_univ_four]
      have h3 : J.mat σ 3 2 = 0 := hT σ 3 2 (by decide)
      rw [hz σ, hp u σ, ih, h3]
      ring
  rintro ⟨w, hw⟩
  rw [key w] at hw
  exact lt_irrefl _ hw

theorem digitClean2 (J : MatrixInterp 3)
    (p0 : J.mat .d0 1 2 = 0) (p1 : J.mat .d1 1 2 = 0) (p2 : J.mat .d2 1 2 = 0) :
    DigitClean J 2 := by
  intro m h1 h2
  have : m = 1 := by
    rw [Fin.lt_def] at h1 h2
    simp at h1 h2
    ext; simp; omega
  subst this
  exact Or.inl ⟨p0, p1, p2⟩

theorem path_all (I : MatrixInterp 3)
    (p0 : I.mat .d0 1 2 = 0) (p1 : I.mat .d1 1 2 = 0) (p2 : I.mat .d2 1 2 = 0)
    (hpath : ∀ u, (normMarkers I).eval u 0 1 * I.mat .f 1 2 = 0 ∧
      (normMarkers I).eval u 0 1 * I.mat .t 1 2 = 0) :
    ∀ u σ, (normMarkers I).eval u 0 1 * (normMarkers I).mat σ 1 2 = 0 := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h1l : (1 : Fin 4) ≠ Fin.last 3 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  intro u σ
  cases σ
  · rw [nd I .d0 (by decide), p0, mul_zero]
  · rw [nd I .d1 (by decide), p1, mul_zero]
  · rw [nd I .d2 (by decide), p2, mul_zero]
  · rw [nd I .f (by decide)]; exact (hpath u).1
  · rw [nd I .t (by decide)]; exact (hpath u).2
  · rw [norm_lmark_row I 1 h10 h1l 2, mul_zero]
  · rw [norm_rmark_col I 2 h20 h2l 1, mul_zero]

/-- **Dimension 3, kind (C) at state 2 with `max(f_2,t_2) > 1`, digit edges `(1,2)` zero:
unreachable as soon as no reachable row meets a letter edge `f(1,2)`, `t(1,2)`.** -/
theorem dim3_kindC_second_digit (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (ct : 0 < I.mat .t 2 2)
    (c0 : I.mat .d0 2 2 = 0) (c1 : I.mat .d1 2 2 = 0) (c2 : I.mat .d2 2 2 = 0)
    (hbig : 1 < I.mat .f 2 2 ∨ 1 < I.mat .t 2 2)
    (p0 : I.mat .d0 1 2 = 0) (p1 : I.mat .d1 1 2 = 0) (p2 : I.mat .d2 1 2 = 0)
    (hpath : ∀ u, (normMarkers I).eval u 0 1 * I.mat .f 1 2 = 0 ∧
      (normMarkers I).eval u 0 1 * I.mat .t 1 2 = 0) :
    ¬ Reach (normMarkers I) 2 := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  have hTJ := normMarkers_triangular I hT
  apply reach2_via1 _ hTJ _ (path_all I p0 p1 p2 hpath)
  refine kindC_entry_zero (normMarkers I) hTJ (normMarkers_first I h00) (normMarkers_weak I hw)
    2 h20 ?_ (norm_rmark_col I 2 h20 h2l 0) ?_ ?_ ?_ ?_ ?_
  · apply digitClean2
    · rw [nd I .d0 (by decide)]; exact p0
    · rw [nd I .d1 (by decide)]; exact p1
    · rw [nd I .d2 (by decide)]; exact p2
  · rw [nd I .t (by decide)]; exact ct
  · rw [nd I .d0 (by decide)]; exact c0
  · rw [nd I .d1 (by decide)]; exact c1
  · rw [nd I .d2 (by decide)]; exact c2
  · rw [nd I .f (by decide), nd I .t (by decide)]; exact hbig

/-- **Dimension 3, kind (A) at state 2 with `t_2 > 1`, digit edges `(1,2)` zero:
unreachable as soon as no reachable row meets a letter edge `f(1,2)`, `t(1,2)`.** -/
theorem dim3_kindA_second_digit (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (het : 1 < I.mat .t 2 2)
    (p0 : I.mat .d0 1 2 = 0) (p1 : I.mat .d1 1 2 = 0) (p2 : I.mat .d2 1 2 = 0)
    (hpath : ∀ u, (normMarkers I).eval u 0 1 * I.mat .f 1 2 = 0 ∧
      (normMarkers I).eval u 0 1 * I.mat .t 1 2 = 0) :
    ¬ Reach (normMarkers I) 2 := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  have hTJ := normMarkers_triangular I hT
  apply reach2_via1 _ hTJ _ (path_all I p0 p1 p2 hpath)
  refine kindA_entry_zero (normMarkers I) hTJ (normMarkers_first I h00) (normMarkers_weak I hw)
    2 h20 ?_ (norm_rmark_col I 2 h20 h2l 0) ?_ ?_ ?_ ?_
  · apply digitClean2
    · rw [nd I .d0 (by decide)]; exact p0
    · rw [nd I .d1 (by decide)]; exact p1
    · rw [nd I .d2 (by decide)]; exact p2
  · rw [nd I .f (by decide)]; exact af
  · rw [nd I .d0 (by decide)]; exact a0
  · rw [nd I .d1 (by decide)]; exact a1
  · rw [nd I .t (by decide)]; exact het

end LogicUnity.Lanes.OpusC10

#print axioms LogicUnity.Lanes.OpusC10.reach2_via1
#print axioms LogicUnity.Lanes.OpusC10.path_all
#print axioms LogicUnity.Lanes.OpusC10.dim3_kindC_second_digit
#print axioms LogicUnity.Lanes.OpusC10.dim3_kindA_second_digit
