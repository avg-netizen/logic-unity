import LogicUnity.Lanes.OpusC5.EdgeNorm

/-!
# LogicUnity.Lanes.OpusC5.Companion

**A kind-(B) companion directly after a kind-(A) state cannot be entered from it.**

* `adj_mul` — for adjacent states `i < m` (`m = i + 1`) the `(i, m)` entry of a product of two
  letters is clean in every upper triangular interpretation: `x_ii y_im + x_im y_mm`.
* `kindA_kindB_no_edge` — if `i` is of kind (A) with `2_i > 0` and `m = i + 1` has
  `f_m > 0`, `1_m = 2_m = 0` (every kind-(B) and every kind-(C) state), weak orientation forces `σ(i, m) = 0` for every digit
  and binary letter `σ`.
* `kindA_exit_dead'` — the exit-side theorem with the weaker side condition: every state
  strictly between `i` and `last` is either not co-reachable or not directly enterable from `i`.
* `dim3_kindA_kindB` — dimension 3: state 1 of kind (A) with `t_1 ≤ 1 < 2_1` and a state 2
  with `f_2 > 0`, `1_2 = 2_2 = 0` (kind (B) or kind (C); live or not): state 1 is not co-reachable after `normMarkers`.
-/

namespace LogicUnity.Lanes.OpusC5

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC3

variable {d : ℕ}

theorem adj_mul (J : MatrixInterp d) (hT : J.IsUpperTriangular) (i m : Fin (d + 1))
    (hm : m.val = i.val + 1) (x y : Sym) :
    (J.mat x * J.mat y) i m = J.mat x i i * J.mat y i m + J.mat x i m * J.mat y m m := by
  have him : i ≠ m := fun h => by rw [h] at hm; omega
  rw [Matrix.mul_apply, Fintype.sum_eq_add i m him]
  intro k ⟨hki, hkm⟩
  rcases lt_or_gt_of_ne hki with h | h
  · rw [hT x i k h, zero_mul]
  · have : m < k := by
      rw [Fin.lt_def] at h ⊢
      have : k.val ≠ m.val := fun e => hkm (Fin.ext e)
      omega
    rw [hT y k m this, mul_zero]

set_option maxHeartbeats 1000000 in
/-- **No direct edge from a kind-(A) state into a kind-(B) state just after it.** -/
theorem kindA_kindB_no_edge (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (i m : Fin (d + 1)) (hm : m.val = i.val + 1)
    (kf : J.mat .f i i = 0) (k0 : J.mat .d0 i i = 0) (k1 : J.mat .d1 i i = 0)
    (hz : 0 < J.mat .d2 i i)
    (bf : 0 < J.mat .f m m) (b1 : J.mat .d1 m m = 0)
    (b2 : J.mat .d2 m m = 0) :
    J.mat .d0 i m = 0 ∧ J.mat .d1 i m = 0 ∧ J.mat .d2 i m = 0 ∧ J.mat .f i m = 0 ∧
      J.mat .t i m = 0 := by
  have am := adj_mul J hT i m hm
  have x1 := hw .f0 i m
  have x3 := hw .f2 i m
  have x5 := hw .t1 i m
  have x6 := hw .t2 i m
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, am] at x1 x3 x5 x6
  simp only [kf, k0, k1, b1, b2, zero_mul, mul_zero, zero_add, add_zero] at x1 x3 x5 x6
  have n0 := J.nonneg .d0 i m
  have n1 := J.nonneg .d1 i m
  have n2 := J.nonneg .d2 i m
  have nf := J.nonneg .f i m
  have nt := J.nonneg .t i m
  have nz := J.nonneg .d0 m m
  have nti := J.nonneg .t i i
  have e1 : J.mat .d1 i m = 0 := by nlinarith
  rw [e1, mul_zero] at x5
  have e2 : J.mat .d2 i m = 0 := by nlinarith
  rw [e2, zero_mul] at x6
  have ef : J.mat .f i m = 0 := by nlinarith
  have et : J.mat .t i m = 0 := by nlinarith
  rw [ef, zero_mul] at x1
  have e0 : J.mat .d0 i m = 0 := by nlinarith
  exact ⟨e0, e1, e2, ef, et⟩

/-- Side condition at the states between `i` and `last`. -/
def ExitClean (J : MatrixInterp d) (i : Fin (d + 1)) : Prop :=
  ∀ m : Fin (d + 1), i < m → m < Fin.last d → (∀ σ, J.mat σ i m = 0) ∨ ¬ CoReach J m

theorem exit_mul' (J : MatrixInterp d) (hT : J.IsUpperTriangular) (i : Fin (d + 1))
    (hil : i ≠ Fin.last d) (hmid : ExitClean J i) (x y : Sym) :
    (J.mat x * J.mat y) i (Fin.last d) =
      J.mat x i i * J.mat y i (Fin.last d) + J.mat x i (Fin.last d) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add i (Fin.last d) hil]
  · rw [J.bottom_row, if_pos rfl, mul_one]
  intro m ⟨hmi, hml⟩
  rcases lt_or_gt_of_ne hmi with h | h
  · rw [hT x i m h, zero_mul]
  · rcases hmid m h (lt_of_le_of_ne (Fin.le_last m) hml) with hz | hm
    · rw [hz x, zero_mul]
    · have := eval_eq_zero_of_coReach J hm (coReach_last J) [y]
      rw [eval_single] at this
      rw [this, mul_zero]

theorem coReach_letter' (J : MatrixInterp d) (hT : J.IsUpperTriangular) (i : Fin (d + 1))
    (hil : i ≠ Fin.last d) (hmid : ExitClean J i) (h : CoReach J i) :
    ∃ σ, 0 < J.mat σ i (Fin.last d) := by
  by_contra hc
  push Not at hc
  have hz : ∀ σ, J.mat σ i (Fin.last d) = 0 := fun σ => le_antisymm (hc σ) (J.nonneg _ _ _)
  have key : ∀ w, J.eval w i (Fin.last d) = 0 := by
    intro w
    induction w with
    | nil => simp [MatrixInterp.eval, hil]
    | cons σ w ih =>
      simp only [MatrixInterp.eval, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k = i
      · subst hki; rw [ih, mul_zero]
      by_cases hkl : k = Fin.last d
      · subst hkl; rw [hz, zero_mul]
      rcases lt_or_gt_of_ne hki with h' | h'
      · rw [hT σ i k h', zero_mul]
      · rcases hmid k h' (lt_of_le_of_ne (Fin.le_last k) hkl) with hz' | hm
        · rw [hz' σ, zero_mul]
        · rw [eval_eq_zero_of_coReach J hm (coReach_last J) w, mul_zero]
  obtain ⟨w, hw⟩ := h
  rw [key w] at hw
  exact lt_irrefl _ hw

set_option maxHeartbeats 1000000 in
/-- **Kind (A), exit side, weak side condition.** -/
theorem kindA_exit_dead' (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (i : Fin (d + 1)) (hil : i ≠ Fin.last d)
    (hmid : ExitClean J i)
    (zL : J.mat .lmark i (Fin.last d) = 0)
    (kf : J.mat .f i i = 0) (k0 : J.mat .d0 i i = 0) (k1 : J.mat .d1 i i = 0)
    (het : J.mat .t i i ≤ 1) (hz : 1 < J.mat .d2 i i) :
    ¬ CoReach J i := by
  intro hc
  have hco : 0 < J.mat .d0 i (Fin.last d) + J.mat .d1 i (Fin.last d) +
      J.mat .d2 i (Fin.last d) + J.mat .f i (Fin.last d) + J.mat .t i (Fin.last d) +
      J.mat .rmark i (Fin.last d) := by
    obtain ⟨σ, hσ⟩ := coReach_letter' J hT i hil hmid hc
    have n0 := J.nonneg .d0 i (Fin.last d)
    have n1 := J.nonneg .d1 i (Fin.last d)
    have n2 := J.nonneg .d2 i (Fin.last d)
    have nf := J.nonneg .f i (Fin.last d)
    have nt := J.nonneg .t i (Fin.last d)
    have nr := J.nonneg .rmark i (Fin.last d)
    cases σ
    case lmark => rw [zL] at hσ; exact absurd hσ (lt_irrefl _)
    all_goals linarith
  have xm := exit_mul' J hT i hil hmid
  have x1 := hw .f1 i (Fin.last d)
  have x3 := hw .f2 i (Fin.last d)
  have x5 := hw .t1 i (Fin.last d)
  have x6 := hw .t2 i (Fin.last d)
  have xr := hw .fR i (Fin.last d)
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, xm] at x1 x3 x5 x6 xr
  simp only [kf, k0, k1, zero_mul, zero_add] at x1 x3 x5 x6 xr
  exact kindA_exit_core (J.mat .d0 i (Fin.last d)) (J.mat .d1 i (Fin.last d))
    (J.mat .d2 i (Fin.last d)) (J.mat .f i (Fin.last d)) (J.mat .t i (Fin.last d))
    (J.mat .rmark i (Fin.last d)) (J.mat .t i i) (J.mat .d2 i i)
    (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _)
    (J.nonneg _ _ _) (J.nonneg _ _ _) het hz
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hco

/-- **Dimension 3: state 1 of kind (A) with `t_1 ≤ 1 < 2_1` followed by a kind-(B) state 2 is
not co-reachable** (whether or not state 2 is live). -/
theorem dim3_kindA_kindB (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients)
    (kf : I.mat .f 1 1 = 0) (k0 : I.mat .d0 1 1 = 0) (k1 : I.mat .d1 1 1 = 0)
    (het : I.mat .t 1 1 ≤ 1) (hz : 1 < I.mat .d2 1 1)
    (bf : 0 < I.mat .f 2 2) (b1 : I.mat .d1 2 2 = 0)
    (b2 : I.mat .d2 2 2 = 0) :
    ¬ CoReach (normMarkers I) 1 := by
  set J := normMarkers I with hJ
  have hTJ := normMarkers_triangular I hT
  have hwJ := normMarkers_weak I hw
  have ndJ : ∀ σ : Sym, σ ≠ .lmark ∧ σ ≠ .rmark → ∀ a b, J.mat σ a b = I.mat σ a b :=
    fun σ hσ a b => nd I σ hσ a b
  have hz' : 0 < J.mat .d2 1 1 := by rw [ndJ .d2 (by decide)]; linarith
  obtain ⟨e0, e1, e2, ef, et⟩ := kindA_kindB_no_edge J hTJ hwJ 1 2 rfl
    (by rw [ndJ .f (by decide)]; exact kf) (by rw [ndJ .d0 (by decide)]; exact k0)
    (by rw [ndJ .d1 (by decide)]; exact k1) hz'
    (by rw [ndJ .f (by decide)]; exact bf)
    (by rw [ndJ .d1 (by decide)]; exact b1) (by rw [ndJ .d2 (by decide)]; exact b2)
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h1l : (1 : Fin 4) ≠ Fin.last 3 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  apply kindA_exit_dead' J hTJ hwJ 1 h1l
  · intro m h1 h2
    have hm2 : m = 2 := by
      rw [Fin.lt_def] at h1 h2
      simp at h1 h2
      ext; simp; omega
    subst hm2
    left
    intro σ
    cases σ
    · exact e0
    · exact e1
    · exact e2
    · exact ef
    · exact et
    · exact norm_lmark_row I 1 h10 h1l 2
    · exact norm_rmark_col I 2 h20 h2l 1
  · exact norm_lmark_row I 1 h10 h1l _
  · rw [ndJ .f (by decide)]; exact kf
  · rw [ndJ .d0 (by decide)]; exact k0
  · rw [ndJ .d1 (by decide)]; exact k1
  · rw [ndJ .t (by decide)]; exact het
  · rw [ndJ .d2 (by decide)]; exact hz

end LogicUnity.Lanes.OpusC5

#print axioms LogicUnity.Lanes.OpusC5.kindA_kindB_no_edge
#print axioms LogicUnity.Lanes.OpusC5.kindA_exit_dead'
#print axioms LogicUnity.Lanes.OpusC5.dim3_kindA_kindB
