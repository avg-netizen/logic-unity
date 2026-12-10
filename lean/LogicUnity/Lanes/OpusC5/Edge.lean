import LogicUnity.Lanes.OpusC3.Restrict
import LogicUnity.TrackC.ProofsAlternation

/-!
# LogicUnity.Lanes.OpusC5.Edge

**Kinds (A) and (C) at the edge states, with any companion.**

In an upper triangular interpretation, the entries `(0, i)` of a product carry cross terms only
through states strictly between `0` and `i`, and the entries `(i, last)` only through states
strictly between `i` and `last`. If those states are not reachable (resp. not co-reachable),
the entries are *clean*: they obey the dimension-2 formulas. This holds whatever the other
states do — in particular with a live companion on the other side. In dimension 3 this is
state 1 (entry side, companion 2) and state 2 (exit side, companion 1); in every dimension it
is state 1 and state `last - 1`.

* `entry_mul`, `exit_mul` — the clean product formulas.
* `reach_letter`, `coReach_letter` — reachability through one letter.
* `kindC_entry_dead` — kind (C) at `i` with `f_i > 1` or `t_i > 1`, nothing reachable strictly
  between `0` and `i`: `i` is not reachable.
* `kindA_entry_dead` — kind (A) at `i` with `t_i > 1`, same hypothesis: not reachable.
* `kindA_exit_dead` — kind (A) at `i` with `t_i ≤ 1 < 2_i`, nothing co-reachable strictly
  between `i` and `last`: `i` is not co-reachable.
-/

namespace LogicUnity.Lanes.OpusC5

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC3

variable {d : ℕ}

/-- Clean `(0, i)` entries of a product of two letters. -/
theorem entry_mul (J : MatrixInterp d) (hT : J.IsUpperTriangular) (i : Fin (d + 1))
    (hi0 : i ≠ 0) (hmid : ∀ m : Fin (d + 1), 0 < m → m < i → ¬ Reach J m) (x y : Sym) :
    (J.mat x * J.mat y) 0 i = J.mat x 0 0 * J.mat y 0 i + J.mat x 0 i * J.mat y i i := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add 0 i (Ne.symm hi0)]
  intro m ⟨hm0, hmi⟩
  rcases lt_or_gt_of_ne hmi with h | h
  · rw [mat_eq_zero_of_reach J (reach_zero J) (hmid m (Fin.pos_iff_ne_zero.mpr hm0) h) x,
      zero_mul]
  · rw [hT y m i h, mul_zero]

/-- Clean `(i, last)` entries of a product of two letters. -/
theorem exit_mul (J : MatrixInterp d) (hT : J.IsUpperTriangular) (i : Fin (d + 1))
    (hil : i ≠ Fin.last d)
    (hmid : ∀ m : Fin (d + 1), i < m → m < Fin.last d → ¬ CoReach J m) (x y : Sym) :
    (J.mat x * J.mat y) i (Fin.last d) =
      J.mat x i i * J.mat y i (Fin.last d) + J.mat x i (Fin.last d) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add i (Fin.last d) hil]
  · rw [J.bottom_row, if_pos rfl, mul_one]
  intro m ⟨hmi, hml⟩
  rcases lt_or_gt_of_ne hmi with h | h
  · rw [hT x i m h, zero_mul]
  · have hm := hmid m h (lt_of_le_of_ne (Fin.le_last m) hml)
    have := eval_eq_zero_of_coReach J hm (coReach_last J) [y]
    rw [eval_single] at this
    rw [this, mul_zero]

/-- Reaching `i` needs a letter with a positive `(0, i)` entry. -/
theorem reach_letter (J : MatrixInterp d) (hT : J.IsUpperTriangular) (i : Fin (d + 1))
    (hi0 : i ≠ 0) (hmid : ∀ m : Fin (d + 1), 0 < m → m < i → ¬ Reach J m) (h : Reach J i) :
    ∃ σ, 0 < J.mat σ 0 i := by
  by_contra hc
  push_neg at hc
  have hz : ∀ σ, J.mat σ 0 i = 0 := fun σ => le_antisymm (hc σ) (J.nonneg _ _ _)
  have key : ∀ w, J.eval w 0 i = 0 := by
    intro w
    induction w with
    | nil => simp [MatrixInterp.eval, Matrix.one_apply, Ne.symm hi0]
    | cons σ w ih =>
      simp only [MatrixInterp.eval, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk0 : k = 0
      · subst hk0; rw [ih, mul_zero]
      by_cases hki : k = i
      · subst hki; rw [hz, zero_mul]
      rcases lt_or_gt_of_ne hki with h' | h'
      · rw [mat_eq_zero_of_reach J (reach_zero J) (hmid k (Fin.pos_iff_ne_zero.mpr hk0) h') σ,
          zero_mul]
      · rw [MatrixInterp.eval_upper J hT w k i h', mul_zero]
  obtain ⟨w, hw⟩ := h
  rw [key w] at hw
  exact lt_irrefl _ hw

/-- Co-reaching from `i` needs a letter with a positive `(i, last)` entry. -/
theorem coReach_letter (J : MatrixInterp d) (hT : J.IsUpperTriangular) (i : Fin (d + 1))
    (hil : i ≠ Fin.last d)
    (hmid : ∀ m : Fin (d + 1), i < m → m < Fin.last d → ¬ CoReach J m) (h : CoReach J i) :
    ∃ σ, 0 < J.mat σ i (Fin.last d) := by
  by_contra hc
  push_neg at hc
  have hz : ∀ σ, J.mat σ i (Fin.last d) = 0 := fun σ => le_antisymm (hc σ) (J.nonneg _ _ _)
  have key : ∀ w, J.eval w i (Fin.last d) = 0 := by
    intro w
    induction w with
    | nil => simp [MatrixInterp.eval, Matrix.one_apply, hil]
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
      · rw [eval_eq_zero_of_coReach J (hmid k h' (lt_of_le_of_ne (Fin.le_last k) hkl))
          (coReach_last J) w, mul_zero]
  obtain ⟨w, hw⟩ := h
  rw [key w] at hw
  exact lt_irrefl _ hw

/-! ### Real cores -/

/-- Kind (C), entry side: `max(f_i, t_i) > 1` empties every entry into `i`. -/
theorem kindC_entry_core (b0 b1 b2 bf bt B ef et A : ℝ)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hbf : 0 ≤ bf) (hbt : 0 ≤ bt) (hB : 0 ≤ B)
    (hef : 0 ≤ ef) (het : 0 < et) (hA : 0 < A) (hbig : 1 < ef ∨ 1 < et)
    (d1 : bf + b0 * ef ≤ b0) (d2 : bt + b0 * et ≤ b1) (d3 : bf + b1 * ef ≤ b2)
    (d4 : bt + b1 * et ≤ b0) (d5 : bf + b2 * ef ≤ b1) (d6 : bt + b2 * et ≤ b2)
    (l0a : A * bt + B * et ≤ A * b0)
    (hreach : 0 < b0 + b1 + b2 + bf + bt + B) : False := by
  have hall : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ bf = 0 ∧ bt = 0 := by
    rcases hbig with h | h
    · have e0 : b0 = 0 := by nlinarith
      subst e0
      have e1 : b1 = 0 := by nlinarith
      subst e1
      have e2 : b2 = 0 := by nlinarith
      subst e2
      refine ⟨rfl, rfl, rfl, by nlinarith, by nlinarith⟩
    · have e2 : b2 = 0 := by nlinarith
      subst e2
      have hbt0 : bt = 0 := by nlinarith
      subst hbt0
      have e0 : b0 = 0 := by nlinarith
      subst e0
      have e1 : b1 = 0 := by nlinarith
      subst e1
      refine ⟨rfl, rfl, rfl, by nlinarith, rfl⟩
  obtain ⟨e0, e1, e2, ef', et'⟩ := hall
  subst e0 e1 e2 ef' et'
  have : B = 0 := by nlinarith
  subst this
  linarith

/-- Kind (A), entry side: `t_i > 1` empties every entry into `i`. -/
theorem kindA_entry_core (b0 b1 b2 bf bt B et z A : ℝ)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hbf : 0 ≤ bf) (hbt : 0 ≤ bt) (hB : 0 ≤ B)
    (hz : 0 ≤ z) (het : 1 < et) (hA : 0 < A)
    (f0 : bf ≤ b0) (f1 : bt + b0 * et ≤ b1) (t0 : bt + b1 * et ≤ b0)
    (t2 : bt + b2 * et ≤ b2 + bt * z)
    (l0a : A * bt + B * et ≤ A * b0)
    (hreach : 0 < b0 + b1 + b2 + bf + bt + B) : False := by
  have e0 : b0 = 0 := by nlinarith
  subst e0
  have e1 : b1 = 0 := by nlinarith
  subst e1
  have e3 : bt = 0 := by nlinarith
  subst e3
  have e4 : bf = 0 := by linarith
  subst e4
  have e2 : b2 = 0 := by nlinarith
  subst e2
  have : B = 0 := by nlinarith
  subst this
  linarith

/-- Kind (A), exit side: `t_i ≤ 1 < 2_i` empties every exit from `i`. -/
theorem kindA_exit_core (g0 g1 g2 gf gt h et z : ℝ)
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hgf : 0 ≤ gf) (hgt : 0 ≤ gt) (hh : 0 ≤ h)
    (het0 : 0 ≤ et) (het : et ≤ 1) (hz : 1 < z)
    (t2 : z * gt + g2 ≤ et * g2 + gt) (t1 : z * gf + g2 ≤ et * g1 + gt)
    (f2 : g1 ≤ gf) (f1 : g0 ≤ gf) (fR : h ≤ gf)
    (hco : 0 < g0 + g1 + g2 + gf + gt + h) : False := by
  have e3 : gt = 0 := by nlinarith
  subst e3
  have e4 : gf = 0 := by nlinarith
  subst e4
  have e2 : g2 = 0 := by nlinarith
  subst e2
  linarith

/-! ### The interpretation-level statements -/

set_option maxHeartbeats 1000000 in
/-- **Kind (C) at an entry-clean state is unreachable when `f_i > 1` or `t_i > 1`.**
`J` stands for `normMarkers I` (only `▷(0, i) = 0` is used of the normalization). -/
theorem kindC_entry_dead (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ J.mat σ 0 0) (hw : J.WeaklyOrients) (i : Fin (d + 1)) (hi0 : i ≠ 0)
    (hmid : ∀ m : Fin (d + 1), 0 < m → m < i → ¬ Reach J m)
    (zR : J.mat .rmark 0 i = 0)
    (het : 0 < J.mat .t i i)
    (k0 : J.mat .d0 i i = 0) (k1 : J.mat .d1 i i = 0) (k2 : J.mat .d2 i i = 0)
    (hbig : 1 < J.mat .f i i ∨ 1 < J.mat .t i i) :
    ¬ Reach J i := by
  intro hr
  obtain ⟨af, at', a0, a1, a2⟩ := first_entries_one J (colZero_of_tri J hT) h00 hw
  have hA : 0 < J.mat .lmark 0 0 := lt_of_lt_of_le one_pos (h00 _)
  have hreach : 0 < J.mat .d0 0 i + J.mat .d1 0 i + J.mat .d2 0 i + J.mat .f 0 i +
      J.mat .t 0 i + J.mat .lmark 0 i := by
    obtain ⟨σ, hσ⟩ := reach_letter J hT i hi0 hmid hr
    have n0 := J.nonneg .d0 0 i
    have n1 := J.nonneg .d1 0 i
    have n2 := J.nonneg .d2 0 i
    have nf := J.nonneg .f 0 i
    have nt := J.nonneg .t 0 i
    have nl := J.nonneg .lmark 0 i
    cases σ
    case rmark => rw [zR] at hσ; exact absurd hσ (lt_irrefl _)
    all_goals linarith
  have em := entry_mul J hT i hi0 hmid
  have x1 := hw .f0 0 i
  have x2 := hw .f1 0 i
  have x3 := hw .f2 0 i
  have x4 := hw .t0 0 i
  have x5 := hw .t1 0 i
  have x6 := hw .t2 0 i
  have xl := hw .l0 0 i
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, em] at x1 x2 x3 x4 x5 x6 xl
  simp only [af, at', a0, a1, a2, k0, k1, k2, one_mul, mul_zero, add_zero] at x1 x2 x3 x4 x5 x6 xl
  exact kindC_entry_core (J.mat .d0 0 i) (J.mat .d1 0 i) (J.mat .d2 0 i) (J.mat .f 0 i)
    (J.mat .t 0 i) (J.mat .lmark 0 i) (J.mat .f i i) (J.mat .t i i) (J.mat .lmark 0 0)
    (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _)
    (J.nonneg _ _ _) (J.nonneg _ _ _) het hA hbig
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hreach

set_option maxHeartbeats 1000000 in
/-- **Kind (A) at an entry-clean state is unreachable when `t_i > 1`.** -/
theorem kindA_entry_dead (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ J.mat σ 0 0) (hw : J.WeaklyOrients) (i : Fin (d + 1)) (hi0 : i ≠ 0)
    (hmid : ∀ m : Fin (d + 1), 0 < m → m < i → ¬ Reach J m)
    (zR : J.mat .rmark 0 i = 0)
    (kf : J.mat .f i i = 0) (k0 : J.mat .d0 i i = 0) (k1 : J.mat .d1 i i = 0)
    (het : 1 < J.mat .t i i) :
    ¬ Reach J i := by
  intro hr
  obtain ⟨af, at', a0, a1, a2⟩ := first_entries_one J (colZero_of_tri J hT) h00 hw
  have hA : 0 < J.mat .lmark 0 0 := lt_of_lt_of_le one_pos (h00 _)
  have hreach : 0 < J.mat .d0 0 i + J.mat .d1 0 i + J.mat .d2 0 i + J.mat .f 0 i +
      J.mat .t 0 i + J.mat .lmark 0 i := by
    obtain ⟨σ, hσ⟩ := reach_letter J hT i hi0 hmid hr
    have n0 := J.nonneg .d0 0 i
    have n1 := J.nonneg .d1 0 i
    have n2 := J.nonneg .d2 0 i
    have nf := J.nonneg .f 0 i
    have nt := J.nonneg .t 0 i
    have nl := J.nonneg .lmark 0 i
    cases σ
    case rmark => rw [zR] at hσ; exact absurd hσ (lt_irrefl _)
    all_goals linarith
  have em := entry_mul J hT i hi0 hmid
  have x1 := hw .f0 0 i
  have x2 := hw .f1 0 i
  have x4 := hw .t0 0 i
  have x6 := hw .t2 0 i
  have xl := hw .l0 0 i
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, em] at x1 x2 x4 x6 xl
  simp only [af, at', a0, a1, a2, kf, k0, k1, one_mul, mul_zero, add_zero] at x1 x2 x4 x6 xl
  exact kindA_entry_core (J.mat .d0 0 i) (J.mat .d1 0 i) (J.mat .d2 0 i) (J.mat .f 0 i)
    (J.mat .t 0 i) (J.mat .lmark 0 i) (J.mat .t i i) (J.mat .d2 i i) (J.mat .lmark 0 0)
    (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _)
    (J.nonneg _ _ _) (J.nonneg _ _ _) het hA
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hreach

set_option maxHeartbeats 1000000 in
/-- **Kind (A) at an exit-clean state is not co-reachable when `t_i ≤ 1 < 2_i`.**
`J` stands for `normMarkers I` (only `◁(i, last) = 0` is used of the normalization). -/
theorem kindA_exit_dead (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (i : Fin (d + 1)) (hil : i ≠ Fin.last d)
    (hmid : ∀ m : Fin (d + 1), i < m → m < Fin.last d → ¬ CoReach J m)
    (zL : J.mat .lmark i (Fin.last d) = 0)
    (kf : J.mat .f i i = 0) (k0 : J.mat .d0 i i = 0) (k1 : J.mat .d1 i i = 0)
    (het : J.mat .t i i ≤ 1) (hz : 1 < J.mat .d2 i i) :
    ¬ CoReach J i := by
  intro hc
  have hco : 0 < J.mat .d0 i (Fin.last d) + J.mat .d1 i (Fin.last d) +
      J.mat .d2 i (Fin.last d) + J.mat .f i (Fin.last d) + J.mat .t i (Fin.last d) +
      J.mat .rmark i (Fin.last d) := by
    obtain ⟨σ, hσ⟩ := coReach_letter J hT i hil hmid hc
    have n0 := J.nonneg .d0 i (Fin.last d)
    have n1 := J.nonneg .d1 i (Fin.last d)
    have n2 := J.nonneg .d2 i (Fin.last d)
    have nf := J.nonneg .f i (Fin.last d)
    have nt := J.nonneg .t i (Fin.last d)
    have nr := J.nonneg .rmark i (Fin.last d)
    cases σ
    case lmark => rw [zL] at hσ; exact absurd hσ (lt_irrefl _)
    all_goals linarith
  have xm := exit_mul J hT i hil hmid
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

end LogicUnity.Lanes.OpusC5

#print axioms LogicUnity.Lanes.OpusC5.kindC_entry_dead
#print axioms LogicUnity.Lanes.OpusC5.kindA_entry_dead
#print axioms LogicUnity.Lanes.OpusC5.kindA_exit_dead
