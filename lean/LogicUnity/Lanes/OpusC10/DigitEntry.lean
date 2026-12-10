import LogicUnity.Lanes.OpusC5.EntryClean

/-!
# LogicUnity.Lanes.OpusC10.DigitEntry

The entry-side inequalities at `(0, i)` need only the DIGIT edges into `i`.

* `DigitClean J i` — every state `m` strictly between `0` and `i` is unreachable or has
  `0(m,i) = 1(m,i) = 2(m,i) = 0` (the letter edges `f(m,i)`, `t(m,i)` are free).
* `entry_ge` — `(XY)(0,i) ≥ X(0,0) Y(0,i) + X(0,i) Y(i,i)` always (nonnegativity).
* `entry_mul_digit` — equality when `Y` is a digit and `i` is digit-clean.
* `kindC_entry_zero`, `kindA_entry_zero` — under `DigitClean`, kind (C) with `max(f_i,t_i) > 1`
  (resp. kind (A) with `t_i > 1`) forces EVERY first-row entry `σ(0, i)` to vanish.

What is not proved here: that `i` is unreachable. With all `σ(0,i) = 0`, `i` can still be
reached only through a reachable middle state `m` by a letter edge `f(m,i)` or `t(m,i)`.
-/

namespace LogicUnity.Lanes.OpusC10

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC3 LogicUnity.Lanes.OpusC5

variable {d : ℕ}

def DigitClean (J : MatrixInterp d) (i : Fin (d + 1)) : Prop :=
  ∀ m : Fin (d + 1), 0 < m → m < i →
    (J.mat .d0 m i = 0 ∧ J.mat .d1 m i = 0 ∧ J.mat .d2 m i = 0) ∨ ¬ Reach J m

theorem entry_ge (J : MatrixInterp d) (i : Fin (d + 1)) (hi0 : i ≠ 0) (x y : Sym) :
    J.mat x 0 0 * J.mat y 0 i + J.mat x 0 i * J.mat y i i ≤ (J.mat x * J.mat y) 0 i := by
  rw [Matrix.mul_apply, ← Finset.sum_pair (f := fun k => J.mat x 0 k * J.mat y k i)
    (Ne.symm hi0)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun k _ _ => mul_nonneg (J.nonneg _ _ _) (J.nonneg _ _ _))

theorem entry_mul_digit (J : MatrixInterp d) (hT : J.IsUpperTriangular) (i : Fin (d + 1))
    (hi0 : i ≠ 0) (hmid : DigitClean J i) (x y : Sym)
    (hy : y = .d0 ∨ y = .d1 ∨ y = .d2) :
    (J.mat x * J.mat y) 0 i = J.mat x 0 0 * J.mat y 0 i + J.mat x 0 i * J.mat y i i := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add 0 i (Ne.symm hi0)]
  intro m ⟨hm0, hmi⟩
  rcases lt_or_gt_of_ne hmi with h | h
  · rcases hmid m (Fin.pos_iff_ne_zero.mpr hm0) h with ⟨z0, z1, z2⟩ | hm
    · rcases hy with rfl | rfl | rfl
      · rw [z0, mul_zero]
      · rw [z1, mul_zero]
      · rw [z2, mul_zero]
    · rw [mat_eq_zero_of_reach J (reach_zero J) hm x, zero_mul]
  · rw [hT y m i h, mul_zero]

/-- The weak-orientation inequality of a rule `σ y → u v` at entry `(0, i)` (two-letter rules). -/
theorem rule2 (J : MatrixInterp d) (hw : J.WeaklyOrients) (r : Rule) (a b c e : Sym)
    (hl : r.lhs = [a, b]) (hr : r.rhs = [c, e]) (i : Fin (d + 1)) :
    (J.mat c * J.mat e) 0 i ≤ (J.mat a * J.mat b) 0 i := by
  have := hw r 0 i
  rw [hl, hr] at this
  simpa [MatrixInterp.eval] using this

theorem sum_zero_all (J : MatrixInterp d) (i : Fin (d + 1))
    (zR : J.mat .rmark 0 i = 0)
    (h : ¬ 0 < J.mat .d0 0 i + J.mat .d1 0 i + J.mat .d2 0 i + J.mat .f 0 i +
      J.mat .t 0 i + J.mat .lmark 0 i) : ∀ σ, J.mat σ 0 i = 0 := by
  have n0 := J.nonneg .d0 0 i
  have n1 := J.nonneg .d1 0 i
  have n2 := J.nonneg .d2 0 i
  have nf := J.nonneg .f 0 i
  have nt := J.nonneg .t 0 i
  have nl := J.nonneg .lmark 0 i
  intro σ
  cases σ
  case rmark => exact zR
  all_goals linarith

set_option maxHeartbeats 1000000 in
/-- **Kind (C), digit-clean entry: `max(f_i, t_i) > 1` empties the whole first-row column `i`.** -/
theorem kindC_entry_zero (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ J.mat σ 0 0) (hw : J.WeaklyOrients) (i : Fin (d + 1)) (hi0 : i ≠ 0)
    (hmid : DigitClean J i)
    (zR : J.mat .rmark 0 i = 0)
    (het : 0 < J.mat .t i i)
    (k0 : J.mat .d0 i i = 0) (k1 : J.mat .d1 i i = 0) (k2 : J.mat .d2 i i = 0)
    (hbig : 1 < J.mat .f i i ∨ 1 < J.mat .t i i) :
    ∀ σ, J.mat σ 0 i = 0 := by
  apply sum_zero_all J i zR
  intro hreach
  obtain ⟨af, at', a0, a1, a2⟩ := first_entries_one J (colZero_of_tri J hT) h00 hw
  have hA : 0 < J.mat .lmark 0 0 := lt_of_lt_of_le one_pos (h00 _)
  have D0 : (.d0 : Sym) = .d0 ∨ (.d0 : Sym) = .d1 ∨ (.d0 : Sym) = .d2 := Or.inl rfl
  have D1 : (.d1 : Sym) = .d0 ∨ (.d1 : Sym) = .d1 ∨ (.d1 : Sym) = .d2 := Or.inr (Or.inl rfl)
  have D2 : (.d2 : Sym) = .d0 ∨ (.d2 : Sym) = .d1 ∨ (.d2 : Sym) = .d2 := Or.inr (Or.inr rfl)
  have x1 := rule2 J hw .f0 .f .d0 .d0 .f rfl rfl i
  have x2 := rule2 J hw .f1 .f .d1 .d0 .t rfl rfl i
  have x3 := rule2 J hw .f2 .f .d2 .d1 .f rfl rfl i
  have x4 := rule2 J hw .t0 .t .d0 .d1 .t rfl rfl i
  have x5 := rule2 J hw .t1 .t .d1 .d2 .f rfl rfl i
  have x6 := rule2 J hw .t2 .t .d2 .d2 .t rfl rfl i
  have xl := rule2 J hw .l0 .lmark .d0 .lmark .t rfl rfl i
  rw [entry_mul_digit J hT i hi0 hmid _ _ D0] at x1 x4 xl
  rw [entry_mul_digit J hT i hi0 hmid _ _ D1] at x2 x5
  rw [entry_mul_digit J hT i hi0 hmid _ _ D2] at x3 x6
  have y1 := entry_ge J i hi0 .d0 .f
  have y2 := entry_ge J i hi0 .d0 .t
  have y3 := entry_ge J i hi0 .d1 .f
  have y4 := entry_ge J i hi0 .d1 .t
  have y5 := entry_ge J i hi0 .d2 .f
  have y6 := entry_ge J i hi0 .d2 .t
  have yl := entry_ge J i hi0 .lmark .t
  simp only [af, at', k0, k1, k2, one_mul, mul_zero, add_zero] at x1 x2 x3 x4 x5 x6 xl
  simp only [a0, a1, a2, one_mul] at y1 y2 y3 y4 y5 y6
  exact kindC_entry_core (J.mat .d0 0 i) (J.mat .d1 0 i) (J.mat .d2 0 i) (J.mat .f 0 i)
    (J.mat .t 0 i) (J.mat .lmark 0 i) (J.mat .f i i) (J.mat .t i i) (J.mat .lmark 0 0)
    (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _)
    (J.nonneg _ _ _) (J.nonneg _ _ _) het hA hbig
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hreach

set_option maxHeartbeats 1000000 in
/-- **Kind (A), digit-clean entry: `t_i > 1` empties the whole first-row column `i`.** -/
theorem kindA_entry_zero (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ J.mat σ 0 0) (hw : J.WeaklyOrients) (i : Fin (d + 1)) (hi0 : i ≠ 0)
    (hmid : DigitClean J i)
    (zR : J.mat .rmark 0 i = 0)
    (kf : J.mat .f i i = 0) (k0 : J.mat .d0 i i = 0) (k1 : J.mat .d1 i i = 0)
    (het : 1 < J.mat .t i i) :
    ∀ σ, J.mat σ 0 i = 0 := by
  apply sum_zero_all J i zR
  intro hreach
  obtain ⟨af, at', a0, a1, a2⟩ := first_entries_one J (colZero_of_tri J hT) h00 hw
  have hA : 0 < J.mat .lmark 0 0 := lt_of_lt_of_le one_pos (h00 _)
  have D0 : (.d0 : Sym) = .d0 ∨ (.d0 : Sym) = .d1 ∨ (.d0 : Sym) = .d2 := Or.inl rfl
  have D1 : (.d1 : Sym) = .d0 ∨ (.d1 : Sym) = .d1 ∨ (.d1 : Sym) = .d2 := Or.inr (Or.inl rfl)
  have D2 : (.d2 : Sym) = .d0 ∨ (.d2 : Sym) = .d1 ∨ (.d2 : Sym) = .d2 := Or.inr (Or.inr rfl)
  have x1 := rule2 J hw .f0 .f .d0 .d0 .f rfl rfl i
  have x2 := rule2 J hw .f1 .f .d1 .d0 .t rfl rfl i
  have x4 := rule2 J hw .t0 .t .d0 .d1 .t rfl rfl i
  have x6 := rule2 J hw .t2 .t .d2 .d2 .t rfl rfl i
  have xl := rule2 J hw .l0 .lmark .d0 .lmark .t rfl rfl i
  rw [entry_mul_digit J hT i hi0 hmid _ _ D0] at x1 x4 xl
  rw [entry_mul_digit J hT i hi0 hmid _ _ D1] at x2
  rw [entry_mul_digit J hT i hi0 hmid _ _ D2] at x6
  have y1 := entry_ge J i hi0 .d0 .f
  have y2 := entry_ge J i hi0 .d0 .t
  have y4 := entry_ge J i hi0 .d1 .t
  have y6 := entry_ge J i hi0 .d2 .t
  have yl := entry_ge J i hi0 .lmark .t
  simp only [af, at', k0, k1, one_mul, mul_zero, add_zero] at x1 x2 x4 x6 xl
  simp only [a0, a1, a2, kf, one_mul, mul_zero, add_zero] at y1 y2 y4 y6
  exact kindA_entry_core (J.mat .d0 0 i) (J.mat .d1 0 i) (J.mat .d2 0 i) (J.mat .f 0 i)
    (J.mat .t 0 i) (J.mat .lmark 0 i) (J.mat .t i i) (J.mat .d2 i i) (J.mat .lmark 0 0)
    (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _)
    (J.nonneg _ _ _) (J.nonneg _ _ _) het hA
    (by linarith) (by linarith) (by linarith) (by nlinarith [J.nonneg .t 0 i, J.nonneg .d2 i i])
    (by linarith) hreach

end LogicUnity.Lanes.OpusC10

#print axioms LogicUnity.Lanes.OpusC10.entry_ge
#print axioms LogicUnity.Lanes.OpusC10.entry_mul_digit
#print axioms LogicUnity.Lanes.OpusC10.kindC_entry_zero
#print axioms LogicUnity.Lanes.OpusC10.kindA_entry_zero
