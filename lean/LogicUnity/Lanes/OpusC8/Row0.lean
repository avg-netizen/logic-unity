import LogicUnity.Lanes.OpusC6.FRRow

/-!
# LogicUnity.Lanes.OpusC8.Row0

Lane `lanes/opus/C-row0`, conjecture LU-C-C5′-row0 (row 0 of top-state isolation).

* `throughTop_pair` — for every two-letter word `[x, y]` and row `a ≠ m`,
  `throughTop [x,y] a = x(a,m) · y(m,last)` (exact; no hypotheses).
* `row_m_pair` — at the top state, `[x,y](m,last) = x(m,m)·y(m,last) + x(m,last)`.
* `kindB_et_ge_e1`, `kindB_et_ge_e2` — kind (B) top state: `t(m,last) ≥ 1(m,last)` and
  `t(m,last) ≥ 2(m,last)` (rules `t0`, `t1`).
* `tR_t2_row0_of_le` — if `t(0,m) ≤ 2(0,m)` then the row-0 conditions of `tR` and `t2` hold.
-/

namespace LogicUnity.Lanes.OpusC8

open LogicUnity.TrackC LogicUnity.Lanes.OpusC4 LogicUnity.Lanes.OpusC6 Matrix

variable {d : ℕ}

/-- Two-letter words lose exactly one term through `m` at `(a, last)`, `a ≠ m`. -/
theorem throughTop_pair (I : MatrixInterp d) (m : Fin (d + 1)) (hml : m ≠ Fin.last d)
    (x y : Sym) (a : Fin (d + 1)) (ha : a ≠ m) :
    throughTop I m hml [x, y] a = I.mat x a m * I.mat y m (Fin.last d) := by
  unfold throughTop
  rw [eval_pair_through I m hml x y a (Fin.last d) ha (Ne.symm hml)]
  ring

/-- Row `m` of a two-letter word at the top state: only `k = m` and `k = last` contribute. -/
theorem row_m_pair (I : MatrixInterp d) (hT : I.IsUpperTriangular) (m : Fin (d + 1))
    (hml : m ≠ Fin.last d) (htop : ∀ b : Fin (d + 1), m < b → b = Fin.last d) (x y : Sym) :
    I.eval [x, y] m (Fin.last d) =
      I.mat x m m * I.mat y m (Fin.last d) + I.mat x m (Fin.last d) := by
  simp only [MatrixInterp.eval, Matrix.mul_one, Matrix.mul_apply]
  rw [Fintype.sum_eq_add m (Fin.last d) hml]
  · rw [I.bottom_row y (Fin.last d), if_pos rfl, mul_one]
  · rintro k ⟨hkm, hkl⟩
    rcases lt_or_gt_of_ne hkm with h | h
    · rw [hT x m k h, zero_mul]
    · exact absurd (htop k h) hkl

/-- Kind (B) top state, rule `t0` at `(m, last)`: `1(m,last) ≤ t(m,last)`. -/
theorem kindB_et_ge_e1 (I : MatrixInterp d) (hT : I.IsUpperTriangular) (hw : I.WeaklyOrients)
    (m : Fin (d + 1)) (hml : m ≠ Fin.last d)
    (htop : ∀ b : Fin (d + 1), m < b → b = Fin.last d)
    (ht : I.mat .t m m = 0) (h1 : I.mat .d1 m m = 0) :
    I.mat .d1 m (Fin.last d) ≤ I.mat .t m (Fin.last d) := by
  have h := hw .t0 m (Fin.last d)
  simp only [Rule.lhs, Rule.rhs] at h
  rw [row_m_pair I hT m hml htop, row_m_pair I hT m hml htop, ht, h1] at h
  linarith

/-- Kind (B) top state, rule `t1` at `(m, last)`: `2(m,last) ≤ t(m,last)`. -/
theorem kindB_et_ge_e2 (I : MatrixInterp d) (hT : I.IsUpperTriangular) (hw : I.WeaklyOrients)
    (m : Fin (d + 1)) (hml : m ≠ Fin.last d)
    (htop : ∀ b : Fin (d + 1), m < b → b = Fin.last d)
    (ht : I.mat .t m m = 0) (h2 : I.mat .d2 m m = 0) :
    I.mat .d2 m (Fin.last d) ≤ I.mat .t m (Fin.last d) := by
  have h := hw .t1 m (Fin.last d)
  simp only [Rule.lhs, Rule.rhs] at h
  rw [row_m_pair I hT m hml htop, row_m_pair I hT m hml htop, ht, h2] at h
  linarith

/-- **Rows `tR` and `t2` from `t(0,m) ≤ 2(0,m)`.** Kind (B) top state (t, 2 zero on the
diagonal at `m`), upper triangular, weakly orienting. If `t(0,m) ≤ 2(0,m)` then both the
`tR` and the `t2` row-0 conditions hold. -/
theorem tR_t2_row0_of_le (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (m : Fin (d + 1)) (hm0 : m ≠ 0) (hml : m ≠ Fin.last d)
    (htop : ∀ b : Fin (d + 1), m < b → b = Fin.last d)
    (ht : I.mat .t m m = 0) (h2 : I.mat .d2 m m = 0)
    (hle : I.mat .t 0 m ≤ I.mat .d2 0 m) :
    throughTop I m hml Rule.tR.lhs 0 ≤ throughTop I m hml Rule.tR.rhs 0 ∧
      throughTop I m hml Rule.t2.lhs 0 ≤ throughTop I m hml Rule.t2.rhs 0 := by
  have h0 : (0 : Fin (d + 1)) ≠ m := Ne.symm hm0
  have he := kindB_et_ge_e2 I hT hw m hml htop ht h2
  simp only [Rule.lhs, Rule.rhs]
  rw [throughTop_pair I m hml _ _ 0 h0, throughTop_pair I m hml _ _ 0 h0,
    throughTop_pair I m hml _ _ 0 h0, throughTop_pair I m hml _ _ 0 h0]
  have n1 := I.nonneg .rmark m (Fin.last d)
  have n2 := I.nonneg .d2 m (Fin.last d)
  have n3 := I.nonneg .t 0 m
  have n4 := I.nonneg .d2 0 m
  constructor
  · exact mul_le_mul_of_nonneg_right hle n1
  · nlinarith

end LogicUnity.Lanes.OpusC8

#print axioms LogicUnity.Lanes.OpusC8.throughTop_pair
#print axioms LogicUnity.Lanes.OpusC8.row_m_pair
#print axioms LogicUnity.Lanes.OpusC8.kindB_et_ge_e1
#print axioms LogicUnity.Lanes.OpusC8.kindB_et_ge_e2
#print axioms LogicUnity.Lanes.OpusC8.tR_t2_row0_of_le
