import LogicUnity.Lanes.OpusC8.Row0

/-!
# LogicUnity.Lanes.OpusC8.Row0b

* `row0_iff_iso_of_not_strict` — for a non-strict rule of a weakly orienting interpretation,
  the row-0 through-`m` condition is equivalent to the isolated interpretation keeping (W) at
  `(0, last)` for that rule (the original `(0,last)` gap is 0).
* `l0_row0_of_le` — if `0(m,last) ≤ t(m,last)` the `l0` row-0 condition holds.
-/

namespace LogicUnity.Lanes.OpusC8

open LogicUnity.TrackC LogicUnity.Lanes.OpusC4 LogicUnity.Lanes.OpusC6 Matrix

variable {d : ℕ}

theorem row0_iff_iso_of_not_strict (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (m : Fin (d + 1)) (hml : m ≠ Fin.last d) (r : Rule) (hns : ¬ I.StrictlyOrients r) :
    throughTop I m hml r.lhs 0 ≤ throughTop I m hml r.rhs 0 ↔
      (isolate I m hml).eval r.rhs 0 (Fin.last d) ≤
        (isolate I m hml).eval r.lhs 0 (Fin.last d) := by
  have h1 := hw r 0 (Fin.last d)
  have h2 : I.eval r.lhs 0 (Fin.last d) ≤ I.eval r.rhs 0 (Fin.last d) := not_lt.mp hns
  unfold throughTop
  constructor <;> intro h <;> linarith

theorem l0_row0_of_le (I : MatrixInterp d) (m : Fin (d + 1)) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last d) (hle : I.mat .d0 m (Fin.last d) ≤ I.mat .t m (Fin.last d)) :
    throughTop I m hml Rule.l0.lhs 0 ≤ throughTop I m hml Rule.l0.rhs 0 := by
  simp only [Rule.lhs, Rule.rhs]
  rw [throughTop_pair I m hml _ _ 0 (Ne.symm hm0), throughTop_pair I m hml _ _ 0 (Ne.symm hm0)]
  exact mul_le_mul_of_nonneg_left hle (I.nonneg _ _ _)

end LogicUnity.Lanes.OpusC8

#print axioms LogicUnity.Lanes.OpusC8.row0_iff_iso_of_not_strict
#print axioms LogicUnity.Lanes.OpusC8.l0_row0_of_le
