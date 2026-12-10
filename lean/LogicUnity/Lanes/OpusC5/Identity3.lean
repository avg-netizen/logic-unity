import Mathlib.Tactic

/-!
# LogicUnity.Lanes.OpusC5.Identity3

**The digit-gap identity in dimension 3 (two intermediate states).**

`P = f + t`, `Q = 0 + 1 + 2` (upper triangular 4 × 4, `P00 = P33 = 2`, `Q00 = Q33 = 3`), and
`G = PQ - QP` the sum of the six digit-rule gap matrices, so every entry of `G` is `≥ 0` under
weak orientation. Entries of `G` used:
`G01 = p01 q11 - 3 p01 - p11 q01 + 2 q01`,
`G02 = p01 q12 + p02 q22 - 3 p02 - p12 q01 - p22 q02 + 2 q02`,
`G13 = p11 q13 + p12 q23 - p13 q11 + 3 p13 - p23 q12 - 2 q13`,
`G23 = p22 q23 - p23 q22 + 3 p23 - 2 q23`,
`G03 = S1 + S2`, `S1 = p01 q13 - q01 p13`, `S2 = p02 q23 - q02 p23` (the two paths through
state 1 and through state 2).

`gap_identity3`:
  `G01 q13 + G02 q23 + q01 G13 + q02 G23 + (3 - q11) S1 + (3 - q22) S2 = q12 (p01 q23 - q01 p23)`.
In dimension 2 (state 2 absent) it is the identity `gap_identity` of OpusC3. The two new
features are the cross term `q12 (…)` (ternary edges between the intermediate states) and the
two different weights `3 - q11`, `3 - q22` on the two paths, while only `S1 + S2 = G03` has a
sign.

`gap_identity3_equal`: if `q12 = 0`, `q11 = q22 < 3`, all `G ≥ 0`, all `q ≥ 0`, then `G03 = 0`
and the four products vanish (the dimension-2 first step goes through).
-/

namespace LogicUnity.Lanes.OpusC5

theorem gap_identity3 (p01 p02 p11 p12 p13 p22 p23 q01 q02 q11 q12 q13 q22 q23 : ℝ) :
    (p01 * q11 - 3 * p01 - p11 * q01 + 2 * q01) * q13 +
      (p01 * q12 + p02 * q22 - 3 * p02 - p12 * q01 - p22 * q02 + 2 * q02) * q23 +
      q01 * (p11 * q13 + p12 * q23 - p13 * q11 + 3 * p13 - p23 * q12 - 2 * q13) +
      q02 * (p22 * q23 - p23 * q22 + 3 * p23 - 2 * q23) +
      (3 - q11) * (p01 * q13 - q01 * p13) + (3 - q22) * (p02 * q23 - q02 * p23) =
    q12 * (p01 * q23 - q01 * p23) := by
  ring

theorem gap_identity3_equal (p01 p02 p11 p12 p13 p22 p23 q01 q02 q11 q12 q13 q22 q23 : ℝ)
    (h12 : q12 = 0) (heq : q11 = q22) (h3 : q11 < 3)
    (hq01 : 0 ≤ q01) (hq02 : 0 ≤ q02) (hq13 : 0 ≤ q13) (hq23 : 0 ≤ q23)
    (G01 : 0 ≤ p01 * q11 - 3 * p01 - p11 * q01 + 2 * q01)
    (G02 : 0 ≤ p01 * q12 + p02 * q22 - 3 * p02 - p12 * q01 - p22 * q02 + 2 * q02)
    (G13 : 0 ≤ p11 * q13 + p12 * q23 - p13 * q11 + 3 * p13 - p23 * q12 - 2 * q13)
    (G23 : 0 ≤ p22 * q23 - p23 * q22 + 3 * p23 - 2 * q23)
    (G03 : 0 ≤ (p01 * q13 - q01 * p13) + (p02 * q23 - q02 * p23)) :
    (p01 * q13 - q01 * p13) + (p02 * q23 - q02 * p23) = 0 ∧
      (p01 * q11 - 3 * p01 - p11 * q01 + 2 * q01) * q13 = 0 ∧
      (p01 * q12 + p02 * q22 - 3 * p02 - p12 * q01 - p22 * q02 + 2 * q02) * q23 = 0 ∧
      q01 * (p11 * q13 + p12 * q23 - p13 * q11 + 3 * p13 - p23 * q12 - 2 * q13) = 0 ∧
      q02 * (p22 * q23 - p23 * q22 + 3 * p23 - 2 * q23) = 0 := by
  have iden := gap_identity3 p01 p02 p11 p12 p13 p22 p23 q01 q02 q11 q12 q13 q22 q23
  subst h12
  subst heq
  have a1 := mul_nonneg G01 hq13
  have a2 := mul_nonneg G02 hq23
  have a3 := mul_nonneg hq01 G13
  have a4 := mul_nonneg hq02 G23
  have a5 : 0 ≤ (3 - q11) * ((p01 * q13 - q01 * p13) + (p02 * q23 - q02 * p23)) :=
    mul_nonneg (by linarith) G03
  have hsum : (3 - q11) * ((p01 * q13 - q01 * p13) + (p02 * q23 - q02 * p23)) = 0 := by
    linarith
  have hS : (p01 * q13 - q01 * p13) + (p02 * q23 - q02 * p23) = 0 := by
    rcases mul_eq_zero.mp hsum with h | h
    · linarith
    · exact h
  refine ⟨hS, ?_, ?_, ?_, ?_⟩ <;> linarith

end LogicUnity.Lanes.OpusC5

#print axioms LogicUnity.Lanes.OpusC5.gap_identity3
#print axioms LogicUnity.Lanes.OpusC5.gap_identity3_equal
