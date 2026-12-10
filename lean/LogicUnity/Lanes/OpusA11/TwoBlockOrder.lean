import LogicUnity.Lanes.OpusA11.TwoBlock

/-!
# LogicUnity.Lanes.OpusA11.TwoBlockOrder

The two-block correspondence `TB` preserves `<` (hence `=` and `≤`) on its domain, given the
layout `Q ≤ a`, `a + D ≤ b` (and primed).  Together with `two_block_row_iff` this gives the
atoms `=, ≤, ≤₁` of the two-block move; `+`-atoms are not treated here.
-/

namespace LogicUnity.Lanes.OpusA11

open Ordinal

theorem two_block_lt_iff {Q a a' b b' D : Ordinal.{0}}
    (hQa : Q ≤ a) (hQa' : Q ≤ a') (hab : a + D ≤ b) (hab' : a' + D ≤ b')
    {x x' y y' : Ordinal.{0}} (hx : TB Q a a' b b' D x x') (hy : TB Q a a' b b' D y y') :
    x < y ↔ x' < y' := by
  have hAb : ∀ δ < D, a + δ < b := fun δ hδ => ((add_lt_add_iff_left a).2 hδ).trans_le hab
  have hAb' : ∀ δ < D, a' + δ < b' := fun δ hδ => ((add_lt_add_iff_left a').2 hδ).trans_le hab'
  rcases hx with ⟨hx, rfl⟩ | ⟨δ, hδ, rfl, rfl⟩ | ⟨δ, hδ, rfl, rfl⟩ <;>
    rcases hy with ⟨hy, rfl⟩ | ⟨ε, hε, rfl, rfl⟩ | ⟨ε, hε, rfl, rfl⟩
  · exact Iff.rfl
  · exact ⟨fun _ => (hx.trans_le hQa').trans_le le_self_add,
      fun _ => (hx.trans_le hQa).trans_le le_self_add⟩
  · exact ⟨fun _ => ((hx.trans_le hQa').trans_le (le_self_add.trans hab')).trans_le le_self_add,
      fun _ => ((hx.trans_le hQa).trans_le (le_self_add.trans hab)).trans_le le_self_add⟩
  · exact ⟨fun h => absurd h (not_lt.2 ((hy.trans_le hQa).le.trans le_self_add)),
      fun h => absurd h (not_lt.2 ((hy.trans_le hQa').le.trans le_self_add))⟩
  · rw [add_lt_add_iff_left, add_lt_add_iff_left]
  · exact ⟨fun _ => (hAb' δ hδ).trans_le le_self_add, fun _ => (hAb δ hδ).trans_le le_self_add⟩
  · exact ⟨fun h => absurd h (not_lt.2 (((hy.trans_le hQa).le.trans (le_self_add.trans hab)).trans
        le_self_add)),
      fun h => absurd h (not_lt.2 (((hy.trans_le hQa').le.trans (le_self_add.trans hab')).trans
        le_self_add))⟩
  · exact ⟨fun h => absurd h (not_lt.2 ((hAb ε hε).le.trans le_self_add)),
      fun h => absurd h (not_lt.2 ((hAb' ε hε).le.trans le_self_add))⟩
  · rw [add_lt_add_iff_left, add_lt_add_iff_left]

theorem two_block_le_iff {Q a a' b b' D : Ordinal.{0}}
    (hQa : Q ≤ a) (hQa' : Q ≤ a') (hab : a + D ≤ b) (hab' : a' + D ≤ b')
    {x x' y y' : Ordinal.{0}} (hx : TB Q a a' b b' D x x') (hy : TB Q a a' b b' D y y') :
    x ≤ y ↔ x' ≤ y' := by
  rw [← not_lt, ← not_lt, two_block_lt_iff hQa hQa' hab hab' hy hx]

theorem two_block_eq_iff {Q a a' b b' D : Ordinal.{0}}
    (hQa : Q ≤ a) (hQa' : Q ≤ a') (hab : a + D ≤ b) (hab' : a' + D ≤ b')
    {x x' y y' : Ordinal.{0}} (hx : TB Q a a' b b' D x x') (hy : TB Q a a' b b' D y y') :
    x = y ↔ x' = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, two_block_le_iff hQa hQa' hab hab' hx hy,
    two_block_le_iff hQa hQa' hab hab' hy hx]

end LogicUnity.Lanes.OpusA11

#print axioms LogicUnity.Lanes.OpusA11.two_block_lt_iff
#print axioms LogicUnity.Lanes.OpusA11.two_block_le_iff
#print axioms LogicUnity.Lanes.OpusA11.two_block_eq_iff
