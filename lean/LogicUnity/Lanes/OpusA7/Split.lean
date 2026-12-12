import LogicUnity.Lanes.OpusA7.Relative
import LogicUnity.Lanes.AstraA3.BO

/-!
# The shifted leaf limit X5lim = (a stable prefix of exact rank Ξ·2) + one node row (Opus A7)

`X5lim` (OpusA6.Shifted, the limit one M move after the shifted leaf `X5`) is
`S7 ++ [nodeRow 9 12]`, where `S7 = paired 1 ++ flatStart 7 ++ [foreign 7]` is the stable
prefix that `AstraA3.pair_gain` already uses.  `S7` has exact rank `Ξ + Ξ`
(`foreign_moves` + `rank_childBlock` + `first_pair_rank`).  So the whole relative question
for X5 reduces to the gain of ONE limit node row `nodeRow 9 12 = (0,1,2,9,12,13)/3`
whose parent row 9 is the foreign-triple row `(7,8,9,10)/1` — not a node row
`(0,1,2,x,x+1)/2`; in the unshifted block the corresponding leaf is `nodeRow 0 5`
(successor, gain exactly +1).  `Y1` (its first E-child after 10 M moves) also extends `S7`.
-/

namespace LogicUnity.Lanes.OpusA7
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA2.PairMoves

/-- The stable prefix shared by `X5lim` and `Y1`. -/
def S7 : Pat := (paired 1 ++ flatStart 7) ++ [Foreign.foreign 7]

theorem X5lim_split : X5lim = S7 ++ [nodeRow 9 12] := by decide

theorem Y1_extends : S7 <+: Y1 := by decide

theorem S7_stable : Stable S7 := by
  have hs := paired_history 1 ▸ paired_stable 1
  unfold S7; rw [paired_history 1]
  exact stable_append_unsuitable (Foreign.flat_stable (history_info 1).1 hs)
    (by simp [Foreign.foreign, suitable])

/-- `S7` has exact rank `Ξ + Ξ`. -/
theorem S7_rank : HasRankRaw S7 (candidate + candidate) := by
  have hs := paired_history 1 ▸ paired_stable 1
  have hr : HasRankRaw (base ++ history 1) candidate := paired_history 1 ▸ first_pair_rank
  have H := rank_childBlock (history_info 1).1 hs hr
  have steps := Foreign.foreign_moves (history_info 1).1 hs
  unfold S7; rw [paired_history 1]
  exact rank_of_moves steps H

/-- Lower bound from the stable prefix (the bound `pair_gain` already gives, now located
inside the shifted leaf limit itself). -/
theorem X5lim_lower {α : O} (h : HasRankRaw X5lim α) : candidate + candidate ≤ α := by
  obtain ⟨β, hβ, hr⟩ := rank_prefix S7_stable (by decide) h (X5lim_split ▸ List.prefix_append _ _)
  exact (hasRankRaw_unique hr S7_rank) ▸ hβ

theorem Y1_lower {α : O} (h : HasRankRaw Y1 α) : candidate + candidate ≤ α := by
  obtain ⟨β, hβ, hr⟩ := rank_prefix S7_stable (by decide) h Y1_extends
  exact (hasRankRaw_unique hr S7_rank) ▸ hβ

end LogicUnity.Lanes.OpusA7

#print axioms LogicUnity.Lanes.OpusA7.X5lim_split
#print axioms LogicUnity.Lanes.OpusA7.Y1_extends
#print axioms LogicUnity.Lanes.OpusA7.S7_stable
#print axioms LogicUnity.Lanes.OpusA7.S7_rank
#print axioms LogicUnity.Lanes.OpusA7.X5lim_lower
#print axioms LogicUnity.Lanes.OpusA7.Y1_lower

