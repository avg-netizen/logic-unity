import LogicUnity.Lanes.OpusA6.FirstLimit

/-!
# The root of the shifted n = 2 block, cut out (Opus lane A6)

`X5 := (L 2).take 12` ends in the obstruction row `(7,8,9,12,13)/2`, the relative image
of `L 1`'s successor row `(0,1,2,5,6)/2`. It is a stable cut of the first limit of
`paired 2`, so every rank of `paired 2` bounds a rank of `X5` from above; and unlike its
`n = 1` counterpart `(L 1).take 5` (a successor), `X5` is not a successor: one M move
turns it into a limit.
-/

namespace LogicUnity.Lanes.OpusA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2

def X5 : Pat := (L 2).take 12

def X5lim : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],2),
  ([0,1,2,5,6],2),([2,5,6,7],1),([0,1,2,7,8],2),([0,1,2,7,8,9],3),([7,8,9,10],1),
  ([7,8,9,10,11],2),([7,8,9,10,11,12],2),([0,1,2,9,12,13],3)]

theorem X5_last : X5.getLast? = some ([7,8,9,12,13],2) := by decide

theorem X5_stable : Stable X5 := stable_of_local (by decide)

theorem X5_below : Below X5 (paired 2) :=
  Below.comp (below_prefix X5_stable (by decide) (List.take_prefix _ _)) (below_moves first_limit_2)

/-- The `n = 1` counterpart is a successor; the shifted one becomes a limit. -/
theorem X5_not_successor : Raw.case ((L 1).take 5) = .successor ∧ Raw.case X5 = .M ∧
    moves 1 X5 = some X5lim ∧ Raw.case X5lim = .limit := by decide

/-- Every rank of `paired 2` is at least a rank of the limit `X5lim`. -/
theorem X5_rank_le {α : Ordinal.{0}} (h : HasRankRaw (paired 2) α) :
    ∃ β ≤ α, HasRankRaw X5lim β :=
  (Below.comp (below_moves X5_not_successor.2.2.1) X5_below) h

end LogicUnity.Lanes.OpusA6

#print axioms LogicUnity.Lanes.OpusA6.X5_stable
#print axioms LogicUnity.Lanes.OpusA6.X5_below
#print axioms LogicUnity.Lanes.OpusA6.X5_not_successor
#print axioms LogicUnity.Lanes.OpusA6.X5_rank_le
