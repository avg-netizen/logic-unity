import LogicUnity.Lanes.OpusA7.Split

/-!
# The relative leaf is not a successor: it opens a limit (Opus A7)

In `rank_append` the leaf step is `P ++ [nodeRow 0 j]`: a successor, gain exactly `+1`.
Inside `Y1`, the first row after the stable prefix `S7` is the relative leaf
`(7,8,12,13)/1` (root = pointer pair `(7,8)`).  `S7 ++ [(7,8,12,13)/1]` is a stable cut of
`Y1`, of case M, and 6 M moves turn it into the limit `Z` =
`S7 ++ [nodeRow 8 12, (8,12,13,14)/1, (8,12,13,14,15)/2, (8,12,13,14,15,16)/3, nodeRow 15 16]`:
the leaf becomes a node row under row 8 (= `nodeRow 7 8`) carrying a new foreign-shaped
block rooted at the triple `(8,12,13)`.  This is the recursion step the relative theorem
must absorb: a relative leaf contributes a limit, never `+1`.
-/

namespace LogicUnity.Lanes.OpusA7
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA2.Operators

/-- The relative leaf cut of `Y1`. -/
def leaf : Pat := S7 ++ [([7,8,12,13],1)]

def Z : Pat := S7 ++ [nodeRow 8 12, ([8,12,13,14],1), ([8,12,13,14,15],2),
  ([8,12,13,14,15,16],3), nodeRow 15 16]

theorem leaf_prefix : leaf <+: Y1 := by decide

theorem leaf_stable : Stable leaf :=
  stable_append_unsuitable S7_stable (by simp [suitable])

theorem leaf_moves : Raw.case leaf = .M ∧ moves 6 leaf = some Z ∧ Raw.case Z = .limit := by
  decide

/-- `Z` sits below `paired 2`, and `Z` (hence the relative leaf) has rank `≥ Ξ + Ξ`. -/
theorem Z_below : Below Z (paired 2) :=
  Below.comp (below_moves leaf_moves.2.1)
    (Below.comp (below_prefix leaf_stable (by decide) leaf_prefix) Y1_below)

theorem Z_lower {α : O} (h : HasRankRaw Z α) : candidate + candidate ≤ α := by
  obtain ⟨β, hβ, hr⟩ := rank_prefix S7_stable (by decide) h (List.prefix_append _ _)
  exact (hasRankRaw_unique hr S7_rank) ▸ hβ

end LogicUnity.Lanes.OpusA7

#print axioms LogicUnity.Lanes.OpusA7.leaf_prefix
#print axioms LogicUnity.Lanes.OpusA7.leaf_stable
#print axioms LogicUnity.Lanes.OpusA7.leaf_moves
#print axioms LogicUnity.Lanes.OpusA7.Z_below
#print axioms LogicUnity.Lanes.OpusA7.Z_lower
