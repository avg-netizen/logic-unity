import LogicUnity.Lanes.OpusA4.Chain
import LogicUnity.TrackA.StackRows

/-!
# LogicUnity.TrackA.SigmaRows

Row witnesses for the chain σ_n of A-R42 §2 (open item there): the rows of a unit at an
empty node whose limit forest is `n + 1` markers, each with two bare pending copies,
closed by a leaf limit row, have Qi's rank exactly `σ_n` — the least fixed point of
`fam (n+1)` (`Lanes.OpusA4.sigma_least`). `n = 0` is the second gadget.
-/

namespace LogicUnity.TrackA

open Ordinal LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
  LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA4

/-- `n + 1` two-copy markers in one unit, closed by a leaf limit row. -/
def sigmaRows (n : ℕ) : Pat := (atUnit .nil .nil (.node (markerSeq 2 (n + 1) .nil) .nil)).rows

theorem raw_sigma_rows (n : ℕ) : HasRankRaw (sigmaRows n) (sigma n) := by
  have h := (atUnit .nil .nil (.node (markerSeq 2 (n + 1) .nil) .nil)).rank
  rw [atUnit_val] at h
  change HasRankRaw (sigmaRows n)
    ((0 : Ordinal.{0}) + ω ^ ω ^ (Hier ((markerSeq 2 (n + 1) .nil).eval.op) (ω ^ (0 : Ordinal.{0})) 0)) at h
  rw [zero_add, markerSeq_op, opow_zero] at h
  change HasRankRaw (sigmaRows n) (ω ^ ω ^ sigma n) at h
  have hfix : fam (n + 1) (sigma n) = sigma n := (sigma_least n).1
  have eps : ω ^ sigma n = sigma n := (cal (n + 1)).epsilon _ hfix
  rwa [eps, eps] at h

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.raw_sigma_rows
