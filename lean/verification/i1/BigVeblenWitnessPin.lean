import LogicUnity.CrossRepo.DeepPairsExact

/-! Statement pin for the literal pattern of rank exactly `longMinimum 1`
(main thread, 2026-12-13; notes A-R973, A-R982, A-R983). Written outside the
namespaces of the proof. It fixes the literal rows, restates what
`longMinimum 1` is, and prints the axioms of the pinned statements.

The name of this file follows the steering note. The pin itself does not
identify `longMinimum 1` with an ordinal of another notation. -/

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo OriginalProblems.Patterns

/-- `compact 1` followed by the node row (0,1,2,5,8,9)/3. -/
def pLong : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),
   ([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,5,8,9],3)]

/-- Qi's p_BO, row by row (as in `BoRankedPin.lean`). -/
def pBO : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],2),([0,1,2,5,6],2),
   ([2,5,6,7],1),([0,1,2,5,7,8],3)]

theorem part_literal : BOGainMultiplication.part 1 5 = pLong := by decide
theorem named_bo_literal : Named.bo = pBO := by decide

/-- `longMinimum 1` is the least ordinal above 1 that reaches its own power in row
one, for every row system presented at level one. -/
theorem long_least {R : Rows} (hR : presents (· ≤ 1) true R) :
    IsLeast {x : Ordinal.{0} | 1 < x ∧ R 1 x (x ^ x)} (longMinimum 1) :=
  bigVeblen_reach_least hR

/-- It is the least epsilon number fixed by every depth below itself. -/
theorem long_depths :
    IsLeast {a : Ordinal.{0} | ω ^ a = a ∧ ∀ δ < a, DepthHierarchy.D δ (scale 0) a = a}
      (longMinimum 1) :=
  TransfiniteContexts.longMinimum_one_depths

/-- The eight literal rows have rank exactly `longMinimum 1`. -/
theorem pLong_rank : HasRankRaw pLong (longMinimum 1) :=
  part_literal ▸ DeepPairsExact.part_rank

/-- A literal descendant of the first positive expansion of p_BO has that rank. -/
theorem pBO_child_reaches :
    ∃ P, E pBO 1 = some P ∧
      ∃ Q, RawLiteralReach.Reaches P Q ∧ HasRankRaw Q (longMinimum 1) :=
  named_bo_literal ▸ DeepPairs.long_literal

/-- `longMinimum 1` is strictly below the rank of the second compact stage. -/
theorem long_below_second_stage :
    HasRankRaw (BOGainLimit.compact 2) (BOCutSeries.gain 2) ∧
      longMinimum 1 < BOCutSeries.gain 2 :=
  ⟨BOGainLimit.compact_rank 1,DeepPairsExact.long_lt_gain_two⟩

-- not the trivial case of the rank relation
example : pLong.length = 8 := rfl
example : Raw.case pLong = .limit := by decide

#print axioms long_least
#print axioms long_depths
#print axioms pLong_rank
#print axioms pBO_child_reaches
#print axioms long_below_second_stage
#check @HasRankRaw
#eval BOGainLimit.compact 2
