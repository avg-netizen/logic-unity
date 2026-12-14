import LogicUnity.CrossRepo.ForeignItemsCalibration
import LogicUnity.CrossRepo.DepthLimits

/-! The comparison of `longMinimum 1` with the second literal gain, reduced to one
family of inequalities on the whole-copy tapes (note A-R978).

`TransfiniteContexts.longMinimum_one_depths` describes `longMinimum 1` as the least
epsilon number fixed by every depth below itself. `ParamChildBlockCofinality` shows
that the rank σ of an exposed leaf pointer is the supremum of the ranks of its
finite whole-copy tapes, each strictly below σ. Together: if every depth up to the
rank of a copy tape, applied to that rank, is dominated by a later copy tape
(`DepthKicks`), then σ is fixed by every depth below itself, so
`longMinimum 1 ≤ σ`.

`DepthKicks` is a hypothesis here. Nothing in this file proves it. -/
namespace LogicUnity.CrossRepo.LongDepthKicks

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo BOGainLimit DepthHierarchy ParamChildBlock ParamChildBlockCofinality
open OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27 TransfiniteContexts
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- Every depth up to the rank of a whole-copy tape, applied to that rank, is
dominated by the rank of a later whole-copy tape. -/
def DepthKicks (i : Roots) : Prop :=
  ∀ n,∀ δ ≤ copyRank i n,∃ k,D δ (scale 0) (copyRank i n) ≤ copyRank i k

/-- The same with the action in place of the depth: the body of depth `δ+1`, over the
base forest operator, applied to the rank of a whole-copy tape. This is the form a
literal rank computation produces (compare `ForeignItemsCalibration.contextual_rank`
at finite depth). -/
def ActionKicks (i : Roots) : Prop :=
  ∀ n,∀ δ ≤ copyRank i n,∃ k,E (δ+1) (action 0) (copyRank i n) ≤ copyRank i k

theorem depthKicks_of_action {i : Roots} (h : ActionKicks i) : DepthKicks i := by
  intro n δ hδ
  obtain ⟨k,hk⟩ := h n δ hδ
  exact ⟨k,(DepthLimits.depth_lt_next (calibrates 0) δ _).le.trans hk⟩

/-- Under the kicks the pointer rank is fixed by every depth below itself. -/
theorem pointer_fixed (i : Roots) (v : RawBLPWellFormed.Valid (read i)) {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (body i)) σ) (kicks : DepthKicks i) :
    ∀ δ<σ,D δ (scale 0) σ=σ := by
  intro δ hδ
  have nf := ((good_depth δ).cal (calibrates 0)).normal
  have mon := copyRank_mono i v rank
  rw [pointer_rank_eq_iSup i v rank] at hδ
  obtain ⟨j,hj⟩ := (Ordinal.lt_iSup_iff).mp hδ
  apply (fixed_iff_eventual i v rank nf).mpr
  intro n
  obtain ⟨k,hk⟩ := kicks (max j n) δ (hj.le.trans (mon (le_max_left j n)))
  exact ⟨k,(nf.monotone (mon (le_max_right j n))).trans hk⟩

/-- Under the kicks the pointer rank is at least `longMinimum 1`. -/
theorem long_le_pointer (i : Roots) (v : RawBLPWellFormed.Valid (read i)) {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (body i)) σ) (kicks : DepthKicks i) :
    longMinimum 1 ≤ σ := by
  have fixed := pointer_fixed i v rank kicks
  have pos : 0<σ := zero_le.trans_lt (copyRank_lt_pointer i v rank 0)
  have z := fixed 0 pos
  have eps : (ω:O)^σ=σ :=
    (calibrates 0).epsilon σ ((good_depth 0).down (calibrates 0) σ z)
  exact longMinimum_one_depths.2 ⟨eps,fixed⟩

/-- The kicks on the empty child block put `longMinimum 1` at or below the second gain. -/
theorem long_le_gain_two (kicks : DepthKicks (.nil : Roots)) :
    longMinimum 1 ≤ BOCutSeries.gain 2 := by
  obtain ⟨σ,le,rank⟩ := BOGainMultiplication.below_fifth 1 (compact_rank 1)
  have e : BOReactivatedBridge.p5 (ParamChildBlock.body (.nil : Roots)) =
      BOGainMultiplication.part 1 5 := by decide
  exact (long_le_pointer .nil (compact_valid 1) (e.symm ▸ rank) kicks).trans le

/-- Under the same kicks a literal descendant of one fixed expansion of the BO pattern
has rank exactly `longMinimum 1`. -/
theorem long_literal (kicks : DepthKicks (.nil : Roots)) :
    ∃ P,E Named.bo 1 = some P ∧
      ∃ Q,RawLiteralReach.Reaches P Q ∧ HasRankRaw Q (longMinimum 1) := by
  obtain ⟨P,_,hp,_⟩ := BOStageMatchedRanks.positive_child_ranks 0
  exact ⟨P,hp,(BOStageMatchedRanks.exact_child_spectrum 0 hp _).mpr (long_le_gain_two kicks)⟩

/-- And `longMinimum 1` is strictly below the third gain. -/
theorem long_lt_gain_three (kicks : DepthKicks (.nil : Roots)) :
    longMinimum 1 < BOCutSeries.gain 3 := by
  have pos : 0<BOCutSeries.gain 2 := BOCutSeries.gain_positive _
  have grow : BOCutSeries.gain 2<BOCutSeries.gain 2*ω := by
    simpa only [mul_one] using (isNormal_mul_right pos).strictMono one_lt_omega0
  exact (long_le_gain_two kicks).trans_lt
    (grow.trans_le (BOGainMultiplication.gain_mul_omega_le_next 1))

#print axioms depthKicks_of_action
#print axioms pointer_fixed
#print axioms long_le_pointer
#print axioms long_le_gain_two
#print axioms long_literal
#print axioms long_lt_gain_three
end LogicUnity.CrossRepo.LongDepthKicks
