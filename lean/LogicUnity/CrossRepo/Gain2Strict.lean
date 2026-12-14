import LogicUnity.CrossRepo.Gain2CalibrationChain
import LogicUnity.CrossRepo.Gain2StrictPrefix

/-! **Gain 2 is strictly above A-R1005's bound**, unconditionally
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-STRICT-draft.md`).

`Gain2CalibrationChain.gain_two_gt_of_index0 h0 h3` proved `D S F₀ 0 < gain 2` from two
hypotheses: the index-0 limit children on the 13-step chain (`c0 → c1`, block's child 0;
`c3 → c4`, a marker leaf with `m = 0`) have rank at most their parents'. Both parents
have valid, complete rows (checked by `decide` on the literal 13- and 12-row patterns:
`Valid` through `valid_iff_syntax`, `Stable` through `stable_of_local`), so
`Gain2StrictPrefix.prefix_rank_le` discharges `h0` and `h3`. -/
namespace LogicUnity.CrossRepo.Gain2Strict

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo DepthHierarchy Gain2Calibration Gain2CalibrationChain Gain2StrictPrefix

private abbrev O := Ordinal.{0}
private noncomputable abbrev S := LogicUnity.Lanes.AstraA6.smallVeblenOrdinal

theorem c0_valid : Valid c0.rows := valid_iff_syntax.mpr (by decide)
theorem c0_stable : Stable c0.rows := stable_of_local (by decide)
theorem c3_valid : Valid c3.rows := valid_iff_syntax.mpr (by decide)
theorem c3_stable : Stable c3.rows := stable_of_local (by decide)

theorem c1_rows : c1.rows = c0.rows.dropLast := by decide
theorem c4_rows : c4.rows = c3.rows.dropLast := by decide

/-- Index-0 child of `block`: no larger rank. -/
theorem h0 (α : O) (h : HasRankRaw c0.rows α) : ∃ β ≤ α, HasRankRaw c1.rows β := by
  rw [c1_rows]
  exact prefix_rank_le c0_valid c0_stable h (List.dropLast_prefix _) (by decide)

/-- Index-0 child of the marker leaf: no larger rank. -/
theorem h3 (α : O) (h : HasRankRaw c3.rows α) : ∃ β ≤ α, HasRankRaw c4.rows β := by
  rw [c4_rows]
  exact prefix_rank_le c3_valid c3_stable h (List.dropLast_prefix _) (by decide)

/-- **Strictness of the A-R1005 bound: `D_S(F₀)(0) < gain 2`.** -/
theorem gain_two_gt_D : D S F0 0 < BOCutSeries.gain 2 :=
  gain_two_gt_of_index0 h0 h3

end LogicUnity.CrossRepo.Gain2Strict

#print axioms LogicUnity.CrossRepo.Gain2Strict.h0
#print axioms LogicUnity.CrossRepo.Gain2Strict.h3
#print axioms LogicUnity.CrossRepo.Gain2Strict.gain_two_gt_D
