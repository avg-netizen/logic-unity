import LogicUnity.CrossRepo.DeepRequestsBoundRank
import Mathlib.SetTheory.Cardinal.Regular

/-! The trivial upper bound: every raw rank is countable, so `gain 2 < ω₁`
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-TOWER-draft.md`, §1).

`HasRankRaw` is built from `0`, successors, and suprema of `ℕ`-indexed families, so every
rank lies below the first uncountable ordinal. This is the bound the natural-semantics
draft called trivial (`I1-GAIN2-NATURAL-draft.md` §6). It uses no semantics; it is
recorded because no upper bound for gain 2 was previously checked in Lean, and every
semantic bound must improve on it. -/
namespace LogicUnity.CrossRepo.Gain2TowerCountable
open Ordinal Cardinal LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- **Every raw rank is a countable ordinal.** -/
theorem hasRankRaw_lt_omega_one {p : Pat} {α : Ordinal.{0}} (h : HasRankRaw p α) : α < ω₁ := by
  induction h with
  | zero _ => exact omega_pos 1
  | del _ _ ih => exact ih
  | succ _ _ ih => exact (isSuccLimit_omega 1).add_one_lt ih
  | lim f q _ _ _ ih => exact Ordinal.iSup_lt_omega_one ih
  | trans _ _ _ ih => exact ih

/-- **Gain 2 is countable: `gain 2 < ω₁`.** -/
theorem gain_two_lt_omega_one : BOCutSeries.gain 2 < ω₁ :=
  hasRankRaw_lt_omega_one DeepRequests.Block.blockRoot_rank

/-- Every sup-lawful valuation's value at `block` dominates a countable ordinal; in the
other direction, any valuation value `≥ ω₁` at `block` gives no information. -/
theorem le_of_supLawful_lt {P : DeepRequests.Roots → Prop}
    {V : DeepRequests.Roots → Ordinal.{0}} (hV : DeepRequests.SupLawful P V)
    (hP : P DeepRequests.Block.blockRoot) :
    BOCutSeries.gain 2 ≤ min (V DeepRequests.Block.blockRoot) (ω₁ : Ordinal.{0}) :=
  le_min (DeepRequests.Block.le_of_supLawful hV hP) gain_two_lt_omega_one.le

end LogicUnity.CrossRepo.Gain2TowerCountable

#print axioms LogicUnity.CrossRepo.Gain2TowerCountable.hasRankRaw_lt_omega_one
#print axioms LogicUnity.CrossRepo.Gain2TowerCountable.gain_two_lt_omega_one
