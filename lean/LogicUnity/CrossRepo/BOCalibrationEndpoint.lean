import LogicUnity.CrossRepo.BOStageMatchedRanks

/-! The remaining named-ordinal calibration is a comparison
with one exact cofinal family, with no epsilon-or-principal
side hypothesis on the candidate ordinal. Once a target is
bounded by that family, the witness is a literal descendant
of a positive expansion of the original BO tape. -/
namespace LogicUnity.CrossRepo.BOCalibrationEndpoint

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawStableFrontier
open RawLiteralReach RawRankCutCertificates BOCutSeries BOGainMultiplication
open BOStageMatchedRanks
open scoped Ordinal

abbrev O := Ordinal.{0}

noncomputable def fundamentalGain (m : ℕ) : O := gain (2^(m+1))

theorem bo_rank_exact_fundamental_gains :
    HasRankRaw Named.bo (⨆ m,fundamentalGain m) := by
  choose P Q hp hq rp rq using positive_child_ranks
  exact .lim fundamentalGain P Named.named_cases.1 hp rp

theorem calibration_iff (a : O) : HasRankRaw Named.bo a ↔
    (∀ m,fundamentalGain m≤a) ∧ ∀ x<a,∃ m,x<fundamentalGain m := by
  constructor
  · intro r
    have e := hasRankRaw_unique bo_rank_exact_fundamental_gains r
    refine ⟨fun m=>e ▸ Ordinal.le_iSup fundamentalGain m,?_⟩
    intro x hx
    by_contra! no
    exact hx.not_ge (e ▸ Ordinal.iSup_le no)
  · rintro ⟨up,lower⟩
    have le : (⨆ m,fundamentalGain m)≤a := Ordinal.iSup_le up
    have ge : a≤(⨆ m,fundamentalGain m) := by
      by_contra! no
      obtain ⟨m,b⟩ := lower _ no
      exact b.not_ge (Ordinal.le_iSup fundamentalGain m)
    exact le_antisymm le ge ▸ bo_rank_exact_fundamental_gains

private theorem reached_preserves {P Q : Pat} (path : Reaches P Q) (v : Valid P) (s : Stable P) :
    Valid Q ∧ Stable Q := by
  induction path with
  | refl => exact ⟨v,s⟩
  | tail _ e ih =>
    obtain ⟨m,call⟩ := e
    exact ih (raw_call_valid v call) (raw_stable v s ⟨m,call⟩)

theorem literal_below_bo_fundamental {x a : O} (r : HasRankRaw Named.bo a) (hx : x<a) :
    ∃ m P Q,E Named.bo (m+1)=some P ∧ Reaches P Q ∧ Valid Q ∧ Stable Q ∧ HasRankRaw Q x := by
  obtain ⟨m,bnd⟩ := ((calibration_iff a).mp r).2 x hx
  obtain ⟨P,T,e,_,rp,_⟩ := positive_child_ranks m
  obtain ⟨Q,reach,qr⟩ := (exact_child_spectrum m e x).mpr bnd.le
  have origin : Reaches Named.bo Q := (Reaches.openAt Named.named_cases.1 e).trans reach
  obtain ⟨v,s⟩ := reached_preserves origin (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  exact ⟨m,P,Q,e,reach,v,s,qr⟩

theorem literal_below_compact_limit {x : O} (hx : x<BOGainSeriesValue.ν) :
    ∃ m P Q,E Named.bo (m+1)=some P ∧ Reaches P Q ∧ Valid Q ∧ Stable Q ∧ HasRankRaw Q x :=
  literal_below_bo_fundamental bo_has_compact_rank hx

#print axioms calibration_iff
#print axioms literal_below_compact_limit
end LogicUnity.CrossRepo.BOCalibrationEndpoint
