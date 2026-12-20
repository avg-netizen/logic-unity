import LogicUnity.CrossRepo.BOPathAboveRank
import LogicUnity.CrossRepo.HeightWilkenTraceHeight
import LogicUnity.CrossRepo.JointPinsFullDemandReduction

/-!
# A cofinality bound from the pointer suffixes

All rank suprema refer to the original valid Qi tapes. The rank
existence and the inequality on the left use no measure.
-/

namespace LogicUnity.CrossRepo.BOPath.Above
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction

theorem gain_eq : ν = coreBound :=
  hasRankRaw_unique BOGainMultiplication.bo_has_compact_rank HeightWilkenTrace.rank_coreBound

theorem gain_pos : 0 < coreBound := by
  rw [← gain_eq]
  exact zero_le.trans_lt (BOGainMultiplication.gain_strict_below_compact_limit 0)

theorem seed : Solid gainBody coreBound := gain_eq ▸ gain

theorem below_all (v : Valid P) (h : HasRankRaw P a) : a ≤ allRankSup := by
  let p : {P : Pat // Valid P ∧ ∃ b : O, HasRankRaw P b} := ⟨P,v,_,h⟩
  have r : HasRankRaw P (Classical.choose p.2.2) := Classical.choose_spec p.2.2
  rw [hasRankRaw_unique h r]
  exact Ordinal.le_iSup (fun q : {P : Pat // Valid P ∧ ∃ b : O, HasRankRaw P b} =>
    Classical.choose q.2.2) p

theorem height_lower : coreBound * ω ^ (ω ^ (ω : O)) ≤ allRankSup := by
  rw [← factors]
  exact Ordinal.iSup_le fun n => below_all (multiplies n seed).ok (multiplies n seed).rank

theorem improves : coreBound * ω ^ (ω : O) < allRankSup := by
  apply lt_of_lt_of_le _ height_lower
  have h : (ω : O) < ω ^ (ω : O) := by
    simpa using (isNormal_opow one_lt_omega0).strictMono (one_lt_omega0 : (1 : O) < ω)
  exact (isNormal_mul_right gain_pos).strictMono ((isNormal_opow one_lt_omega0).strictMono h)

theorem stage_bound {Ω : Type} [LinearOrder Ω] [WellFoundedLT Ω]
    (M : SubtleOmega.NormalMeasure Ω) :
    coreBound * ω ^ (ω ^ (ω : O)) ≤ posStageOneI :=
  height_lower.trans (allRankSup_le_posStageOneI_of_normalMeasure M)


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.gain_eq
#print axioms LogicUnity.CrossRepo.BOPath.Above.gain_pos
#print axioms LogicUnity.CrossRepo.BOPath.Above.seed
#print axioms LogicUnity.CrossRepo.BOPath.Above.below_all
#print axioms LogicUnity.CrossRepo.BOPath.Above.height_lower
#print axioms LogicUnity.CrossRepo.BOPath.Above.improves
#print axioms LogicUnity.CrossRepo.BOPath.Above.stage_bound
