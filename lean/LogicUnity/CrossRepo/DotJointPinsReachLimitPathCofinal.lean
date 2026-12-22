import LogicUnity.CrossRepo.DotJointPinsReachLimitPathTrap
import LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance
import LogicUnity.CrossRepo.JointPinsClosurePathFirst
import LogicUnity.CrossRepo.DotJointPinsReachLimitLowRoofSeam

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitPathCofinal
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction StuckLimit BelowStuckLimitDichotomy)
open JointPinsClosureFiniteRankAdvance
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open JointPinsClosureStrictDropRestart
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b d q t δ : Ω}

open DotJointPinsReachLimitPathTrap
include hreg in
/-- Finite-layer extension cannot add a strictly later
t-reaching source. Thus a finite end band advances to the
very next rigid start on the t-reaching spine. -/
theorem finite_end_band_transfers_path_success
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ) (I : PathRigid (o) d)
    {q' p r : Ω} (F : FiniteEndBand hreg q' d a p t t δ b r) :
    PathSuccess (o) q d t δ := by
  obtain ⟨n,x,y,i,e,H,V,s,G,M,Y⟩ := QuietObstruction.high_witness U
  obtain ⟨w,N,Rw,_⟩ := F.advance hreg J e H V s G M Y
  have Dt : Reach d t := (U.limit.reach hreg U.lt.le).2
  have Block : PathBlock (o) d a t := by
    refine ⟨I,Dt,F.first.1.le,F.band.top.1,fun _ => ⟨_,F.first⟩,?_⟩
    intro z Rz Act
    have ZB := F.last _ Act (reach_le Rz)
    apply le_of_not_gt
    intro AZ
    have StepZ := finite_layer_above_base_is_step (F.layer.lower AZ.le ZB) AZ
    exact no_step_of_reach Rz ((ZB.trans_lt F.step.lt).trans F.below) StepZ
  have Q := U.quiet_at hreg F.first F.band.first.bound.le
  exact ⟨a,w,Block,((F.layer.le.trans F.step.le).trans_lt N.past),
    fun z AZ ZW Rz => N.net.clear hreg AZ ZW Rz,Rw,N.quiet_above hreg Q⟩

include hreg in
/-- Every genuine regional base below the first unpassed
path has a strictly earlier stuck boundary above it, which
already has a completed finite-end passage. These witnesses
are therefore cofinal in the first unpassed root. -/
theorem completed_first_stuck_paths_cofinal_below_unpassed
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (I : PathRigid (o) d) (Fail : ¬PathSuccess (o) q d t δ)
    (Quiet : QuietRegions q d t δ) (Prior : PriorPaths (o) q d t δ) :
    ∀ z < d, ∃ b m, z < b ∧ b < m ∧ m < d ∧ q ≤ b ∧ Region b t δ ∧
      StuckLimit b m t δ ∧ BelowStuckLimitDichotomy hreg b m t δ ∧ PathSuccess (o) q m t δ := by
  have SD := first_unpassed_path_is_a_stuck_limit hreg U J I Fail
  obtain ⟨n,x,y,i,e,H,V,s,G,M,Y⟩ := QuietObstruction.high_witness U
  intro z Z
  obtain ⟨b,ZB,BD,QB,Reg,_⟩ := Quiet.2 _ Z
  have SB : StuckLimit b d t δ := by
    refine ⟨⟨BD,?_⟩,SD.stuck,fun b' r B' L O => SD.trap _ _ (QB.trans B') L O⟩
    intro w W
    obtain ⟨v,L,VD,_,Rv,_⟩ := Quiet.2 _ (max_lt BD W)
    exact ⟨v,(le_max_right _ _).trans_lt L,VD,(le_max_left _ _).trans L.le,Rv⟩
  obtain ⟨m,MD,SM,Below⟩ := JointPinsClosureStuckLimit.least_stuck_limit_dichotomy
    hreg J U.minimal Reg e H V s M Y SB G
  have BM := SM.limit.1
  have MX := MD.trans_lt G
  have MT := MX.trans (M.trans_le Y)
  have ML : m < d := MD.lt_of_ne fun E => by
    subst m
    have U' := JointPinsClosureStuckLimit.stuck_limit_quietObstruction hreg U.minimal Reg
      e H V s (BD.trans G) M Y SM G Below
    obtain ⟨a,p,u,r,F,_,_⟩ := finite_end_at_stuck hreg U' J Below
    exact Fail (finite_end_band_transfers_path_success hreg U J I F)
  have Pass := Prior _ (QB.trans BM.le) ML ((SM.limit.reach hreg MT.le).2)
    ((SM.limit.rigid hreg MT U.base.bound).path)
  exact ⟨b,m,ZB,BM,ML,QB,Reg,SM,Below,Pass⟩

#print axioms finite_end_band_transfers_path_success
#print axioms completed_first_stuck_paths_cofinal_below_unpassed
end LogicUnity.CrossRepo.DotJointPinsReachLimitPathCofinal
