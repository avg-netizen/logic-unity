import LogicUnity.CrossRepo.DotJointPinsReachLimitPlainTail
import LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry
import LogicUnity.CrossRepo.DotJointPinsReachLimitPlain

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryPlainTail
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitPlain
open DotJointPinsReachLimitPlainTail
open DotJointPinsReachLimitEarlyGeometry
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ v p : Ω}

/-- A plain cofinal root has cofinally many ordinary reach children
under completely general earlier child controls. Multiple sources
are absorbed by the least source before finding the first plain child. -/
theorem plain_tail_from_geometry (U : QuietObstruction q d t δ)
    (B : j ≤ t) (M : AnyMotion (o) d j) (Q : ReachCofinal j j)
    (N : ¬IncomingPin d j) (E : EarlierSourceGeometry (o) d j t δ) :
    GuardTail d j t δ := by
  refine ⟨M.choose_spec.1,B,?_⟩
  intro z Z
  obtain ⟨v,G,L,R,Plain,NC⟩ := plain_child_cofinal hreg U B M Q N _
    (max_lt M.choose_spec.1 Z)
  have dv := (le_max_left _ _).trans_lt G
  obtain ⟨r,H,A⟩ := reach_parent_of_gap hreg
    ((U.limit.reach hreg U.lt.le).2.lower dv.le (L.le.trans B)) dv NC
  have Act := ChainActive.before hreg (.inr M) (reach_trans A.reach R) H
  obtain ⟨_,C⟩ := E _ L (no_step_of_reach R L) _ Act A
  exact ⟨_,(le_max_right _ _).trans_lt G,L,R,C.row.plain hreg Plain NC⟩

#print axioms plain_tail_from_geometry
end LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryPlainTail
