import LogicUnity.CrossRepo.DotJointPinsReachLimitLocalCover
import LogicUnity.CrossRepo.DotJointPinsReachLimitOutgoingHorizon

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorHorizon
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitOutgoingHorizon
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ j v b r l k : Ω}

include hreg in
/-- A nonlowered origin whose image is below a pinned input, while
its full horizon remains anchored, has the same horizon and its
actual rise is certified by trimming the original pin. -/
theorem anchored_origin_keeps_horizon
    (Pin : PinnedFrom d b v) (T : IsGreatest {z | Reach b z} l)
    {F : Finset Ω} {s a : Ω} {f : Ω → Ω}
    (P : PosCopy s a F f) (bF : b ∈ F) (lF : l ∈ F)
    (Fb : b ≤ f b) (Fv : f b ≤ v) (Fl : l ≤ f l) :
    f l = l ∧ Reach (f b) v ∧ (b < f b → PinnedFrom d b (f b)) := by
  have VL := T.2 Pin.reach
  have O := (show Reach b l from T.1).lower Fb (Fv.trans VL)
  have R : Reach (f b) (f l) := P.keep _ _ _ (show Reach b l from T.1) (fun _ _ => ⟨bF,lF⟩)
  have V := R.lower Fv (VL.trans Fl)
  exact ⟨(T.2 (reach_trans O R)).antisymm Fl,V,fun h => Pin.trim hreg h V⟩

#print axioms anchored_origin_keeps_horizon
end LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorHorizon
