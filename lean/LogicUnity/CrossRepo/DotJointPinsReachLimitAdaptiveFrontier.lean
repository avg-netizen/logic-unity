import LogicUnity.CrossRepo.DotJointPinsReachLimitAdaptiveWindow
import LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteFrontier
import LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteSeparators
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitAdaptiveFrontier
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlainRows DotJointPinsReachLimitPivot
open DotJointPinsReachLimitLocalOriginCap DotJointPinsReachLimitLocalFixedStamp
open DotJointPinsReachLimitRemoteHorizonCore DotJointPinsReachLimitPastStabilizes
open DotJointPinsReachLimitMarkerWindow DotJointPinsReachLimitRemoteHorizon
open DotJointPinsReachLimitCoreReduction DotJointPinsReachLimitStampFrontier DotJointPinsReachLimitWindow
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {b d p q t δ j r l : Ω} {n i : ℕ} {x y : ℕ → Ω}

open DotJointPinsReachLimitAdaptiveWindow DotJointPinsReachLimitRemoteFrontier
open DotJointPinsReachLimitRemoteSeparators

/-- No point anchor is needed in the window controls.
The remote branch detects an actual row; absent an earlier
stamp failure, it has no late separating earlier reach horizon. -/
theorem gap_has_interior_adaptive_anchor_or_remote_separator_frontier (Gap : S < C) :
    ∃ q d t δ p j,
      δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧ EarlierSourceTests (o) d j t δ ∧
      ((∃ a < j, AnyMotion (o) d a ∧ InteriorE d a t δ ∧
        ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ) ∨
        ¬AdaptiveAnchors (o) d p j ∨
        ∃ r n i x y b l, RemoteMarkerFailure d p j t δ r n i x y ∧
          b ≤ p ∧ PinnedFrom d b r ∧ (∀ z ≤ p, PinnedFrom d z r → z ≤ b) ∧
          IsGreatest {z | Reach r z} l ∧
          ((∃ v k, p < v ∧ v < r ∧ PinnedFrom d b v ∧ v ⋖ k ∧ ¬PinStamp b v k) ∨
            ((l < x i ∨ (¬ReachCofinal r r ∧
              ¬∃ v, p < v ∧ v < r ∧ Compatible d v r ∧ IsGreatest {z | Reach v z} l)) ∧
               ∃ cut < r, ∀ v, cut < v → v < r → Reach v (x i) → Reach v (y i)))) := by
  classical
  obtain ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,F⟩ := gap_interior_or_adaptive_anchor_or_remote_row hreg Gap
  refine ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,?_⟩
  by_cases H : ∃ a < j, ¬Step a ∧ AnyMotion (o) d a ∧ ¬SourceRow (o) d a t δ
  · exact .inl (missing_row_has_first_interior hreg U B E H)
  have Rows (a) (V : a < j) (N : ¬Step a) (M : AnyMotion (o) d a) : SourceRow (o) d a t δ :=
    of_not_not fun F => H ⟨a,V,N,M,F⟩
  rcases F with I|A|R
  · exact .inl I
  · exact .inr (.inl A)
  obtain ⟨r,n,i,x,y,RF⟩ := actual_remote_failure R
  obtain ⟨b,l,Bp,Pin,Max,T,Which⟩ :=
    remote_failure_has_new_class_or_exterior_or_earlier_failure hreg U P M B E Rows RF
  refine .inr (.inr ⟨r,n,i,x,y,b,l,RF,Bp,Pin,Max,T,?_⟩)
  rcases Which with H|H
  · exact .inl H
  by_cases F : ∃ v k, p < v ∧ v < r ∧ PinnedFrom d b v ∧ v ⋖ k ∧ ¬PinStamp b v k
  · exact .inl F
  have St (v) (VR : v < r) (PV : p < v) (P : PinnedFrom d b v) (k) (K : v ⋖ k) :
      RelativeStamp b p v k :=
    pin_stamp_as_relative (of_not_not fun X => F ⟨v,k,PV,VR,P,K,X⟩)
  exact .inr ⟨H,remote_failure_excludes_late_separators hreg U P M B E Rows Bp RF.strict
    RF.left RF.below Pin Max St RF.row RF.roof RF.proper RF.reachable RF.right
    RF.above RF.openRoof RF.marked RF.base RF.failed⟩

#print axioms gap_has_interior_adaptive_anchor_or_remote_separator_frontier
end LogicUnity.CrossRepo.DotJointPinsReachLimitAdaptiveFrontier
