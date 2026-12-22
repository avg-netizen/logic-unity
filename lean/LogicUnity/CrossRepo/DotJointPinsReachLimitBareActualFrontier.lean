import LogicUnity.CrossRepo.DotJointPinsReachLimitBareWindow
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryFirstActualRemote
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInterior
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryOriginCap
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitBareActualFrontier
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitClosure DotJointPinsReachLimitHeight
open DotJointPinsReachLimitWindow DotJointPinsReachLimitNonstepStopRepair DotJointPinsReachLimitCoreReduction
open DotJointPinsReachLimitLocalCover
open DotJointPinsReachLimitMarkerWindow DotJointPinsReachLimitAdaptiveCover DotJointPinsReachLimitAdaptiveWindow
open DotJointPinsReachLimitSemanticWindow DotJointPinsReachLimitFirstActualRemote
open DotJointPinsReachLimitCeilingTest DotJointPinsReachLimitPlan DotJointPinsReachLimitAncestorTail
open DotJointPinsReachLimitStopFrontier DotJointPinsReachLimitLocalOriginCap
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {d q t δ j p v c r u a w : Ω}

open DotJointPinsReachLimitActualWindow

open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitEarlyGeometry
open DotJointPinsReachLimitGeometryInterior DotJointPinsReachLimitGeometryOriginCap

open DotJointPinsReachLimitBareWindow DotJointPinsReachLimitGeometryFirstActualRemote
theorem gap_has_first_actual_remote_frontier_bare (Gap : S < C) :
    ∃ q d t δ p j,
      δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧ EarlierSourceGeometry (o) d j t δ ∧
      ((∃ a < j, AnyMotion (o) d a ∧ InteriorE d a t δ ∧
        ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ) ∨
        ¬AgreementSupply (o) d p j t δ ∨
        ∃ r l n i x y, E n x y ∧ y n < δ ∧ i < n ∧ x i < j ∧ y i ≤ t ∧
          Reach p (y i) ∧ j ≤ y n ∧ (j < y n ∨ ¬Step j) ∧
          Marked (Response n x y E E) (y n) d d ∧ SourceMark d p n x y ∧
          ¬SourceEscape (o) d j n x y i ∧ FirstRemoteGeometry d p r l n i x y) := by
  classical
  obtain ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,F⟩ := gap_interior_or_actual_agreement_or_remote_bare hreg Gap
  refine ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,?_⟩
  by_cases H : ∃ a < j, ¬Step a ∧ AnyMotion (o) d a ∧ ¬SourceRow (o) d a t δ
  · exact .inl (missing_row_has_first_interior_geometry hreg U B E H)
  have Rows (a) (V : a < j) (N : ¬Step a) (M : AnyMotion (o) d a) : SourceRow (o) d a t δ :=
    of_not_not fun F => H ⟨a,V,N,M,F⟩
  rcases F with I|A|R
  · exact .inl I
  · exact .inr (.inl A)
  unfold LocalRemoteOrEscape at R
  push Not at R
  obtain ⟨c,r,Pivot,CJ,n,i,x,y,e,V,s,Rx,Xj,Y,R,Remote,H,N,Md,Mark,NoM,NoEsc⟩ := R
  have Pstrict := Pivot.low.lt_of_ne (fun E => Remote (E ▸ R))
  have In : PastInput d p r := Pivot.site.resolve_left Pstrict.ne'
  obtain ⟨v,l,T⟩ := first_actual_remote_bare_geometry hreg U P M B E Rows e V s Xj R Y H N Md Mark
    NoEsc ⟨r,Pstrict,Rx,In,NoM⟩
  exact .inr (.inr ⟨v,l,n,i,x,y,e,V,s,Xj,Y,R,H,N,Md,Mark,NoEsc,T⟩)

#print axioms gap_has_first_actual_remote_frontier_bare
end LogicUnity.CrossRepo.DotJointPinsReachLimitBareActualFrontier
