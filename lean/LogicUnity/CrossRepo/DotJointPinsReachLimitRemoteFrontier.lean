import LogicUnity.CrossRepo.DotJointPinsReachLimitMarkerWindow
import LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteHorizon

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteFrontier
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

structure RemoteMarkerFailure (d p j t δ : Ω) (r : Ω) (n i : ℕ) (x y : ℕ → Ω) : Prop where
  strict : p < r
  past : ∃ b ≤ p, PinnedFrom d b r
  row : E n x y
  roof : y n < δ
  proper : i < n
  left : r ≤ x i
  below : x i < j
  right : y i ≤ t
  reachable : Reach p (y i)
  remote : ¬Reach r (y i)
  above : j ≤ y n
  openRoof : j < y n ∨ ¬Step j
  marked : Marked (Response n x y E E) (y n) d d
  base : SourceMark d p n x y
  failed : ¬LocalMarker d r n x y

theorem actual_remote_failure (H : ¬LocalRemoteSupply d p j t δ) :
    ∃ r n i x y, RemoteMarkerFailure d p j t δ r n i x y := by
  classical
  unfold LocalRemoteSupply at H
  push Not at H
  obtain ⟨c,r,Pivot,CJ,n,i,x,y,e,V,s,L,B,Y,R,No,Hroof,N,M,Mark,F⟩ := H
  have Strict := Pivot.low.lt_of_ne (fun e => No (e ▸ R))
  exact ⟨r,n,i,x,y,Strict,Pivot.site.resolve_left Strict.ne',e,V,s,L,B,Y,R,No,Hroof,N,M,Mark,F⟩

include hreg in
theorem remote_failure_has_new_class_or_exterior_or_earlier_failure
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (F : RemoteMarkerFailure d p j t δ r n i x y) :
    ∃ b l, b ≤ p ∧ PinnedFrom d b r ∧ (∀ z ≤ p, PinnedFrom d z r → z ≤ b) ∧
      IsGreatest {z | Reach r z} l ∧
      ((∃ v k, p < v ∧ v < r ∧ PinnedFrom d b v ∧ v ⋖ k ∧ ¬PinStamp b v k) ∨
        l < x i ∨ (¬ReachCofinal r r ∧
          ¬∃ v, p < v ∧ v < r ∧ Compatible d v r ∧ IsGreatest {z | Reach v z} l)) := by
  classical
  obtain ⟨b,BP,Pin,Max⟩ := greatest_past_origin hreg F.strict F.past
  have Rj := F.left.trans_lt F.below
  obtain ⟨cap,_,CJ,Room⟩ := A.room F.strict Rj
  obtain ⟨l,Top⟩ := bounded_reach_top (fun w R => ((Room _ F.strict le_rfl _ R).trans_lt CJ).le)
  refine ⟨b,l,BP,Pin,Max,Top,?_⟩
  by_cases H : ∃ v k, p < v ∧ v < r ∧ PinnedFrom d b v ∧ v ⋖ k ∧ ¬PinStamp b v k
  · exact .inl H
  have Stamps (v) (VR : v < r) (PV : p < v) (P : PinnedFrom d b v) (k) (K : v ⋖ k) :
      RelativeStamp b p v k := pin_stamp_as_relative (of_not_not (fun X => H ⟨v,k,PV,VR,P,K,X⟩))
  right
  rcases le_or_gt (x i) l with XL|XL
  · refine .inr ⟨?_,?_⟩
    · intro Q
      exact F.failed (remote_cofinal_marker_inside_horizon hreg U A D B Earlier Rows
        BP F.strict F.left F.below Pin Max Stamps Q Top XL F.row F.roof F.proper
        F.reachable F.right F.remote F.above F.openRoof F.marked F.base)
    intro Shared
    exact F.failed (remote_shared_marker_inside_horizon hreg U A D B Earlier Rows
      BP F.strict F.left F.below Pin Max Stamps Shared Top XL F.row F.roof F.proper
      F.reachable F.right F.remote F.above F.openRoof F.marked F.base)
  exact .inl XL

/-- For the remote branch, a gap now requires a concrete
earlier stamp failure, a proper input beyond the horizon, or a
first compatible reach class. No stamp at the remote point
itself is postulated in the shared-class in-horizon case. -/
theorem gap_has_interior_anchor_or_concrete_remote_frontier (Gap : S < C) :
    ∃ q d t δ p j,
      δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧ EarlierSourceTests (o) d j t δ ∧
      ((∃ a < j, AnyMotion (o) d a ∧ InteriorE d a t δ ∧
        ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ) ∨
        ¬StrongAnchors (o) d p j ∨
        ∃ r n i x y b l, RemoteMarkerFailure d p j t δ r n i x y ∧
          b ≤ p ∧ PinnedFrom d b r ∧ (∀ z ≤ p, PinnedFrom d z r → z ≤ b) ∧
          IsGreatest {z | Reach r z} l ∧
          ((∃ v k, p < v ∧ v < r ∧ PinnedFrom d b v ∧ v ⋖ k ∧ ¬PinStamp b v k) ∨
            l < x i ∨ (¬ReachCofinal r r ∧
              ¬∃ v, p < v ∧ v < r ∧ Compatible d v r ∧ IsGreatest {z | Reach v z} l))) := by
  classical
  obtain ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,F⟩ := gap_interior_or_strong_anchor_or_remote_row hreg Gap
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
  exact .inr (.inr ⟨r,n,i,x,y,b,l,RF,Bp,Pin,Max,T,Which⟩)

#print axioms actual_remote_failure
#print axioms remote_failure_has_new_class_or_exterior_or_earlier_failure
#print axioms gap_has_interior_anchor_or_concrete_remote_frontier
end LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteFrontier
