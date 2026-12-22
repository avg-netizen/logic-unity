import LogicUnity.CrossRepo.DotJointPinsReachLimitSiteFreeBand
import LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteLocal

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitHorizonResponse
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitLocalOriginCap DotJointPinsReachLimitRemoteHorizonCore
open DotJointPinsReachLimitRemoteLocal DotJointPinsReachLimitPastStabilizes
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d p q r t δ j l : Ω} {n i : ℕ} {x y : ℕ → Ω}

def ResponseBound (d a : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ a ≤ f a

theorem drop_control_supplies_response_bound
    (Fail : ¬LocalMarker d r n x y)
    (Test : DropControl d r n x y (fun f => l ≤ f l)) :
    ResponseBound d l n x y := by
  classical
  obtain ⟨A,AL,AT⟩ := Test
  unfold LocalMarker at Fail
  push Not at Fail
  intro F L
  obtain ⟨G,f,R,P,I,D⟩ := Fail (A ∪ F) (fun _ m =>
    (Finset.mem_union.mp m).elim (AL _) (L _))
  have S : F ⊆ G := Finset.subset_union_right.trans I
  have PR := P.restrict S
  exact ⟨f,⟨PR.mono,fun _ m => R.fix _ (S m),fun _ L m => R.pin _ L (S m),
    PR.bound,PR.keep⟩,PR,AT R P (Finset.subset_union_left.trans I) D⟩

include hreg in
/-- Individual row comparisons only need an available response
at the floor, not that every admissible response marks it. -/
theorem pin_from_available_floor_response
    (U : QuietObstruction q d t δ) (s : i < n) (h : d ≤ y i) (Y : y i ≤ t)
    (P : ResponseBound d r n x y) (S : ChainStop d r (x i) (y n))
    (T : AnchorTest d r l a) (A : a < y n)
    {F : Finset Ω} (L : ∀ z ∈ F, z < y n)
    (Wy : y i < y n) :
    ∃ f, Response n x y E E F f ∧ l ≤ f l := by
  classical
  obtain ⟨B,BL,BT⟩ := T
  obtain ⟨A',AL,AT⟩ := S
  let G := {d,y i} ∪ (B ∪ (A' ∪ F))
  have I : F ⊆ G := fun _ m => by simp [G,m]
  have Z : y i ∈ G := by simp [G]
  obtain ⟨f,Resp,Pos,M⟩ := P G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m|m|m
    exacts [h.trans_lt Wy,Wy,(BL _ m).trans_lt A,AL _ m,L _ m])
  have Fd : Reach (f d) (x i) := (Resp.pin _ s.le Z) ▸ Pos.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower h Y) (fun _ _ => ⟨by simp [G],Z⟩)
  have P' := Pos.restrict I
  refine ⟨f,⟨P'.mono,fun _ m => Resp.fix _ (I m),fun _ L m => Resp.pin _ L (I m),P'.bound,P'.keep⟩,
    BT (fun _ m => by simp [G,m]) Pos (AT (fun _ m => by simp [G,m]) Pos Fd) M⟩

include hreg in
/-- If the first remote point fails to mark but a compatible
earlier source has the same horizon, the horizon is still an
available floor for every finite test, also in the exterior
case. The new floor can lie strictly beyond the pivot. -/
theorem shared_horizon_is_an_available_floor
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (BP : b ≤ p) (Pr : p < r) (Rx : r ≤ x i) (Xj : x i < j) (Pin : PinnedFrom d b r)
    (Max : ∀ z ≤ p, PinnedFrom d z r → z ≤ b)
    (Shared : ∃ v, p < v ∧ v < r ∧ Compatible d v r ∧ IsGreatest {z | Reach v z} l)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach p (y i)) (Y : y i ≤ t)
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y)
    (Markers : ∀ v < r, p < v → PinnedFrom d b v → LocalMarker d v n x y)
    (Fail : ¬LocalMarker d r n x y) : ResponseBound d l n x y := by
  obtain ⟨v,Pv,Vr,Cv,Tv⟩ := Shared
  exact drop_control_supplies_response_bound Fail (
    remote_earlier_horizons_marked_under_drop_from_local hreg U A D B Earlier Rows BP Pr Rx Xj
      Pin Max e V s R Y C N Md Mark Markers _ Pv Vr Cv _ Tv)

#print axioms drop_control_supplies_response_bound
#print axioms pin_from_available_floor_response
#print axioms shared_horizon_is_an_available_floor
end LogicUnity.CrossRepo.DotJointPinsReachLimitHorizonResponse
