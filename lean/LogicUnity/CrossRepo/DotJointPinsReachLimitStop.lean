import LogicUnity.CrossRepo.DotJointPinsReachLimitWindow
import LogicUnity.CrossRepo.DotJointPinsReachLimitOrigins

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitStop
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitHeight DotJointPinsReachLimitOrigins DotJointPinsReachLimitWindow
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ j p v c : Ω}

/-- A missing stop cannot be explained by an unbounded sequence of
separate ceilings approaching the window's child. One fixed smaller
ceiling supports pin ancestry of every finite length. -/
theorem missing_stop_below_one_ceiling (U : QuietObstruction q d t δ)
    (A : ReachParent p j) (L : d ≤ p) (B : j ≤ t) (S : j ≤ c)
    (N : j < c ∨ ¬Step j) (M : AnyMotion (o) d v) (g : p < v) (X : v < j)
    (Fail : ¬ChainStop d p v c) :
    ∃ l, v ≤ l ∧ l < j ∧ ∀ n, ∃ w ≤ l, PinHeight (o) d n w := by
  obtain ⟨l,vl,lj,T⟩ := A.room g X
  refine ⟨l,vl,lj,?_⟩
  intro n
  induction n with
  | zero => exact ⟨v,vl,.root M⟩
  | succ n ih =>
    by_contra Z
    obtain ⟨w,W,H⟩ := ih
    obtain ⟨F,FL,_,_,FT⟩ := extra_link_test hreg U B S N H (W.trans_lt lj)
    apply Fail
    refine ⟨F,FL,?_⟩
    intro G s f I P R
    apply le_of_not_gt
    intro g'
    have M' := (ChainActive.before hreg (.inr M) R
      (L.trans g'.le)).resolve_left (L.trans_lt g').ne'
    obtain ⟨Y,R'⟩ := FT I P M'
    exact Z ⟨_,T _ g' (reach_le R) _ R',Y⟩

theorem missing_stop_many_actual_origins (U : QuietObstruction q d t δ)
    (A : ReachParent p j) (L : d ≤ p) (B : j ≤ t) (S : j ≤ c)
    (N : j < c ∨ ¬Step j) (M : AnyMotion (o) d v) (g : p < v) (X : v < j)
    (Fail : ¬ChainStop d p v c) :
    ∃ l, v ≤ l ∧ l < j ∧
      ∀ n, ∃ w ≤ l, ∃ T : Finset Ω, T.card = n ∧ ∀ a ∈ T, PinnedFrom d a w := by
  obtain ⟨l,vl,lj,H⟩ := missing_stop_below_one_ceiling hreg U A L B S N M g X Fail
  exact ⟨l,vl,lj,fun n => (H n).elim (fun w ⟨W,P⟩ => ⟨w,W,PinHeight.has_origin_set hreg P⟩)⟩

/-- Explicit criterion for the stop component of a generalized window.
It is local to ceilings below that window, not a restriction on Ω. -/
theorem active_stops_of_local_height_bounds (U : QuietObstruction q d t δ)
    (A : ReachParent p j) (L : ChainActive (o) d p) (B : j ≤ t)
    (H : ∀ l < j, ∃ n, ∀ w ≤ l, ¬PinHeight (o) d n w) :
    ActiveStops (o) d p j := by
  intro v c g X M S N
  rcases g.eq_or_lt with rfl|g
  · exact ChainStop.base _ _ _
  by_contra F
  have M' := M.resolve_left (L.low.trans_lt g).ne'
  obtain ⟨l,_,lj,T⟩ := missing_stop_below_one_ceiling hreg U A L.low B S N M' g X F
  obtain ⟨n,N⟩ := H _ lj
  obtain ⟨w,W,Y⟩ := T n
  exact N _ W Y

#print axioms missing_stop_below_one_ceiling
#print axioms missing_stop_many_actual_origins
#print axioms active_stops_of_local_height_bounds

end LogicUnity.CrossRepo.DotJointPinsReachLimitStop

