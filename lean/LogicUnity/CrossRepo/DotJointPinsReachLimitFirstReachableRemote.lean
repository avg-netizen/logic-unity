import LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteInputReach
import LogicUnity.CrossRepo.DotJointPinsReachLimitReachableRepair
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitFirstReachableRemote
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlainRows DotJointPinsReachLimitPivot
open DotJointPinsReachLimitLocalOriginCap DotJointPinsReachLimitFirstClassAnchor
open DotJointPinsReachLimitRemoteLocal DotJointPinsReachLimitPastStabilizes
open DotJointPinsReachLimitSemanticWindow DotJointPinsReachLimitRemoteFrontier
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d p q t δ j r l : Ω} {n i : ℕ} {x y : ℕ → Ω}

open DotJointPinsReachLimitRemoteInputReach DotJointPinsReachLimitReachablePivot

structure NewRemoteInputClass (d p r l : Ω) (n i : ℕ) (x y : ℕ → Ω) : Prop where
  strict : p < r
  left : r ≤ x i
  past : PastInput d p r
  failed : ¬LocalMarker d r n x y
  remote : ¬Reach r (y i)
  inputReach : Reach r (x i)
  earlier : ∀ v < r, p < v → PastInput d p v → Reach v (x i) → LocalMarker d v n x y
  top : IsGreatest {z | Reach r z} l
  newClass : ¬∃ v, p < v ∧ v < r ∧ Compatible d v r ∧ IsGreatest {z | Reach v z} l
  noncofinal : ¬ReachCofinal r r

include hreg in
/-- The first past-marker failure among sources reaching the
actual input is a new reach class. The earlier marker
obligation is confined to the same input graph, and no
fixed-origin stamp or exterior pivot is used. -/
theorem first_remote_reaching_input_is_new_class
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (Xj : x i < j) (R : Reach p (y i)) (Y : y i ≤ t)
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d) (Mark : SourceMark d p n x y)
    (NoEscape : ¬SourceEscape (o) d j n x y i)
    (Fail : ∃ v, p < v ∧ Reach v (x i) ∧ PastInput d p v ∧ ¬LocalMarker d v n x y) :
    ∃ r l, NewRemoteInputClass d p r l n i x y := by
  classical
  obtain ⟨r,⟨Pr,RX,Past,No⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {v | p < v ∧ Reach v (x i) ∧ PastInput d p v ∧ ¬LocalMarker d v n x y} Fail
  have Rx := reach_le RX
  have Rj := Rx.trans_lt Xj
  have Old (v) (VR : v < r) (PV : p < v) (P : PastInput d p v) (R : Reach v (x i)) : LocalMarker d v n x y :=
    of_not_not (fun H => Min _ ⟨PV,R,P,H⟩ VR)
  obtain ⟨b,BP,Pin,Max⟩ := greatest_past_origin hreg Pr Past
  have Mr := Pin.active hreg (Pin.start hreg D BP Pr.le)
  have EarlierMark (v) (VR : v < r) (PV : p < v) (P : PinnedFrom d b v) (R : Reach v (x i)) :
      LocalMarker d v n x y := Old _ VR PV ⟨b,BP,P⟩ R
  have Remote : ¬Reach r (y i) := by
    intro Ra
    by_cases N : Step r
    · have E := (reach_le Ra).eq_or_lt.resolve_right (fun H => no_step_of_reach Ra H N)
      have X : x i = r := ((e.shape.le _ s.le).trans_eq E.symm).antisymm Rx
      exact No <| ordinary_mark_implies_local ⟨{y i},by simpa using e.shape.right _ _ s le_rfl,
        fun G f Q I => ((congrArg f E).trans
          ((Q.pin _ s.le (I (Finset.mem_singleton_self _))).trans X)).ge⟩
    rcases Rows _ Rj N Mr e V s (reach_le Ra) Y Ra Md with ⟨M,_⟩|Escape
    · exact No (ordinary_mark_implies_local M.here)
    obtain ⟨a,L,P,N⟩ := Escape.unmarked
    exact NoEscape ⟨Escape.step,Escape.active,a,L.trans Rj.le,P,N⟩
  obtain ⟨cap,_,CJ,Room⟩ := A.room Pr Rj
  obtain ⟨l,Top⟩ := bounded_reach_top (fun w R => ((Room _ Pr le_rfl _ R).trans_lt CJ).le)
  have XL := Top.2 RX
  refine ⟨r,l,Pr,Rx,Past,No,Remote,RX,Old,Top,?_,?_⟩
  · intro Shared
    exact No (remote_shared_marker_for_reachable_inputs hreg U A D B Earlier Rows
      BP Pr Rx Xj Pin Max Shared Top XL e V s R Y Remote C N Md Mark EarlierMark)
  intro Q
  exact No (remote_cofinal_marker_for_reachable_inputs hreg U A D B Earlier Rows
    BP Pr Rx Xj Pin Max Q Top XL e V s R Y Remote C N Md Mark EarlierMark)

#print axioms first_remote_reaching_input_is_new_class
end LogicUnity.CrossRepo.DotJointPinsReachLimitFirstReachableRemote
