import LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteLocal
import LogicUnity.CrossRepo.DotJointPinsReachLimitSemanticWindow
import LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteFrontier

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitFirstActualRemote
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

structure FirstRemoteGeometry (d p r l : Ω) (n i : ℕ) (x y : ℕ → Ω) : Prop where
  strict : p < r
  left : r ≤ x i
  past : PastInput d p r
  failed : ¬LocalMarker d r n x y
  remote : ¬Reach r (y i)
  earlier : ∀ v < r, p < v → PastInput d p v → LocalMarker d v n x y
  top : IsGreatest {z | Reach r z} l
  classBreak : l < x i ∨ (¬ReachCofinal r r ∧
    ¬∃ v, p < v ∧ v < r ∧ Compatible d v r ∧ IsGreatest {z | Reach v z} l)
  noSeparator : ∃ cut < r, ∀ v, cut < v → v < r → Reach v (x i) → Reach v (y i)

include hreg in
/-- The first actual past-marker failure has no separating
earlier horizon. Earlier local markers are obtained by minimality
of that failure on the same row. No fixed stamp is requested
at any earlier point. -/
theorem first_actual_remote_geometry
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (Xj : x i < j) (R : Reach p (y i)) (Y : y i ≤ t)
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d) (Mark : SourceMark d p n x y)
    (NoEscape : ¬SourceEscape (o) d j n x y i)
    (Fail : ∃ v, p < v ∧ v ≤ x i ∧ PastInput d p v ∧ ¬LocalMarker d v n x y) :
    ∃ r l, FirstRemoteGeometry d p r l n i x y := by
  classical
  obtain ⟨r,⟨Pr,Rx,Past,No⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {v | p < v ∧ v ≤ x i ∧ PastInput d p v ∧ ¬LocalMarker d v n x y} Fail
  have Rj := Rx.trans_lt Xj
  have Old (v) (VR : v < r) (PV : p < v) (P : PastInput d p v) : LocalMarker d v n x y :=
    of_not_not (fun H => Min _ ⟨PV,VR.le.trans Rx,P,H⟩ VR)
  obtain ⟨b,BP,Pin,Max⟩ := greatest_past_origin hreg Pr Past
  have Mr := Pin.active hreg (Pin.start hreg D BP Pr.le)
  have EarlierMark (v) (VR : v < r) (PV : p < v) (P : PinnedFrom d b v) :
      LocalMarker d v n x y := Old _ VR PV ⟨b,BP,P⟩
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
  refine ⟨r,l,Pr,Rx,Past,No,Remote,Old,Top,?_,?_⟩
  · rcases le_or_gt (x i) l with XL|XL
    · refine .inr ⟨?_,?_⟩
      · intro Q
        exact No (remote_cofinal_marker_inside_horizon_from_local hreg U A D B Earlier Rows
          BP Pr Rx Xj Pin Max Q Top XL e V s R Y Remote C N Md Mark EarlierMark)
      intro Shared
      exact No (remote_shared_marker_inside_horizon_from_local hreg U A D B Earlier Rows
        BP Pr Rx Xj Pin Max Shared Top XL e V s R Y Remote C N Md Mark EarlierMark)
    exact .inl XL
  exact remote_failure_excludes_late_separators_from_local hreg U A D B Earlier Rows
    BP Pr Rx Xj Pin Max e V s R Y C N Md Mark EarlierMark No

#print axioms first_actual_remote_geometry
end LogicUnity.CrossRepo.DotJointPinsReachLimitFirstActualRemote
