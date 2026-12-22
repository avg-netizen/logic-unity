import LogicUnity.CrossRepo.DotJointPinsReachLimitInputGraphCover
import LogicUnity.CrossRepo.DotJointPinsReachLimitFirstClassCollapse
import LogicUnity.CrossRepo.DotJointPinsReachLimitClosure

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteCollapse
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitLocalOriginCap DotJointPinsReachLimitRemoteHorizonCore
open DotJointPinsReachLimitFirstActualRemote DotJointPinsReachLimitFirstReachableRemote
open DotJointPinsReachLimitRemoteFrontier DotJointPinsReachLimitPastStabilizes
open DotJointPinsReachLimitClosure DotJointPinsReachLimitFirstClassCollapse DotJointPinsReachLimitPivot
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d p q t δ j r l : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- The first bad reachable remote point has a genuine earlier
reach parent that is marked on the same row. A bad copy then
collapses its *whole* horizon into the parent gap. -/
theorem first_reachable_remote_drop_collapses_entire_horizon
    (U : QuietObstruction q d t δ) (A : ReachParent p j) (B : j ≤ t)
    (e : E n x y) (s : i < n) (X : x i < j) (H : j ≤ y n)
    (Mark : SourceMark d p n x y)
    (F : NewRemoteInputClass d p r l n i x y) :
    ∃ v, p ≤ v ∧ ReachParent v r ∧ LocalMarker d v n x y ∧
      DropControl d r n x y (fun f => v < f r ∧ f l < r) := by
  classical
  have Rj := F.left.trans_lt X
  have Rp : Reach p r := A.reach.lower F.strict.le Rj.le
  obtain ⟨v,Pv,V⟩ := reach_parent_of_gap hreg Rp F.strict F.noncofinal
  have Mv : LocalMarker d v n x y := by
    rcases Pv.eq_or_lt with rfl|PV
    · exact ordinary_mark_implies_local Mark.here
    obtain ⟨b,BP,Pin⟩ := F.past
    exact F.earlier _ V.lt PV ⟨_,BP,Pin.trim hreg (BP.trans_lt PV) V.reach⟩
      (reach_trans V.reach F.inputReach)
  have Lj : l < j := lt_of_not_ge (fun H => A.gap _ F.strict Rj
    ((show Reach r l from F.top.1).lower Rj.le H))
  have Mv' := Mv
  obtain ⟨G,GL',GT⟩ := Mv'
  let X₀ := {v,r,l} ∪ G
  refine ⟨v,Pv,V,Mv,X₀,?_,?_⟩
  · intro z m
    simp only [X₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [V.lt.trans (Rj.trans_le H),Rj.trans_le H,Lj.trans_le H,GL' _ m]
  intro F' f Resp Pos I Drop
  have Fv := GT Resp Pos (Finset.subset_union_right.trans I)
  have Vr := Fv.trans_lt (Pos.mono _ (I (by simp [X₀])) _ (I (by simp [X₀])) V.lt)
  exact ⟨Vr,first_class_drop_collapses_horizon F.top.1 V.gap Pos
    (I (by simp [X₀])) (I (by simp [X₀])) Vr Drop⟩

include hreg in
theorem first_actual_remote_failure_requires_cofinal_past
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (X : x i < j) (R : Reach p (y i)) (Y : y i ≤ t)
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d) (M : SourceMark d p n x y)
    (F : FirstRemoteGeometry d p r l n i x y) :
    ∀ z < r, ∃ v, z < v ∧ v < r ∧ p < v ∧ PastInput d p v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro z Z
  by_contra No
  push Not at No
  have RJ := F.left.trans_lt X
  have Last (b) (B' : b ≤ p) (Mb : AnyMotion (o) d b) : LastAt b r := by
    apply pin_family_last hreg U Earlier B Mb RJ.le
    intro In
    obtain ⟨v,k,S,V,Bv,P⟩ := In.near _ (max_lt Z F.strict)
    exact No _ ((le_max_left _ _).trans_lt S) V ((le_max_right _ _).trans_lt S)
      ⟨b,B',Mb.choose_spec.1,Bv,k,P⟩
  obtain ⟨u,Q⟩ := pivot_from_least_source hreg Last D F.strict
  have Mu : LocalMarker d u n x y := by
    rcases Q.low.eq_or_lt with rfl|L
    · exact ordinary_mark_implies_local M.here
    exact F.earlier _ Q.high L (Q.site.resolve_left L.ne') 
  obtain ⟨b,BP,Pin⟩ := F.past
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder r
  have RY := F.left.trans (e.shape.le _ s.le)
  have RY' := RY.lt_of_ne (fun E => F.remote (E ▸ reach_refl _))
  have Kroof := (le_of_not_gt (K.2 RY')).trans_lt (e.shape.right _ _ s le_rfl)
  obtain ⟨Cap,CL,CT⟩ := local_origin_cap hreg U A D B Earlier Rows BP F.strict.le
    F.left X Pin e V s R Y C N Md M
  obtain ⟨W,WL,WT⟩ := Mu
  obtain ⟨D₀,DL,DT⟩ := Md
  let F₀ := {d,b,u,r,k} ∪ (Cap ∪ (W ∪ D₀))
  have Low (z) (m : z ∈ F₀) : z < y n := by
    simp only [F₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m|m|m
    exacts [(Pin.low.trans Pin.lt).trans (F.left.trans_lt ((e.shape.le _ s.le).trans_lt
      (e.shape.right _ _ s le_rfl))),Pin.lt.trans (F.left.trans_lt ((e.shape.le _ s.le).trans_lt
      (e.shape.right _ _ s le_rfl))),Q.high.trans (F.left.trans_lt ((e.shape.le _ s.le).trans_lt
      (e.shape.right _ _ s le_rfl))),F.left.trans_lt ((e.shape.le _ s.le).trans_lt
      (e.shape.right _ _ s le_rfl)),Kroof,CL _ m,WL _ m,DL _ m]
  have Fail := F.failed
  unfold LocalMarker at Fail
  push Not at Fail
  obtain ⟨G,f,Resp,Pos,I,Drop⟩ := Fail F₀ Low
  have Caps := CT Resp Pos (fun _ m => I (by simp [F₀,m])) Drop
  have FD := DT _ _ Resp (fun _ m => I (by simp [F₀,m]))
  have UF := WT Resp Pos (fun _ m => I (by simp [F₀,m]))
  have UR := UF.trans_lt (Pos.mono _ (I (by simp [F₀])) _ (I (by simp [F₀])) Q.high)
  have PD := Q.low.trans_lt UR
  have PB := (Pin.pin.choose_spec.pull (reach_refl _) Pin.lt K).map Pos
    (I (by simp [F₀])) (I (by simp [F₀])) (I (by simp [F₀]))
  have D' := FD.trans_lt (Pos.mono _ (I (by simp [F₀])) _ (I (by simp [F₀])) Pin.low)
  exact UR.not_ge (Q.last _ PD Drop ⟨f b,Caps.2,D',
    Pos.mono _ (I (by simp [F₀])) _ (I (by simp [F₀])) Pin.lt,_,PB⟩)

#print axioms first_reachable_remote_drop_collapses_entire_horizon
#print axioms first_actual_remote_failure_requires_cofinal_past
end LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteCollapse
