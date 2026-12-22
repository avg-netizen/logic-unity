import LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteHorizon

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteSeparators
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlainRows DotJointPinsReachLimitPivot DotJointPinsReachLimitAncestorTail
open DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitStopFrontier
open DotJointPinsReachLimitLocalOriginCap DotJointPinsReachLimitLocalFixedStamp
open DotJointPinsReachLimitRemoteHorizonCore DotJointPinsReachLimitPastStabilizes
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d p q t δ j r l : Ω} {n i : ℕ} {x y : ℕ → Ω}

open DotJointPinsReachLimitRemoteHorizon

include hreg in
theorem remote_capped_past_horizons_marked_under_drop {a₀ : Ω}
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (BP : b ≤ p) (Pr : p < r) (Rx : r ≤ x i) (Xj : x i < j) (Pin : PinnedFrom d b r)
    (Pa : p < a₀) (Ar : a₀ < r) (Origin : PinnedFrom d b a₀)
    (Past : ∀ z ≤ p, PinnedFrom d z a₀ → z ≤ b)
    (Stamps : ∀ v < r, p < v → PinnedFrom d b v → ∀ k, v ⋖ k → RelativeStamp b p v k)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach p (y i)) (Y : y i ≤ t)
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y) :
    ∀ v, p < v → v ≤ a₀ → Compatible d v a₀ → ∀ l, IsGreatest {z | Reach v z} l →
      DropControl d r n x y (fun f => l ≤ f l) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Cap := local_origin_cap hreg U A D B Earlier Rows BP Pr.le Rx Xj Pin
    e V s R Y C N Md Mark
  have Rj := Rx.trans_lt Xj
  have Mb := Pin.start hreg D BP Pr.le
  have Ma := Origin.active hreg Mb
  have Dp := D.low
  have Rv (v) (PV : p < v) (VR : v ≤ a₀) (R : Reach v a₀) : AnyMotion (o) d v :=
    (ChainActive.before hreg (.inr Ma) R (Dp.trans PV.le)).resolve_left (Dp.trans_lt PV).ne'
  have Bv (v) (PV : p < v) (VR : v ≤ a₀) (R : Reach v a₀) : PinnedFrom d b v :=
    Origin.trim hreg (BP.trans_lt PV) R
  have Root (v) (PV : p < v) (VR : v ≤ a₀) (Rv : Reach v a₀) : LocalMarker d v n x y := by
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
    have Q := Bv v PV VR Rv
    have KY := le_of_not_gt (K.2 ((VR.trans_lt Ar).trans_le (Rx.trans (e.shape.le _ s.le))))
    exact pivot_local_marker_of_fixed_stamp hreg U A D B Earlier Rows BP PV ((VR.trans Ar.le).trans Rx) Xj
      Q K KY (Stamps _ (VR.trans_lt Ar) PV Q _ K) e V s R Y C N Md Mark
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro PV VR Cv l Top
    have Vj := VR.trans_lt (Ar.trans Rj)
    have Act := Rv _ PV VR Cv.reach
    have rr := Cv.reach
    obtain ⟨roof,_,LJ,Room⟩ := A.room PV Vj
    have Lj := (Room _ PV le_rfl _ Top.1).trans_lt LJ
    have Lt := Lj.le.trans B
    rcases (reach_le (show Reach v l from Top.1)).eq_or_lt with rfl|Vl
    · exact DropControl.of_local (Root _ PV VR rr)
    by_cases H : ∃ w, p < w ∧ w < v ∧ Compatible d w v ∧ IsGreatest {z | Reach w z} l
    · obtain ⟨w,Wp,Wv,Cw,T⟩ := H
      exact ih _ Wv Wp (Wv.le.trans VR) (Cw.trans Cv) _ T
    have NC : ¬ReachCofinal v v := by
      intro Q
      obtain ⟨cut,_,cv,Tail⟩ := final_top_class hreg Top
        (fun w D WV z R => by
          by_cases W : p < w
          · exact ((Room _ W WV _ R).trans_lt LJ).le.trans B
          exact U.base.top.2 (reach_trans
            (Reach.lower U.base.top.1 (U.limit.1.trans D).le (WV.trans (Vj.le.trans B))) R)) Act.choose_spec.1
      obtain ⟨w,W,Wv,Rw,_,Ih⟩ := compatible_child_cofinal hreg U (Vj.le.trans B) Act Q _ (max_lt PV cv)
      exact H ⟨w,(le_max_left _ _).trans_lt W,Wv,⟨Wv.le,Rw,Ih⟩,
        Tail _ ((le_max_right _ _).trans_lt W) Rw⟩
    have Marker (z) (Z : Compatible d z v) (A' : AnyMotion (o) d z) : LocalMarker d z n x y := by
      by_cases Q : p < z
      · exact Root _ Q (Z.le.trans VR) (reach_trans Z.reach Cv.reach)
      have Zp := le_of_not_gt Q
      have Rpv : Reach p v := A.reach.lower PV.le Vj.le
      have Comp : Compatible d z p := ⟨Zp,Z.reach.lower Zp PV.le,
        fun a P => (Z.inherit _ P).trim hreg (P.lt.trans_le Zp) Rpv⟩
      exact ordinary_mark_implies_local (compatible_control_mark hreg Rows A.lt Comp A' e V s R Y Md Mark)
    exact remote_first_class_horizon hreg U e C PV Vj (BP.trans_lt PV) Act NC Top Vl Lj Lt
      (fun _ a b c R => (Room _ a b c R).trans_lt LJ)
      (fun a Pa P T => H ⟨a,Pa,P.lt,Compatible.origin hreg P,T⟩)
      (fun _ L => Earlier _ (L.trans Vj)) Rows Marker
      (fun _ Z P => Past _ Z (Cv.inherit _ P)) Cap
      (fun a Pa P L T => ih _ P.lt Pa (P.lt.le.trans VR) ((Compatible.origin hreg P).trans Cv) _ T)


include hreg in
/-- A remote failure excludes every sufficiently late earlier
reach horizon which separates the actual input from the output,
even if its source is not compatible with the remote point. -/
theorem remote_failure_excludes_late_separators
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (BP : b ≤ p) (Pr : p < r) (Rx : r ≤ x i) (Xj : x i < j) (Pin : PinnedFrom d b r)
    (Max : ∀ z ≤ p, PinnedFrom d z r → z ≤ b)
    (Stamps : ∀ v < r, p < v → PinnedFrom d b v → ∀ k, v ⋖ k → RelativeStamp b p v k)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach p (y i)) (Y : y i ≤ t)
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y) (Fail : ¬LocalMarker d r n x y) :
    ∃ cut < r, ∀ v, cut < v → v < r → Reach v (x i) → Reach v (y i) := by
  classical
  have Rj := Rx.trans_lt Xj
  obtain ⟨cut,Cr,Stable⟩ := eventually_no_larger_past_origin hreg U Earlier B Rj Pr D BP Max
  refine ⟨max p cut,max_lt Pr Cr,?_⟩
  intro v H Vr X
  have Pv := (le_max_left _ _).trans_lt H
  have Cv := (le_max_right _ _).trans_lt H
  have Vj := Vr.trans Rj
  obtain ⟨cap,_,CJ,Room⟩ := A.room Pv Vj
  obtain ⟨l,Top⟩ := bounded_reach_top (fun w R => ((Room _ Pv le_rfl _ R).trans_lt CJ).le)
  have XL := Top.2 X
  by_contra No
  have LY := lt_of_not_ge (fun H => No ((show Reach v l from Top.1).lower
    ((reach_le X).trans (e.shape.le _ s.le)) H))
  have PinV := Pin.trim hreg (BP.trans_lt Pv) (X.lower Vr.le Rx)
  obtain ⟨F,L,W⟩ := remote_capped_past_horizons_marked_under_drop hreg U A D B Earlier Rows
    BP Pr Rx Xj Pin Pv Vr PinV (Stable _ Cv Vr) Stamps e V s R Y C N Md Mark
    _ Pv le_rfl (Compatible.refl _ _) _ Top
  let G₀ := {l,y i} ∪ F
  apply Fail
  refine ⟨G₀,?_,?_⟩
  · intro z m
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m
    exacts [LY.trans (e.shape.right _ _ s le_rfl),e.shape.right _ _ s le_rfl,L _ m]
  intro G f Resp Pos I
  apply le_of_not_gt
  intro Drop
  have LL := W Resp Pos (Finset.subset_union_right.trans I) Drop
  have LY' := Pos.mono _ (I (by simp [G₀])) _ (I (by simp [G₀])) LY
  have FY := Resp.pin _ s.le (I (by simp [G₀]))
  exact XL.not_gt (LL.trans_lt (LY'.trans_eq FY))

#print axioms remote_capped_past_horizons_marked_under_drop
#print axioms remote_failure_excludes_late_separators
end LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteSeparators
