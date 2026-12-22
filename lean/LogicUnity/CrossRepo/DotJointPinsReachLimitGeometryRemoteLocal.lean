import LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteLocal
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryRemoteHorizonCore
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryPastStabilizes
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryOriginCap
import LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteSeparators
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryRemoteLocal
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlainRows DotJointPinsReachLimitPivot DotJointPinsReachLimitAncestorTail
open DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitStopFrontier
open DotJointPinsReachLimitLocalOriginCap DotJointPinsReachLimitLocalFixedStamp
open DotJointPinsReachLimitRemoteHorizonCore DotJointPinsReachLimitPastStabilizes
open DotJointPinsReachLimitRemoteLocal
open DotJointPinsReachLimitGeometryRemoteHorizonCore
open DotJointPinsReachLimitGeometryPastStabilizes
open DotJointPinsReachLimitGeometryOriginCap
open DotJointPinsReachLimitEarlyGeometry
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d p q t δ j r l : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
theorem remote_earlier_horizons_marked_under_drop_from_geometry
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (BP : b ≤ p) (Pr : p < r) (Rx : r ≤ x i) (Xj : x i < j) (Pin : PinnedFrom d b r)
    (Max : ∀ z ≤ p, PinnedFrom d z r → z ≤ b)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach p (y i)) (Y : y i ≤ t)
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y)
    (Markers : ∀ v < r, p < v → PinnedFrom d b v → LocalMarker d v n x y) :
    ∀ v, p < v → v < r → Compatible d v r → ∀ l, IsGreatest {z | Reach v z} l →
      DropControl d r n x y (fun f => l ≤ f l) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Cap := geometry_local_origin_cap hreg U A D B Earlier Rows BP Pr.le Rx Xj Pin
    e V s R Y C N Md Mark
  have Rj := Rx.trans_lt Xj
  have Mb := Pin.start hreg D BP Pr.le
  have Mr := Pin.active hreg Mb
  have Dp := D.low
  have Rv (v) (PV : p < v) (VR : v < r) (R : Reach v r) : AnyMotion (o) d v :=
    (ChainActive.before hreg (.inr Mr) R (Dp.trans PV.le)).resolve_left (Dp.trans_lt PV).ne'
  have Bv (v) (PV : p < v) (VR : v < r) (R : Reach v r) : PinnedFrom d b v :=
    Pin.trim hreg (BP.trans_lt PV) R
  have Root (v) (PV : p < v) (VR : v < r) (Rv : Reach v r) : LocalMarker d v n x y := by
    exact Markers _ VR PV (Bv _ PV VR Rv)
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro PV VR Cv l Top
    have Vj := VR.trans Rj
    have Act := Rv _ PV VR Cv.reach
    have rr := Cv.reach
    obtain ⟨roof,_,LJ,Room⟩ := A.room PV Vj
    have Lj := (Room _ PV le_rfl _ Top.1).trans_lt LJ
    have Lt := Lj.le.trans B
    rcases (reach_le (show Reach v l from Top.1)).eq_or_lt with rfl|Vl
    · exact DropControl.of_local (Root _ PV VR rr)
    by_cases H : ∃ w, p < w ∧ w < v ∧ Compatible d w v ∧ IsGreatest {z | Reach w z} l
    · obtain ⟨w,Wp,Wv,Cw,T⟩ := H
      exact ih _ Wv Wp (Wv.trans VR) (Cw.trans Cv) _ T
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
      · exact Root _ Q (Z.le.trans_lt VR) (reach_trans Z.reach Cv.reach)
      have Zp := le_of_not_gt Q
      have Rpv : Reach p v := A.reach.lower PV.le Vj.le
      have Comp : Compatible d z p := ⟨Zp,Z.reach.lower Zp PV.le,
        fun a P => (Z.inherit _ P).trim hreg (P.lt.trans_le Zp) Rpv⟩
      exact ordinary_mark_implies_local (compatible_control_mark hreg Rows A.lt Comp A' e V s R Y Md Mark)
    exact remote_first_class_horizon_from_rows hreg U e C PV Vj (BP.trans_lt PV) Act NC Top Vl Lj Lt
      (fun _ a b c R => (Room _ a b c R).trans_lt LJ)
      (fun a Pa P T => H ⟨a,Pa,P.lt,Compatible.origin hreg P,T⟩)
      Rows Marker
      (fun _ Z P => Max _ Z (Cv.inherit _ P)) Cap
      (fun a Pa P L T => ih _ P.lt Pa (P.lt.trans VR) ((Compatible.origin hreg P).trans Cv) _ T)

include hreg in
/-- A remote point needs no stamp when its actual input lies
inside its horizon and a strictly earlier compatible source
shares that horizon. The output is beyond that
horizon and therefore cannot map back inside it. -/
theorem remote_shared_marker_inside_horizon_from_geometry
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (BP : b ≤ p) (Pr : p < r) (Rx : r ≤ x i) (Xj : x i < j) (Pin : PinnedFrom d b r)
    (Max : ∀ z ≤ p, PinnedFrom d z r → z ≤ b)
    (Shared : ∃ v, p < v ∧ v < r ∧ Compatible d v r ∧ IsGreatest {z | Reach v z} l)
    (Top : IsGreatest {z | Reach r z} l) (XL : x i ≤ l)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach p (y i)) (Y : y i ≤ t)
    (Remote : ¬Reach r (y i))
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y)
    (Markers : ∀ v < r, p < v → PinnedFrom d b v → LocalMarker d v n x y) :
    LocalMarker d r n x y := by
  classical
  have Ly := lt_of_not_ge (fun H => Remote ((show Reach r l from Top.1).lower
    (Rx.trans (e.shape.le _ s.le)) H))
  obtain ⟨v,Pv,Vr,Cv,Tv⟩ := Shared
  obtain ⟨F,L,W⟩ := remote_earlier_horizons_marked_under_drop_from_geometry hreg U A D B Earlier Rows
    BP Pr Rx Xj Pin Max e V s R Y C N Md Mark Markers _ Pv Vr Cv _ Tv
  let G₀ := {l,y i} ∪ F
  refine ⟨G₀,?_,?_⟩
  · intro z m
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m
    exacts [Ly.trans (e.shape.right _ _ s le_rfl),e.shape.right _ _ s le_rfl,L _ m]
  intro G f Resp Pos I
  apply le_of_not_gt
  intro Drop
  have LL := W Resp Pos (Finset.subset_union_right.trans I) Drop
  have Ly' := Pos.mono _ (I (by simp [G₀])) _ (I (by simp [G₀])) Ly
  have FY := Resp.pin _ s.le (I (by simp [G₀]))
  exact XL.not_gt (LL.trans_lt (Ly'.trans_eq FY))

include hreg in
/-- An intrinsically flexible remote point needs no stamp when
its actual input lies in the same reach class: use a strictly
earlier compatible source's horizon. The output is beyond that
horizon and therefore cannot map back inside it. -/
theorem remote_cofinal_marker_inside_horizon_from_geometry
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (BP : b ≤ p) (Pr : p < r) (Rx : r ≤ x i) (Xj : x i < j) (Pin : PinnedFrom d b r)
    (Max : ∀ z ≤ p, PinnedFrom d z r → z ≤ b)
    (Q : ReachCofinal r r) (Top : IsGreatest {z | Reach r z} l) (XL : x i ≤ l)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach p (y i)) (Y : y i ≤ t)
    (Remote : ¬Reach r (y i))
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y)
    (Markers : ∀ v < r, p < v → PinnedFrom d b v → LocalMarker d v n x y) :
    LocalMarker d r n x y := by
  classical
  have dR := Pin.low.trans Pin.lt
  have Rj := Rx.trans_lt Xj
  have Mr := Pin.active hreg (Pin.start hreg D BP Pr.le)
  have Room (v) (Dv : d < v) (Vr : v ≤ r) (w) (W : Reach v w) :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans Dv).le (Vr.trans (Rj.le.trans B))) W)
  obtain ⟨cut,_,cr,Tail⟩ := final_top_class hreg Top Room dR
  obtain ⟨v,V₀,Vr,Rv,_,I⟩ := compatible_child_cofinal hreg U (Rj.le.trans B) Mr Q _ (max_lt Pr cr)
  have Pv := (le_max_left _ _).trans_lt V₀
  have Cv : Compatible d v r := ⟨Vr.le,Rv,I⟩
  exact remote_shared_marker_inside_horizon_from_geometry hreg U A D B Earlier Rows BP Pr Rx Xj Pin Max
    ⟨v,Pv,Vr,Cv,Tail _ ((le_max_right _ _).trans_lt V₀) Rv⟩ Top XL e V s R Y Remote C N Md Mark Markers

include hreg in
theorem remote_capped_past_horizons_marked_under_drop_from_geometry {a₀ : Ω}
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (BP : b ≤ p) (Pr : p < r) (Rx : r ≤ x i) (Xj : x i < j) (Pin : PinnedFrom d b r)
    (Pa : p < a₀) (Ar : a₀ < r) (Origin : PinnedFrom d b a₀)
    (Past : ∀ z ≤ p, PinnedFrom d z a₀ → z ≤ b)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach p (y i)) (Y : y i ≤ t)
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y)
    (Markers : ∀ v < r, p < v → PinnedFrom d b v → LocalMarker d v n x y) :
    ∀ v, p < v → v ≤ a₀ → Compatible d v a₀ → ∀ l, IsGreatest {z | Reach v z} l →
      DropControl d r n x y (fun f => l ≤ f l) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Cap := geometry_local_origin_cap hreg U A D B Earlier Rows BP Pr.le Rx Xj Pin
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
    exact Markers _ (VR.trans_lt Ar) PV (Bv _ PV VR Rv)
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
    exact remote_first_class_horizon_from_rows hreg U e C PV Vj (BP.trans_lt PV) Act NC Top Vl Lj Lt
      (fun _ a b c R => (Room _ a b c R).trans_lt LJ)
      (fun a Pa P T => H ⟨a,Pa,P.lt,Compatible.origin hreg P,T⟩)
      Rows Marker
      (fun _ Z P => Past _ Z (Cv.inherit _ P)) Cap
      (fun a Pa P L T => ih _ P.lt Pa (P.lt.le.trans VR) ((Compatible.origin hreg P).trans Cv) _ T)


include hreg in
/-- A remote failure excludes every sufficiently late earlier
reach horizon which separates the actual input from the output,
even if its source is not compatible with the remote point. -/
theorem remote_failure_excludes_late_separators_from_geometry
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (BP : b ≤ p) (Pr : p < r) (Rx : r ≤ x i) (Xj : x i < j) (Pin : PinnedFrom d b r)
    (Max : ∀ z ≤ p, PinnedFrom d z r → z ≤ b)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach p (y i)) (Y : y i ≤ t)
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y)
    (Markers : ∀ v < r, p < v → PinnedFrom d b v → LocalMarker d v n x y)
    (Fail : ¬LocalMarker d r n x y) :
    ∃ cut < r, ∀ v, cut < v → v < r → Reach v (x i) → Reach v (y i) := by
  classical
  have Rj := Rx.trans_lt Xj
  obtain ⟨cut,Cr,Stable⟩ := eventually_no_larger_past_origin_geometry hreg U Earlier B Rj Pr D BP Max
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
  obtain ⟨F,L,W⟩ := remote_capped_past_horizons_marked_under_drop_from_geometry hreg U A D B Earlier Rows
    BP Pr Rx Xj Pin Pv Vr PinV (Stable _ Cv Vr) e V s R Y C N Md Mark Markers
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

#print axioms remote_failure_excludes_late_separators_from_geometry
end LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryRemoteLocal
