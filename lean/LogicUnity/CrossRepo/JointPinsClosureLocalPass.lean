import LogicUnity.CrossRepo.JointPinsClosureLocalRise

/-!
# Controlling the image of a rising source below κ

For every endpoint in the earlier normalization and strict-increase
lemmas, l ≤ y n < κ. A-R2370 therefore applies even at l = y n.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {n : ℕ} {m s : Ω} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)
variable {α β χ : Ω}
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryWindow
  DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanLower DotJointPinsReachLimitPlanPinnedFix
  DotJointPinsReachLimitRowsOnlyRepair DotJointPinsReachLimitRowsOnlyLeastCase
  DotJointPinsReachLimitAncestralRestore DotJointPinsReachLimitMovingWindow
  DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginOrder
  DotJointPinsReachLimitAncestorCatalog DotJointPinsReachLimitRestoreOrigin
  DotJointPinsReachLimitPlanBuild
open DotJointPinsReachLimitHighLanding DotJointPinsReachLimitInputGraphCover
  DotJointPinsReachLimitLandingPrefixRepair DotJointPinsReachLimitOutputHorizon
  DotJointPinsReachLimitCapParameter DotJointPinsReachLimitExactLandingAlternative
  DotJointPinsReachLimitHighParentCopy DotJointPinsReachLimitGeometryOriginCap
open DotJointPinsReachLimitAncestralCase DotJointPinsReachLimitPivot
  DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitStopFrontier
  DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitLocalOriginCap
  DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitRowsOnlyWeakRepair
open DotJointPinsReachLimitNormalizeStop
open DotJointPinsReachLimitIntegratedEFrontier DotJointPinsReachLimitGeometryInterior
  DotJointPinsReachLimitCoreReduction DotJointPinsReachLimitPathTrap
  DotJointPinsReachLimitCofinalRankFrontier
open JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
open DotJointPinsReachLimitRowsOnlyInteriorTop DotJointPinsReachLimitSingleOrigin
  DotJointPinsReachLimitNonstepRepair DotJointPinsReachLimitMark
  DotJointPinsReachLimitOriginReset DotJointPinsReachLimitRowInduction
  DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainTail
variable {κ : Ω}
open DotJointPinsReachLimitLeastCase DotJointPinsReachLimitPacketKeep
  DotJointPinsReachLimitRowsOnlyPacketKeep DotJointPinsReachLimitRowsOnlyEscape
  DotJointPinsReachLimitRowsOnlyPlanLower DotJointPinsReachLimitRowsOnlyPlanBuild
  DotJointPinsReachLimitAllOriginFloor
open JointPinsClosureClusterSite
open DotJointPinsReachLimitWeakBasePlan DotJointPinsReachLimitWeakBandLower
  DotJointPinsReachLimitWeakBandRepair
variable {a₀ : Ω}
open DotJointPinsReachLimitCofinalDirect DotJointPinsReachLimitOutgoingHorizon
  DotJointPinsReachLimitGeneralRepair DotJointPinsReachLimitRows
open DotJointPinsReachLimitOriginStopGeometry DotJointPinsReachLimitCapObstruction
  DotJointPinsReachLimitGeometryStopFrontier DotJointPinsReachLimitHeight
  DotJointPinsReachLimitParentHorizonTest DotJointPinsReachLimitLocalFixedStamp
  DotJointPinsReachLimitHighTopRespond DotJointPinsReachLimitRemoteHorizonCore

section

variable (U : QuietObstruction q d t δ) (Cap : κ ≤ δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t κ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t κ)
  (H : ActualMove (botElem hreg) d p j t κ n i x y)
  (L : FirstPass d p r n x y)
include hreg U Cap A D B J Early Rows H L

/-- Exact normalization of the base. The endpoint itself is included
whenever it fits under the roof. Older origins stay in the parent prefix. -/
theorem local_first_pass_bounded (R : Reach r l) (PL : p < l) (T : l ≤ t)
    (End : PassEndpoint j (x i) (y i) (y n) l)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) (FB : ∀ z ∈ F, z ≤ l) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ f d = d ∧
      p ≤ f p ∧ p < f r ∧ f (y i) = x i ∧ Reach (f r) (x i) ∧ f r < x i ∧
      (∀ z ∈ F, f z < l) ∧
      (∀ z ∈ F, Compatible d z p → AnyMotion (o) d z → z ≤ f z) ∧
      (∀ z ∈ F, PinnedFrom d z r → f z ≤ p) := by
  classical
  have Lκ := (show l ≤ y n from End.elim Eq.le (fun h => h.1.le)).trans_lt H.bound
  have M := local_surviving_parent_active hreg U Cap A D B J Early Rows H
  have Mp := M.choose_spec.1
  have Rr := (L.compatible hreg).le
  have Mr := (L.active hreg M).choose_spec.1
  let G := (insert l F).filter (· < y n)
  let T₀ := {o,d,p,r} ∪ G
  have OD := (botElem_le hreg _).trans_lt U.limit.1
  have PY := H.parent.trans_lt (H.move.trans (H.row.shape.right _ _ H.index le_rfl))
  have W (z) (m : z ∈ T₀) : z < y n ∧ z ≤ l := by
    simp only [T₀,G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_filter] at m
    rcases m with (rfl|rfl|rfl|rfl)|⟨h,g⟩
    exacts [⟨OD.trans (Mp.trans PY),(OD.trans (Mp.trans PL)).le⟩,
      ⟨Mp.trans PY,(Mp.trans PL).le⟩,⟨PY,PL.le⟩,
      ⟨Rr.trans_lt PY,Rr.trans PL.le⟩,⟨g,h.elim Eq.le (FB _)⟩]
  have Sub : F ⊆ T₀ := fun z m => Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem m,FL _ m⟩)
  have rT : r ∈ T₀ := by simp [T₀]
  have dT : d ∈ T₀ := by simp [T₀]
  have pT : p ∈ T₀ := by simp [T₀]
  obtain ⟨f,Q,P,FD,DP,Pp,Fr,FY,RX,FX,Marks,Caps⟩ :=
    local_first_pass_reply hreg U Cap A D B J Early Rows H L (insert (y i) T₀) (fun _ m =>
      (Finset.mem_insert.mp m).elim (fun E => E.trans_lt (H.row.shape.right _ _ H.index le_rfl)) (fun m => (W _ m).1))
  have I : T₀ ⊆ insert (y i) T₀ := Finset.subset_insert _ _
  have P' := P.restrict I
  have Q' := restrict_positive_reply Q P I
  have Small (z) (m : z ∈ T₀) : f z < l := by
    rcases End with rfl|⟨LY,Alt⟩
    · exact (P'.bound _ m).trans_le (H.row.shape.le _ le_rfl)
    have lT : l ∈ T₀ := Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,LY⟩)
    have Low : f l < l := by
      rcases Alt with ⟨X,Y⟩|J'
      · exact ((P.mono _ (I lT) _ (Finset.mem_insert_self _ _) Y).trans_eq FY).trans_le X
      have R' : Reach (f r) (f l) := P'.keep _ _ _ R (fun _ _ => ⟨rT,lT⟩)
      exact lt_of_not_ge fun C' => A.gap _ Fr (FX.trans H.left)
        (R'.lower (FX.trans H.left).le (J'.trans C'))
    rcases (W _ m).2.eq_or_lt with E|E
    · exact (congrArg f E).trans_lt Low
    exact (P'.mono _ m _ lT E).trans Low
  have Rd : Reach (f d) p :=
    (show Reach (f d) (f p) from P'.keep _ _ _
      ((U.limit.reach hreg U.lt.le).2.lower D.low (A.lt.le.trans B))
      (fun _ _ => ⟨dT,pT⟩)).lower DP Pp
  obtain ⟨g,Pos,Eqd,Eq,Low⟩ :
      ∃ g, PosCopy (x n) d T₀ g ∧ g d = d ∧ (∀ v, d < v → g v = f v) ∧
        ∀ z ∈ T₀, g z < l := by
    rcases FD.eq_or_lt with E|E
    · exact ⟨f,P',E.symm,fun _ _ => rfl,Small⟩
    have Mf := (ChainActive.before hreg D Rd E.le).resolve_left E.ne'
    have fj := DP.trans_lt A.lt
    have Row := Rows _ fj (no_step_of_reach (reach_trans Rd A.reach) fj) Mf
    have G' := local_normalize_stop_base hreg U Lκ
      ((U.limit.reach hreg U.lt.le).2.lower (Mp.trans PL).le T) T P'
      (by simp [T₀]) dT (fun _ m => (W _ m).2) (fun _ m => (Small _ m).le) Mf Row
    exact ⟨restoreThrough d f,G',if_pos le_rfl,fun _ L => if_neg L.not_ge,fun _ m => by
      unfold restoreThrough
      split
      · next h => exact h.trans_lt (Mp.trans PL)
      exact Small _ m⟩
  have Resp : Response n x y E E T₀ g := by
    refine ⟨Pos.mono,?_,?_,Pos.bound,Pos.keep⟩
    · intro z m h
      rcases lt_trichotomy z d with h'|rfl|h'
      exacts [Pos.fix _ m h',Eqd,(Eq _ h').trans (Q'.fix _ m h)]
    intro a ha m
    rcases lt_trichotomy (y a) d with h|h|h
    · exact (Pos.fix _ m h).trans ((P'.fix _ m h).symm.trans (Q'.pin _ ha m))
    · exact ((congrArg g h).trans Eqd).trans (h.symm.trans
        (marked_finite H.row H.baseMarked ha
          ((FiniteLayer.base d).lower (by
            have E := Q'.pin _ ha m
            rw [h] at E
            exact FD.trans_eq E) ((H.row.shape.le _ ha).trans_eq h))).symm)
    exact (Eq _ h).trans (Q'.pin _ ha m)
  exact ⟨g,restrict_positive_reply Resp Pos Sub,Pos.restrict Sub,Eqd,Pp.trans_eq (Eq _ Mp).symm,
    Fr.trans_eq (Eq _ Mr).symm,(Eq _ (Mp.trans (H.parent.trans_lt H.move))).trans FY,
    (Eq _ Mr).symm ▸ RX,(Eq _ Mr).trans_lt FX,fun _ m => Low _ (Sub m),
    fun z m W' M' => (Marks z (I (Sub m)) W' M').trans_eq (Eq _ M'.choose_spec.1).symm,
    fun z m Pin => (Eq _ Pin.low).trans_le (Caps z (I (Sub m)) Pin)⟩

end

section

variable (U : QuietObstruction q d t δ) (Cap : κ ≤ δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t κ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t κ)
  (H : ActualMove (botElem hreg) d p j t κ n i x y)
  (L : FirstPass d p r n x y)
include hreg U Cap A D B J Early Rows H L

theorem local_first_pass_reply_at_source (C' : Compatible d u r) (Up' : d < u) (N : ¬ReachCofinal u u)
    (K : u ⋖ k) (R : Reach r l) (T : l ≤ t)
    (End : PassEndpoint j (x i) (y i) (y n) l)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) (FB : ∀ z ∈ F, z ≤ l) :
    ∃ g, Response n x y E E F g ∧ PosCopy (x n) k F g ∧
      (∀ z, z ≤ k → g z = z) ∧ (∀ z ∈ F, g z < l) ∧
      (u < r → p < g r ∧ Reach (g r) (x i) ∧ g r < x i) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Lκ := (show l ≤ y n from End.elim Eq.le (fun h => h.1.le)).trans_lt H.bound
  have M := local_surviving_parent_active hreg U Cap A D B J Early Rows H
  have Rp := L.compatible hreg
  have Up := C'.trans Rp
  have dp := M.choose_spec.1
  have Mu := ChainActive.before hreg (.inr M) Up.reach Up'.le
  have Mu' := Mu.resolve_left Up'.ne'
  have PY := H.parent_strict
  have XL : x i ≤ l := by
    rcases End with rfl|⟨_,⟨h,_⟩|h⟩
    exacts [(H.move.trans (H.row.shape.right _ _ H.index le_rfl)).le,h,H.left.le.trans h]
  have PL := PY.trans_le XL
  have UR := reach_trans C'.reach R
  have Uj := Up.le.trans_lt A.lt
  have KN : k < x i := by
    rcases Up.le.eq_or_lt with e|e
    · have Pk : p ⋖ k := e ▸ K
      exact lt_of_not_ge fun X => H.move.ne (marked_finite H.row H.parentMarked.here
        H.index.le (((FiniteLayer.base p).next Pk).lower H.parent X))
    exact (le_of_not_gt (K.2 e)).trans_lt PY
  have KL := KN.trans_le XL
  have KY := KN.trans (H.move.trans (H.row.shape.right _ _ H.index le_rfl))
  have Ur := Rows _ Uj (no_step_of_reach UR (K.lt.trans KL)) Mu'
  obtain ⟨c,W⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨Pack⟩ := local_repair_from_rows_only hreg U Mu' K KL.le UR T Lκ Ur
    (fun _ h => Rows _ (h.trans Uj)) (c:=c) F FB
  let G := {p,u,k} ∪ Pack.test
  have PG : Pack.test ⊆ G := Finset.subset_union_right
  have I := Pack.contains.trans PG
  have pG : p ∈ G := by simp [G]
  have uG : u ∈ G := by simp [G]
  have kG : k ∈ G := by simp [G]
  have Bound (z) (m : z ∈ G) : z < y n ∧ z ≤ l := by
    have Y := PY.trans (H.move.trans (H.row.shape.right _ _ H.index le_rfl))
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [⟨Y,PL.le⟩,⟨K.lt.trans KY,K.le.trans KL.le⟩,⟨KY,KL.le⟩,
      (Pack.test_range _ m).elim (fun h => ⟨FL _ h,FB _ h⟩)
        (fun h => ⟨h.trans_lt KY,h.trans KL.le⟩)]
  obtain ⟨f,Q,P,Eq,Pp,Fr,Fy,Rx,Fx,Small,Marks,Caps⟩ :=
    local_first_pass_bounded hreg U Cap A D B J Early Rows H L R PL T End G
      (fun _ m => (Bound _ m).1) (fun _ m => (Bound _ m).2)
  have Ku := Marks _ uG Up Mu'
  have Kf := le_of_not_gt (K.2 (Ku.trans_lt (P.mono _ uG _ kG K.lt)))
  have Guard (z) (m : z ∈ Pack.guard) : z ≤ f z := by
    obtain ⟨Q',A'⟩ := Pack.guard_sound _ m
    exact Marks z (PG (Pack.guard_mem m)) (Q'.trans Up) A'
  have Images (z) (m : z ∈ Pack.test) (H' : NeedsPin d u z) :
      z ≤ f z ∧ (z < f z → PinnedFrom d z (f z)) ∧ SourceRow (o) d (f z) t κ := by
    have Pin := H'.resolve_right (fun h => N h.2)
    have Pr := C'.inherit _ Pin
    have Pz := Rp.inherit _ Pr
    have Ml := Marks _ (PG m) (Compatible.origin hreg Pz) (Pz.above hreg M)
    have Cap := Caps _ (PG m) Pr
    have ReachP : Reach (f z) p := (show Reach (f z) (f p) from P.keep _ _ _
      Pz.reach (fun _ _ => ⟨PG m,pG⟩)).lower Cap Pp
    have Zj := Cap.trans_lt A.lt
    have Mz := (ChainActive.before hreg D ReachP (Pz.low.le.trans Ml)).resolve_left
      (Pz.low.trans_le Ml).ne'
    exact ⟨Ml,fun h => Pz.trim hreg h ReachP,
      Rows _ Zj (no_step_of_reach (reach_trans ReachP A.reach) Zj) Mz⟩
  let g := restoreThrough k f
  have fix (z) (h : z ≤ k) : g z = z := if_pos h
  have high (z) (h : k < z) : g z = f z := if_neg h.not_ge
  have Z : PosCopy (x n) k F g := by
    refine ⟨fun _ m _ h => restore_order P.mono kG Kf _ (I m) _ (I h),
      fun _ _ h => fix _ h.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z k with h|h
      · exact (fix _ h).trans_lt (h.trans_lt (Kf.trans_lt (P.bound _ kG)))
      exact (high _ h).trans_lt (P.bound _ (I m))
    intro n x y e On
    exact Pack.preserve (P.restrict PG) (fun _ m => (Small _ (PG m)).le) Eq Guard
      (fun _ m Need => ⟨(Images _ m Need).1,(Images _ m Need).2.1⟩)
      (fun _ m Need => (Images _ m Need).2.2) e On ((FB _ (On _ le_rfl).2).trans_lt W.lt)
  have Resp : Response n x y E E F g := by
    refine ⟨Z.mono,?_,?_,Z.bound,Z.keep⟩
    · intro z m h
      rcases le_or_gt z k with a|a
      exacts [fix _ a,(high _ a).trans (Q.fix _ (I m) h)]
    intro a ha m
    rcases le_or_gt (y a) k with h|h
    · have PRow := Rows _ A.lt (no_step_of_reach A.reach A.lt) M
      have Y := (PRow H.row H.bound H.index (reach_le H.reach) H.inside H.reach H.baseMarked).resolve_right
        (fun E => H.noEscape ⟨E.step,E.active,E.unmarked.choose,
          E.unmarked.choose_spec.1.trans A.lt.le,E.unmarked.choose_spec.2⟩)
      apply (fix _ h).trans
      symm
      have X := (H.row.shape.le _ ha).trans h
      rcases Up.le.eq_or_lt with e|e
      · exact source_agrees_through_next (show p ⋖ k from e ▸ K) H.row Y.1 Y.2 _ ha X
      exact Y.2 _ ha (X.trans (le_of_not_gt (K.2 e)))
    exact (high _ h).trans (Q.pin _ ha (I m))
  refine ⟨g,Resp,Z,fix,?_,?_⟩
  · intro z m
    rcases le_or_gt z k with h|h
    exacts [(fix _ h).trans_lt (h.trans_lt KL),(high _ h).trans_lt (Small _ (I m))]
  intro ur
  have KR := (le_of_not_gt (K.2 ur)).lt_of_ne fun E =>
    (no_step_of_reach R (Rp.le.trans_lt PL)) ⟨_,E ▸ K⟩
  rw [high _ KR]
  exact ⟨Fr,Rx,Fx⟩

end

section

variable (U : QuietObstruction q d t δ) (Cap : κ ≤ δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t κ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t κ)
  (H : ActualMove (botElem hreg) d p j t κ n i x y)
  (L : FirstPass d p r n x y)
include hreg U Cap A D B J Early Rows H L

/-- Every allowed endpoint strictly below the roof loses its level
at a compatible noncofinal parameter. -/
theorem local_first_pass_no_level (C' : Compatible d u r) (DU : d < u)
    (N : ¬ReachCofinal u u) (R : Reach r l) (T : l ≤ t)
    (LY : l < y n) (End : x i ≤ l ∧ l < y i ∨ j ≤ l) : ¬PrefixLevel u l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rintro ⟨F,FL,Pin⟩
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder u
  let G := insert l F
  have Gbd (z) (m : z ∈ G) : z ≤ l := (Finset.mem_insert.mp m).elim Eq.le (FL _)
  obtain ⟨f,_,P,Fix,Small,_⟩ := local_first_pass_reply_at_source hreg U Cap A D B J Early Rows H L
    C' DU N K R T (.inr ⟨LY,End⟩) G (fun _ m => (Gbd _ m).trans_lt LY) Gbd
  exact (Pin G (Finset.subset_insert _ _) _ _ _ P (fun _ _ h => Fix _ (h.trans K.le))).not_gt
    (Small _ (Finset.mem_insert_self _ _))

/-- Reaching the moved point alone would leave a maximum strictly
below the roof. A compatible source sharing that maximum restores the
level that the first crossing is forced to lower. -/
theorem local_first_pass_reaches_roof : Reach r (y n) := by
  have M := local_surviving_parent_active hreg U Cap A D B J Early Rows H
  have Mr := L.active hreg M
  have dr := Mr.choose_spec.1
  have Rp := L.compatible hreg
  have rT := Rp.le.trans (A.lt.le.trans B)
  have Bound (a) (h : d < a) (g : a ≤ r) (w) (T : Reach a w) :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans h).le (g.trans rT)) T)
  obtain ⟨l,Top⟩ := bounded_reach_top (Bound _ dr le_rfl)
  have R : Reach r l := Top.1
  have T := Bound _ dr le_rfl _ R
  have jl := Top.2 (reach_trans Rp.reach A.reach)
  have ry := Rp.le.trans_lt (A.lt.trans_le H.roof)
  rcases le_or_gt (y n) l with h|h
  · exact R.lower ry.le h
  by_cases C' : ReachCofinal r r
  · obtain ⟨b,db,br,Tail⟩ := final_top_class hreg Top Bound dr
    obtain ⟨u,bu,ur,Ru,Nu,I⟩ := compatible_child_cofinal hreg U rT Mr C' b br
    have du := db.trans_lt bu
    exact (local_first_pass_no_level hreg U Cap A D B J Early Rows H L
      ⟨ur.le,Ru,I⟩ du Nu R T h (.inr jl)
      (max_level hreg ((botElem_le hreg _).trans_lt du) (Tail _ bu Ru))).elim
  exact (local_first_pass_no_level hreg U Cap A D B J Early Rows H L
    (Compatible.refl _ _) dr C' R T h (.inr jl)
    (max_level hreg ((botElem_le hreg _).trans_lt dr) Top)).elim

theorem local_first_pass_low_roof : y n ≤ t := by
  have M := local_surviving_parent_active hreg U Cap A D B J Early Rows H
  have dr := (L.active hreg M).choose_spec.1
  have rt := (L.compatible hreg).le.trans (A.lt.le.trans B)
  exact U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans dr).le rt)
    (local_first_pass_reaches_roof hreg U Cap A D B J Early Rows H L))

/-- For a movement across the window itself, the least rising site
is cofinal in reach, even when it is the parent. -/
theorem local_first_pass_cofinal (Y : j ≤ y i) : ReachCofinal r r := by
  rcases L.site with E|Pin
  · subst r
    by_contra N
    obtain ⟨z,XZ,Zj,Lev⟩ := local_levels_to_child hreg U (H.roof.trans_lt H.bound) Early Rows D A le_rfl H.parent H.left
    have Zy := Zj.trans_le Y
    have M := local_surviving_parent_active hreg U Cap A D B J Early Rows H
    exact local_first_pass_no_level hreg U Cap A D B J Early Rows H L
      (Compatible.refl _ _) M.choose_spec.1 N (A.reach.lower (H.parent.trans XZ) Zj.le)
      (Zj.le.trans B) (Zy.trans (H.row.shape.right _ _ H.index le_rfl)) (.inl ⟨XZ,Zy⟩) Lev
  exact Pin.cofinal

end

section

variable (U : QuietObstruction q d t δ) (Cap : κ ≤ δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t κ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t κ)
  (H : ActualMove (botElem hreg) d p j t κ n i x y)

include hreg U Cap A D B J Early Rows H in
/-- When the output is internal, move the window to the landing child.
The output and the complete original E row are unchanged. -/
theorem local_move_at_crossed_child :
    ∃ a v, p ≤ a ∧ v ≤ j ∧ v ≤ y i ∧ ChainActive (o) d a ∧ ReachParent a v ∧
      ActualMove (o) d a v t κ n i x y := by
  rcases le_or_gt j (y i) with Y|Y
  · exact ⟨p,j,le_rfl,le_rfl,Y,D,A,H⟩
  obtain ⟨a,pa,M,X,R,_⟩ := local_internal_landing hreg U Cap A D B J Early H Y
  have Mark : SourceMark d a n x y := by
    rcases M with e|Ma
    · have E := le_antisymm pa (e.le.trans D.low)
      exact E ▸ H.parentMarked
    exact actual_move_marks_every_active_source_reaching_output hreg Rows H X Ma R.reach
  have Top := H.row.shape.right _ _ H.index le_rfl
  refine ⟨a,y i,pa,Y.le,le_rfl,M,R,H.row,H.bound,Top.le,.inl Top,H.index,X,H.move,
    H.move,R.reach,H.inside,H.baseMarked,Mark,?_⟩
  rintro ⟨g,M',b,h,P,N⟩
  exact H.noEscape ⟨g,M',b,h.trans Y.le,P,N⟩

variable (L : FirstPass d p r n x y) (Y : j ≤ y i)
include hreg U Cap A D B J Early Rows H L Y

/-- On arbitrary finite tests the first rising origin itself moves,
while every strictly smaller parameter can be fixed simultaneously. -/
theorem local_first_pass_strict (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) r F f ∧
      p < f r ∧ Reach (f r) (x i) ∧ f r < x i := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have M := local_surviving_parent_active hreg U Cap A D B J Early Rows H
  have Mr := L.active hreg M
  have dr := Mr.choose_spec.1
  have Q := local_first_pass_cofinal hreg U Cap A D B J Early Rows H L Y
  have R := local_first_pass_reaches_roof hreg U Cap A D B J Early Rows H L
  have T := local_first_pass_low_roof hreg U Cap A D B J Early Rows H L
  let W := insert d (F.filter (· < r))
  have NE : W.Nonempty := Finset.insert_nonempty _ _
  have b : W.max' NE < r := (Finset.mem_insert.mp (W.max'_mem NE)).elim
    (fun E => E.trans_lt dr) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨u,h,ur,Ru,N,I⟩ := compatible_child_cofinal hreg U ((reach_le R).trans T) Mr Q _ b
  have du := (W.le_max' _ (Finset.mem_insert_self _ _)).trans_lt h
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder u
  obtain ⟨f,Resp,Pos,Fix,_,Rise⟩ := local_first_pass_reply_at_source hreg U Cap A D B J Early Rows H L
    ⟨ur.le,Ru,I⟩ du N K R T (.inl rfl) F FL (fun _ m => (FL _ m).le)
  refine ⟨f,Resp,⟨Pos.mono,?_,Pos.bound,Pos.keep⟩,Rise ur⟩
  intro z m g
  exact Fix _ (((W.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨m,g⟩))).trans h.le).trans K.le)

end

#print axioms local_first_pass_bounded
#print axioms local_first_pass_reply_at_source
#print axioms local_first_pass_no_level
#print axioms local_first_pass_reaches_roof
#print axioms local_first_pass_low_roof
#print axioms local_first_pass_cofinal
#print axioms local_move_at_crossed_child
#print axioms local_first_pass_strict

end LogicUnity.CrossRepo.JointPinsClosure
