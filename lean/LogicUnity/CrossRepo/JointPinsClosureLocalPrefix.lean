import LogicUnity.CrossRepo.JointPinsClosureLocalStop

/-!
# Exclusion of exact prefix crossings in a bounded window

These versions of Dot’s LandingPrefixRepair and CapParameter use only
source rows below κ. The relevant prefix is strictly below a proper input.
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

theorem local_exact_active_support_excludes_prefix_crossing
    {m : Ω} (U : QuietObstruction q d t δ) (M : AnyMotion (o) d m)
    (Mj : m < j) (K : m ⋖ k)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ)
    (H : ActualMove (o) d p j t κ n i x y)
    (MX : m ≤ x i) (MY : Reach m (y i)) (MarkM : SourceMark d m n x y)
    (Support : ExactSupport d m n x y)
    (AK : a ≤ k) (LX : x i ≤ l) (LY : l < y i) :
    ¬PrefixLevel a l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rintro ⟨F,FL,Pin⟩
  have PK : k < x i := by
    apply lt_of_not_ge
    intro X
    have Layer := ((FiniteLayer.base m).next K).lower MX X
    exact H.move.ne (marked_finite H.row MarkM.here H.index.le Layer)
  have KL := PK.trans_le LX
  have PL := K.lt.le.trans KL.le
  have Rl := MY.lower PL LY.le
  have LT := LY.le.trans H.inside
  have Lκ := LY.trans ((H.row.shape.right _ _ H.index le_rfl).trans H.bound)
  have D : ChainActive (o) d m := .inr M
  have PRow := Rows _ Mj (no_step_of_reach MY (MX.trans_lt H.move)) M
  obtain ⟨c,LC⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨Packet⟩ := local_repair_from_rows_only hreg U M K KL.le Rl LT Lκ PRow
    (fun _ L => Rows _ (L.trans Mj)) (c:=c) F FL
  let Anc := Packet.test.filter (NeedsPin d m)
  let Marks := insert m (Packet.guard ∪ Anc)
  have Mark (v) (V : v ∈ Marks) : Marked (Response n x y E E) (y n) v v := by
    rcases Finset.mem_insert.mp V with rfl|V
    · exact MarkM.here
    rcases Finset.mem_union.mp V with V|V
    · obtain ⟨Cp,Act⟩ := Packet.guard_sound _ V
      exact compatible_control_mark hreg Rows Mj Cp Act H.row H.bound H.index MY H.inside
        H.baseMarked MarkM
    rcases (Finset.mem_filter.mp V).2 with Pin|⟨rfl,_⟩
    · exact MarkM.prior _ Pin
    · exact MarkM.here
  obtain ⟨W,WL,WT⟩ := simultaneous_mark_support Marks Mark
  let F₀ := {o,d,m,k,l} ∪ Packet.test
  let G := F₀ ∪ ({y i} ∪ W)
  have F₀L (z) (m : z ∈ F₀) : z ≤ l := by
    simp only [F₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,D.low.trans PL,PL,KL.le,le_rfl,(Packet.test_range _ m).elim (FL _) (fun H => H.trans KL.le)]
  have Roof := H.row.shape.right _ _ H.index le_rfl
  obtain ⟨f,R,Pos,Fd,FP⟩ := Support G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_singleton] at m
    rcases m with m|rfl|m
    exacts [(F₀L _ m).trans_lt (LY.trans Roof),Roof,WL _ m])
  have Sub : F₀ ⊆ G := Finset.subset_union_left
  have PackSub : Packet.test ⊆ F₀ := Finset.subset_union_right
  have FSub : F ⊆ F₀ := Packet.contains.trans PackSub
  have d0 : d ∈ F₀ := by simp [F₀]
  have p0 : m ∈ F₀ := by simp [F₀]
  have k0 : k ∈ F₀ := by simp [F₀]
  have l0 : l ∈ F₀ := by simp [F₀]
  have o0 : o ∈ F₀ := by simp [F₀]
  have yG : y i ∈ G := by simp [G]
  have Mk := WT _ _ R (fun _ m => by simp [G,m])
  have Fy := R.pin _ H.index.le yG
  have SmallL := (Pos.mono _ (Sub l0) _ yG LY).trans_eq Fy
  have FL' (z) (m : z ∈ F₀) : f z ≤ l := by
    rcases (F₀L _ m).eq_or_lt with E|E
    · exact E.symm ▸ SmallL.le.trans LX
    exact ((Pos.mono _ (Sub m) _ (Sub l0) E).trans SmallL).le.trans LX
  have FDp := (Pos.mono _ (Sub d0) _ (Sub p0) M.choose_spec.1).trans_eq FP
  have Rd : Reach (f d) m := FP ▸ Pos.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower D.low (MX.trans (H.move.le.trans H.inside))) (fun _ _ => ⟨Sub d0,Sub p0⟩)
  obtain ⟨g,Norm,Gde,GB,Eq⟩ : ∃ g, PosCopy (x n) d F₀ g ∧ g d = d ∧
      (∀ z ∈ F₀, g z ≤ l) ∧ (∀ z, d < z → g z = f z) := by
    rcases Fd.eq_or_lt with E|E
    · exact ⟨f,Pos.restrict Sub,E.symm,FL',fun _ _ => rfl⟩
    have M' := (ChainActive.before hreg D Rd E.le).resolve_left E.ne'
    have FJ := FDp.trans Mj
    have Row := Rows _ FJ (no_step_of_reach Rd FDp) M'
    have Norm := local_normalize_stop_base hreg U Lκ
      ((U.limit.reach hreg U.lt.le).2.lower (D.low.trans PL) LT) LT
      (Pos.restrict Sub) o0 d0 F₀L FL' M' Row
    exact ⟨restoreThrough d f,Norm,if_pos le_rfl,fun z m => by
      unfold restoreThrough
      split
      exacts [F₀L _ m,FL' _ m],fun _ L => if_neg L.not_ge⟩
  have Gp := (Eq _ M.choose_spec.1).trans FP
  have GK := le_of_not_gt (K.2 ((Gp.ge).trans_lt (Norm.mono _ p0 _ k0 K.lt)))
  have Guard (z) (m : z ∈ Packet.guard) : z ≤ g z :=
    (Mk _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq
      (Eq _ (Packet.guard_sound _ m).2.choose_spec.1).symm
  have Images (z) (mem : z ∈ Packet.test) (N : NeedsPin d m z) :
      z ≤ g z ∧ (z < g z → PinnedFrom d z (g z)) ∧ SourceRow (o) d (g z) t κ := by
    rcases N with Pin|⟨rfl,_⟩
    · have zd := Pin.low
      have E := Eq _ zd
      have Zp := ((Pos.mono _ (Sub (PackSub mem)) _ (Sub p0) Pin.lt).trans_eq FP)
      have PZ := Mk _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,.inl Pin⟩)))
      have RZ : Reach (f z) m := FP ▸ Pos.keep _ _ _ Pin.reach (fun _ _ => ⟨Sub (PackSub mem),Sub p0⟩)
      have GA := PZ.trans_eq E.symm
      have Rg := E.symm ▸ RZ
      have gp := E.trans_lt Zp
      exact ⟨GA,fun h => Pin.trim hreg h Rg,
        Rows _ (gp.trans Mj) (no_step_of_reach Rg gp)
          ((ChainActive.before hreg D Rg (zd.le.trans GA)).resolve_left (zd.trans_le GA).ne')⟩
    exact ⟨Gp.ge,fun L => (L.ne Gp.symm).elim,Gp.symm ▸ PRow⟩
  let g' := restoreThrough k g
  have Z : PosCopy (x n) k F g' := by
    refine ⟨fun _ m _ w h => restore_order Norm.mono k0 GK _ (FSub m) _ (FSub w) h,
      fun _ _ h => if_pos h.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z k with L|L
      · exact (show g' z = z from if_pos L).trans_lt (L.trans_lt (GK.trans_lt (Norm.bound _ k0)))
      exact (show g' z = g z from if_neg L.not_ge).trans_lt (Norm.bound _ (FSub m))
    intro n x y e On
    exact Packet.preserve (Norm.restrict PackSub) (fun _ m => GB _ (PackSub m)) Gde Guard
      (fun z m Need => ⟨(Images _ m Need).1,(Images _ m Need).2.1⟩)
      (fun z m Need => (Images _ m Need).2.2) e On ((FL _ (On _ le_rfl).2).trans_lt LC.lt)
  have LL := Pin F (fun _ m => m) _ _ _ Z (fun _ _ L => if_pos (L.trans AK))
  have Lg : g' l = f l := (if_neg KL.not_ge : restoreThrough k g l = g l).trans
    (Eq _ (M.choose_spec.1.trans (K.lt.trans KL)))
  exact LX.not_gt ((LL.trans_eq Lg).trans_lt SmallL)

theorem local_actual_move_cannot_cross_prefix_through_d
    (U : QuietObstruction q d t δ) (Cap : κ ≤ δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t)
    (Earlier : EarlierSourceGeometry (o) d j t κ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ)
    (H : ActualMove (o) d p j t κ n i x y)
    (DA : a ≤ d) (LX : x i ≤ l) (LY : l < y i) :
    ¬PrefixLevel a l := by
  classical
  rintro ⟨F,FL,Pin⟩
  obtain ⟨T,TL,TT⟩ := local_geometry_stops_at_every_earlier_output hreg U (H.roof.trans_lt H.bound) A D B Earlier Rows
    H.parent H.left H.roof H.openRoof
  let F₀ := {o,d,l} ∪ F
  let G := F₀ ∪ ({y i} ∪ T)
  have DL := D.low.trans (H.parent.trans LX)
  have LT := LY.le.trans H.inside
  have Lκ := LY.trans ((H.row.shape.right _ _ H.index le_rfl).trans H.bound)
  have Roof := H.row.shape.right _ _ H.index le_rfl
  have F₀L (z) (m : z ∈ F₀) : z ≤ l := by
    simp only [F₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,DL,le_rfl,FL _ m]
  obtain ⟨f,R,Pos,Fd⟩ := U.local_respond H.row (H.bound.trans_le Cap) H.index
    (DL.trans LY.le) H.inside H.baseMarked G (by
      intro z m
      simp only [G,Finset.mem_union,Finset.mem_singleton] at m
      rcases m with m|rfl|m
      exacts [(F₀L _ m).trans_lt (LY.trans Roof),Roof,TL _ m])
  have JG : F₀ ⊆ G := Finset.subset_union_left
  have d0 : d ∈ F₀ := by simp [F₀]
  have o0 : o ∈ F₀ := by simp [F₀]
  have l0 : l ∈ F₀ := by simp [F₀]
  have yG : y i ∈ G := by simp [G]
  have FX := R.pin _ H.index.le yG
  have SmallL := (Pos.mono _ (JG l0) _ yG LY).trans_eq FX
  have Bounds (z) (m : z ∈ F₀) : f z ≤ l := by
    rcases (F₀L _ m).eq_or_lt with E|E
    · exact E.symm ▸ SmallL.le.trans LX
    exact ((Pos.mono _ (JG m) _ (JG l0) E).trans SmallL).le.trans LX
  have ReachD := (U.limit.reach hreg U.lt.le).2
  have Rf : Reach (f d) (x i) := FX ▸ Pos.keep _ _ _ (ReachD.lower (DL.trans LY.le) H.inside)
    (fun _ _ => ⟨JG d0,yG⟩)
  have Fp := TT (fun _ m => by simp [G,m]) Pos Rf
  have Rp := Rf.lower Fp H.parent
  have FJ := Fp.trans_lt A.lt
  have Rj := reach_trans Rp A.reach
  have Normal : PosCopy (x n) d F₀ (restoreThrough d f) := by
    rcases Fd.eq_or_lt with E|E
    · have Q := Pos.restrict JG
      have Eq (z) (m : z ∈ F₀) : f z = restoreThrough d f z := by
        rcases lt_trichotomy z d with LO|rfl|HI
        · exact (Q.fix _ m LO).trans (if_pos LO.le).symm
        · exact E.symm.trans (if_pos le_rfl).symm
        exact (if_neg HI.not_ge).symm
      refine ⟨fun z m w W H => (Eq _ m).symm.trans_lt ((Q.mono _ m _ W H).trans_eq (Eq _ W)),
        fun _ _ H => if_pos H.le,fun z m => (Eq z m).symm.trans_lt (Q.bound _ m),?_⟩
      intro n x y e On
      exact (Q.keep _ _ _ e On).congr (fun i I => Eq _ (On _ I).1) (fun i I => Eq _ (On _ I).2)
    have M := (ChainActive.before hreg D Rp E.le).resolve_left E.ne'
    exact local_normalize_stop_base hreg U Lκ (ReachD.lower DL LT) LT (Pos.restrict JG)
      o0 d0 F₀L Bounds M (Rows _ FJ (no_step_of_reach Rj FJ) M)
  have LL := Pin _ Finset.subset_union_right _ _ _ Normal
    (fun _ m z => if_pos (z.trans DA))
  have Dl : d < l := D.low.trans_lt (H.parent_strict.trans_le LX)
  have Ll' : l ≤ f l := LL.trans_eq (if_neg Dl.not_ge : restoreThrough d f l = f l)
  exact LX.not_gt (Ll'.trans_lt SmallL)

#print axioms local_exact_active_support_excludes_prefix_crossing
#print axioms local_actual_move_cannot_cross_prefix_through_d

end LogicUnity.CrossRepo.JointPinsClosure
