import LogicUnity.CrossRepo.DotJointPinsReachLimitOutputHorizon
import LogicUnity.CrossRepo.DotJointPinsReachLimitHighLanding
import LogicUnity.CrossRepo.DotJointPinsReachLimitHighTopRespond
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRepair
import LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLandingPrefixRepair
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitMovingWindow DotJointPinsReachLimitHighTopRespond
open DotJointPinsReachLimitGeometryOriginCap DotJointPinsReachLimitEarlyGeometry
open DotJointPinsReachLimitPlan DotJointPinsReachLimitRowsOnlyRepair DotJointPinsReachLimitAnchorTools
open DotJointPinsReachLimitNormalizeStop
open DotJointPinsReachLimitLocalOriginCap DotJointPinsReachLimitCapParameter
open DotJointPinsReachLimitCapObstruction
open DotJointPinsReachLimitPlanFixed
open DotJointPinsReachLimitHighParentCopy DotJointPinsReachLimitOutputHorizon DotJointPinsReachLimitParentHorizonTest
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d q t δ p j k l : Ω} {n i : ℕ} {x y : ℕ → Ω}

def ExactSupport (d m : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ d ≤ f d ∧ f m = m

include hreg in
/-- Restore a crossing response through the successor of
any exactly reproducible active source reaching the output.
All tested proper ancestor images still reach that source. -/
theorem exact_active_support_excludes_prefix_crossing
    {m : Ω} (U : QuietObstruction q d t δ) (M : AnyMotion (o) d m)
    (Mj : m < j) (K : m ⋖ k)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y)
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
  have D : ChainActive (o) d m := .inr M
  have PRow := Rows _ Mj (no_step_of_reach MY (MX.trans_lt H.move)) M
  obtain ⟨c,LC⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨Packet⟩ := repair_from_rows_only hreg U M K KL.le Rl LT PRow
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
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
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
    have Norm := normalize_stop_base hreg U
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
      z ≤ g z ∧ (z < g z → PinnedFrom d z (g z)) ∧ SourceRow (o) d (g z) t δ := by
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


include hreg in
theorem high_move_can_fix_landing_source_on_each_test
    {m r : Ω} (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (Rt : Reach j t) (D : ChainActive (o) d p)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y) (High : t < x n)
    (PM : p ≤ m) (M : ChainActive (o) d m) (MX : m ≤ x i)
    (XR : x i < r) (Mr : ReachParent m r) (RY : Reach r (y i)) :
    ExactSupport d m n x y := by
  classical
  obtain ⟨W,WL,WT⟩ := exact_parent_protects_landing_source hreg U A D (reach_le Rt)
    Rows H PM M MX XR Mr RY
  obtain ⟨T,TL,TT⟩ := H.parentMarked.here
  intro F FL
  let G := {p,t,y i} ∪ (W ∪ (T ∪ F))
  have Roof := H.row.shape.right _ _ H.index le_rfl
  obtain ⟨f,R,Pos,Fd,Ft⟩ := high_local_respond_fixing_top hreg U D H High G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m|m|m
    exacts [H.parent.trans_lt (H.move.trans Roof),High.trans_le (H.row.shape.le _ le_rfl),
      Roof,WL _ m,TL _ m,FL _ m])
  have Eq := high_parent_exact_on_test hreg A Rt H R Pos
    (TT _ _ R (fun _ m => by simp [G,m])) Ft (by simp [G]) (by simp [G]) (by simp [G])
  have M' := WT R Pos (fun _ m => by simp [G,m]) Eq
  have I : F ⊆ G := fun _ m => by simp [G,m]
  have P := Pos.restrict I
  exact ⟨f,⟨P.mono,fun _ m => R.fix _ (I m),fun _ H m => R.pin _ H (I m),P.bound,P.keep⟩,P,Fd,M'⟩

include hreg in
theorem high_move_least_prefix_parameter_beyond_active_landing_successor
    {m c : Ω} (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (A : ReachParent p j) (Rt : Reach j t) (D : ChainActive (o) d p)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y) (High : t < x n)
    (PM : p ≤ m) (M : AnyMotion (o) d m) (MX : m ≤ x i)
    (MY : ReachParent m (y i)) (K : m ⋖ k)
    {v : Ω} (F : FiniteLayer v (x i))
    (Cap : ActualCap (o) d p v j t δ l) (Lev : PrefixLevel c l) :
    k < c := by
  have Mark := actual_move_marks_every_active_source_reaching_output hreg Rows H MX M MY.reach
  have Support := high_move_can_fix_landing_source_on_each_test hreg U A Rt D Rows H High PM
    (.inr M) MX H.move MY (reach_refl _)
  have Y := actual_move_crosses_each_own_cap hreg U J (reach_le Rt) H F Cap
  apply lt_of_not_ge
  intro C
  rcases le_or_gt (x i) l with LX|LX
  · exact exact_active_support_excludes_prefix_crossing hreg U M (MX.trans_lt H.left) K Rows H
      MX MY.reach Mark Support C LX Y Lev
  exact exact_active_support_excludes_prefix_crossing hreg U M (MX.trans_lt H.left) K Rows H
    MX MY.reach Mark Support C le_rfl H.move
    (prefix_level_trans_finite Lev (F.suffix Cap.long LX.le))

#print axioms exact_active_support_excludes_prefix_crossing
#print axioms high_move_can_fix_landing_source_on_each_test
#print axioms high_move_least_prefix_parameter_beyond_active_landing_successor
end LogicUnity.CrossRepo.DotJointPinsReachLimitLandingPrefixRepair
