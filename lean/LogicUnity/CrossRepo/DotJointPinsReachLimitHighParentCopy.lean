import LogicUnity.CrossRepo.DotJointPinsReachLimitHighLanding
import LogicUnity.CrossRepo.DotJointPinsReachLimitHighTopRespond
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRepair
import LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitHighParentCopy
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
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d q t δ p j k l : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- The high response may be selected with both the lower
restart normalization below d and a fixed upper top t. -/
theorem high_local_respond_fixing_top
    (U : QuietObstruction q d t δ) (D : ChainActive (o) d p)
    (H : ActualMove (o) d p j t δ n i x y) (High : t < x n)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ d ≤ f d ∧ f t = t := by
  classical
  have Low := U.limit.1.trans_le (D.low.trans H.parent)
  obtain ⟨a,N,J,b⟩ := U.minimal.local_restart hreg U.base.restart H.row High H.bound
    H.index Low H.move H.inside
  have Age : Age q (y i) t := JointPinsLaneThresholds.E1_of_reach N.low (b.trans H.move).le H.inside J.top.1
  have Lev := U.base.restart.local_level hreg
    (fun R => H.move.ne (R _ _ _ H.row High H.bound i H.index Low (H.move.le.trans H.inside)))
  have Lev' := Lev
  obtain ⟨W,WL,WT⟩ := Lev'
  let G := {q,y i,t} ∪ (W ∪ F)
  have qG : q ∈ G := by simp [G]
  have yG : y i ∈ G := by simp [G]
  have tG : t ∈ G := by simp [G]
  have S : F ⊆ G := fun _ m => by simp [G,m]
  have Rf := High.trans_le (H.row.shape.le _ le_rfl)
  obtain ⟨f,R,P,Fd⟩ := U.local_respond H.row H.bound H.index
    ((D.low.trans H.parent).trans H.move.le) H.inside H.baseMarked G (by
      intro z m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl)|m|m
      exacts [U.base.lt.trans Rf,H.inside.trans_lt Rf,Rf,(WL _ m).trans_lt Rf,FL _ m])
  have A := JointPinsRoom.Age.map Age P qG yG tG
  rw [R.pin _ H.index.le yG,P.fix _ qG U.limit.1] at A
  have Ft := (Lev.blocks A (H.move.le.trans H.inside)).antisymm (WT _
    (fun _ m => by simp [G,m]) _ _ _ P (fun _ m h => P.fix _ m (h.trans_lt U.limit.1)))
  exact ⟨f,⟨(P.restrict S).mono,fun _ m => R.fix _ (S m),fun _ L m => R.pin _ L (S m),
    (P.restrict S).bound,(P.restrict S).keep⟩,P.restrict S,Fd,Ft⟩

include hreg in
theorem high_parent_exact_on_test
    (A : ReachParent p j) (Rt : Reach j t) (H : ActualMove (o) d p j t δ n i x y)
    {F : Finset Ω} {f : Ω → Ω}
    (R : Response n x y E E F f) (P : PosCopy (x n) d F f)
    (Fp : p ≤ f p) (Ft : f t = t) (pF : p ∈ F) (yF : y i ∈ F) (tF : t ∈ F) :
    f p = p := by
  have Fy := R.pin _ H.index.le yF
  have Fpj := ((P.mono _ pF _ yF (H.parent.trans_lt H.move)).trans_eq Fy).trans H.left
  have Ptop : Reach (f p) t := Ft ▸ P.keep _ _ _ (reach_trans A.reach Rt) (fun _ _ => ⟨pF,tF⟩)
  exact (le_of_not_gt (fun L => A.gap _ L Fpj (Ptop.lower Fpj.le (reach_le Rt)))).antisymm Fp

include hreg in
/-- A high row at a parent reaching the terminal top cannot
cross a prefix level at the parent's successor. The key is
that the top-fixed copy fixes p exactly, so every finite
ancestor image still reaches p before the repair. -/
theorem high_move_cannot_cross_prefix_through_parent_successor
    (U : QuietObstruction q d t δ) (A : ReachParent p j) (Rt : Reach j t)
    (M : AnyMotion (o) d p) (K : p ⋖ k)
    (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y) (High : t < x n)
    (AK : a ≤ k) (LX : x i ≤ l) (LY : l < y i) :
    ¬PrefixLevel a l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rintro ⟨F,FL,Pin⟩
  have PK : k < x i := by
    apply lt_of_not_ge
    intro X
    have Layer := ((FiniteLayer.base p).next K).lower H.parent X
    exact H.move.ne (marked_finite H.row H.parentMarked.here H.index.le Layer)
  have KL := PK.trans_le LX
  have PL := K.lt.le.trans KL.le
  have Rl := H.reach.lower PL LY.le
  have B := reach_le Rt
  have LT := LY.le.trans H.inside
  have D : ChainActive (o) d p := .inr M
  have PRow := Rows _ A.lt (no_step_of_reach A.reach A.lt) M
  obtain ⟨c,LC⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨Packet⟩ := repair_from_rows_only hreg U M K KL.le Rl LT PRow
    (fun _ L => Rows _ (L.trans A.lt)) (c:=c) F FL
  let Anc := Packet.test.filter (NeedsPin d p)
  let Marks := insert p (Packet.guard ∪ Anc)
  have Mark (v) (V : v ∈ Marks) : Marked (Response n x y E E) (y n) v v := by
    rcases Finset.mem_insert.mp V with rfl|V
    · exact H.parentMarked.here
    rcases Finset.mem_union.mp V with V|V
    · obtain ⟨Cp,Act⟩ := Packet.guard_sound _ V
      exact compatible_control_mark hreg Rows A.lt Cp Act H.row H.bound H.index H.reach H.inside
        H.baseMarked H.parentMarked
    rcases (Finset.mem_filter.mp V).2 with Pin|⟨rfl,_⟩
    · exact H.parentMarked.prior _ Pin
    · exact H.parentMarked.here
  obtain ⟨W,WL,WT⟩ := simultaneous_mark_support Marks Mark
  obtain ⟨T,TL,TT⟩ := geometry_stops_at_every_earlier_output hreg U A D B Earlier Rows
    H.parent H.left H.roof H.openRoof
  let F₀ := {o,d,p,k,l} ∪ Packet.test
  let G := F₀ ∪ ({t,y i} ∪ (W ∪ T))
  have F₀L (z) (m : z ∈ F₀) : z ≤ l := by
    simp only [F₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,D.low.trans PL,PL,KL.le,le_rfl,(Packet.test_range _ m).elim (FL _) (fun H => H.trans KL.le)]
  have Roof := H.row.shape.right _ _ H.index le_rfl
  obtain ⟨f,R,Pos,Fd,Ft⟩ := high_local_respond_fixing_top hreg U D H High G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with m|(rfl|rfl)|m|m
    exacts [(F₀L _ m).trans_lt (LY.trans Roof),High.trans_le (H.row.shape.le _ le_rfl),
      Roof,WL _ m,TL _ m])
  have Sub : F₀ ⊆ G := Finset.subset_union_left
  have PackSub : Packet.test ⊆ F₀ := Finset.subset_union_right
  have FSub : F ⊆ F₀ := Packet.contains.trans PackSub
  have d0 : d ∈ F₀ := by simp [F₀]
  have p0 : p ∈ F₀ := by simp [F₀]
  have k0 : k ∈ F₀ := by simp [F₀]
  have l0 : l ∈ F₀ := by simp [F₀]
  have o0 : o ∈ F₀ := by simp [F₀]
  have yG : y i ∈ G := by simp [G]
  have tG : t ∈ G := by simp [G]
  have Mk := WT _ _ R (fun _ m => by simp [G,m])
  have FP := high_parent_exact_on_test hreg A Rt H R Pos
    (Mk _ (Finset.mem_insert_self _ _)) Ft (Sub p0) yG tG
  have Fy := R.pin _ H.index.le yG
  have SmallL := (Pos.mono _ (Sub l0) _ yG LY).trans_eq Fy
  have FL' (z) (m : z ∈ F₀) : f z ≤ l := by
    rcases (F₀L _ m).eq_or_lt with E|E
    · exact E.symm ▸ SmallL.le.trans LX
    exact ((Pos.mono _ (Sub m) _ (Sub l0) E).trans SmallL).le.trans LX
  have FDp := (Pos.mono _ (Sub d0) _ (Sub p0) M.choose_spec.1).trans_eq FP
  have Rd : Reach (f d) p := FP ▸ Pos.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower D.low (A.lt.le.trans B)) (fun _ _ => ⟨Sub d0,Sub p0⟩)
  obtain ⟨g,Norm,Gde,GB,Eq⟩ : ∃ g, PosCopy (x n) d F₀ g ∧ g d = d ∧
      (∀ z ∈ F₀, g z ≤ l) ∧ (∀ z, d < z → g z = f z) := by
    rcases Fd.eq_or_lt with E|E
    · exact ⟨f,Pos.restrict Sub,E.symm,FL',fun _ _ => rfl⟩
    have M' := (ChainActive.before hreg D Rd E.le).resolve_left E.ne'
    have FJ := FDp.trans A.lt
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
  have Images (z) (m : z ∈ Packet.test) (N : NeedsPin d p z) :
      z ≤ g z ∧ (z < g z → PinnedFrom d z (g z)) ∧ SourceRow (o) d (g z) t δ := by
    rcases N with Pin|⟨rfl,_⟩
    · have zd := Pin.low
      have E := Eq _ zd
      have Zp := ((Pos.mono _ (Sub (PackSub m)) _ (Sub p0) Pin.lt).trans_eq FP)
      have PZ := Mk _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,.inl Pin⟩)))
      have RZ : Reach (f z) p := FP ▸ Pos.keep _ _ _ Pin.reach (fun _ _ => ⟨Sub (PackSub m),Sub p0⟩)
      have GA := PZ.trans_eq E.symm
      have Rg := E.symm ▸ RZ
      have gp := E.trans_lt Zp
      exact ⟨GA,fun h => Pin.trim hreg h Rg,
        Rows _ (gp.trans A.lt) (no_step_of_reach Rg gp)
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

#print axioms high_local_respond_fixing_top
#print axioms high_parent_exact_on_test
#print axioms high_move_cannot_cross_prefix_through_parent_successor
end LogicUnity.CrossRepo.DotJointPinsReachLimitHighParentCopy
