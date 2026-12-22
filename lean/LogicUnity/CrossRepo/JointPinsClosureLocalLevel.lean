import LogicUnity.CrossRepo.JointPinsClosureLocalControl

/-!
# The level theorem below a restricted row bound

In the SeamRow, SeamKeep and SeamLevel arguments the horizon of any
intermediate child is strictly below the final child. Thus the local
repair suffices for all applications to rows supported there.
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
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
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

theorem local_fix_from_parent (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (G : SourceGeometry (o) d p a t κ l)
    (Lκ : l < κ)
    (Rows : ∀ v < a, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t κ)
    (M : AnyMotion (o) d a) (K : a ⋖ k)
    (e : E n x y) (h : k < y n) (yl : y n ≤ l) (s : i < n) (R : Reach a (y i))
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : SourceMark d a n x y) (Eq : ∀ w ≤ n, x w ≤ a → x w = y w)
    (Pin : RootPin p k n x) : FixThrough k n x y := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have KL := h.le.trans yl
  have T := G.bound
  have V := yl.trans_lt Lκ
  have Y := (e.shape.right _ _ s le_rfl).le.trans (yl.trans T)
  have NC := G.parent.no_cofinal
  have SB : SourceRowsBefore (o) d a t κ := fun _ L A R => Rows _ L (no_step_of_reach R L) A
  obtain ⟨w,sw,pw,wk⟩ := Pin
  by_cases P : IncomingPin d a
  · obtain ⟨b,B⟩ := P
    rcases greatest_or_cofinal_origins hreg B with ⟨b,B,Max⟩|Cof
    · have Sm : ∀ z < κ, RepairPlans (o) d a k l z t κ :=
        fun _ _ => local_repair_from_rows_only hreg U M K KL G.top.1 T Lκ G.row Rows
      have Low : ∀ z < κ, EarlierRepairPlans (o) d a l z t κ := by
        intro z _ v L Av Rv r K' RL
        exact local_repair_from_rows_only hreg U Av K' RL Rv T Lκ
          (Rows _ L (no_step_of_reach Rv (K'.lt.trans_le RL)) Av)
          (fun _ m => Rows _ (m.trans L))
      exact local_marked_fix_with_greatest_origin hreg U M G.row NC B Max SB K T Lκ G.top.1 Sm Low
        e h V yl s R Y V Md Marks Eq ⟨w,sw,(origin_before_parent G.parent B).trans pw,wk⟩
    obtain ⟨b,hb,Pb⟩ := Cof _ G.parent.lt
    exact (hb.not_ge (origin_before_parent G.parent Pb)).elim
  have A := (G.row.plain hreg P NC).restrict M.choose_spec.1.le G.top.1
    Lκ T (.inr K) (QuietObstruction.safe_succ hreg U M K (KL.trans T))
  obtain ⟨r,W⟩ := exists_covBy_of_noMaxOrder l
  exact A.fix_below hreg U T r (fun _ => W.le_of_lt) e h (yl.trans_lt W.lt) s
    (reach_le R) Md ⟨w,sw,D.low.trans pw,wk⟩

theorem local_marked_parent_restore (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (G : SourceGeometry (o) d p a t κ l)
    (Lκ : l < κ)
    (Rows : ∀ v < a, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t κ)
    (M : AnyMotion (o) d a)
    (e : E n x y) (m : On F n x y) (P : PosCopy a p F f)
    (B : b ∈ F) (L : b < a) (Z : b ≤ f b)
    (yl : y n ≤ l) (s : i < n) (R : Reach a (y i))
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : SourceMark d a n x y) (Eq : ∀ w ≤ n, x w ≤ a → x w = y w) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder a
  have V := L.trans ((reach_le R).trans_lt (e.shape.right _ _ s le_rfl))
  have Same := source_agrees_through_next K e Marks Eq
  rcases le_or_gt (y n) k with h|h
  · have Y (w) (v : w ≤ n) : x w = y w := Same _ v ((e.shape.le _ v).trans
      (v.eq_or_lt.elim (fun z => (congrArg y z).le.trans h)
        (fun z => (e.shape.right _ _ z le_rfl).le.trans h)))
    exact (E.refl (image_shape e.shape (restore_order P.mono B Z) m).left).congr
      (fun _ _ => rfl) (fun _ v => congrArg _ (Y _ v))
  apply keep_root_pin hreg e m P B Z V (fun _ v x => Eq _ v (x.trans L.le))
  rintro ⟨w,sw,pw,wb⟩ A H
  obtain ⟨g,Q,J⟩ := local_fix_from_parent hreg U D G Lκ Rows M K e h yl s R Md Marks Eq
    ⟨w,sw,pw,wb.trans (L.le.trans K.le)⟩ A H
  exact ⟨g,Q,fun _ m b' => J _ m (b'.trans (L.le.trans K.le))⟩

theorem local_parent_restore (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (G : SourceGeometry (o) d p a t κ l)
    (Lκ : l < κ)
    (Rows : ∀ v < a, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t κ)
    (P : PosCopy a p F f) (fix : ∀ z ∈ F, z ≤ p → f z = z)
    (B : b ∈ F) (A : a ∈ F) (dF : d ∈ F)
    (pb : p ≤ b) (L : b < a) (Z : b ≤ f b)
    (I : ∀ z ∈ F, z < a → z ≤ b)
    (e : E n x y) (m : On F n x y) (yl : y n ≤ l)
    (Cat : ∀ c, LeastUnmarkedAncestor d a (n,x,y) c → c ∈ F) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  have T := G.bound
  have V := (yl.trans T).trans_lt U.base.bound
  have da := D.low.trans_lt G.parent.lt
  rcases lt_or_ge (y n) a with h|h
  · have Y (w) (v : w ≤ n) : y w < a := v.eq_or_lt.elim
      (fun z => (congrArg y z).trans_lt h) (fun z => (e.shape.right _ _ z le_rfl).trans h)
    exact e.congr
      (fun _ v => (show restoreThrough b f _ = _ from if_pos
        (I _ (m _ v).1 ((e.shape.le _ v).trans_lt (Y _ v)))).symm)
      (fun _ v => (show restoreThrough b f _ = _ from if_pos (I _ (m _ v).2 (Y _ v))).symm)
  by_cases J : ∃ i < n, a ≤ y i
  · obtain ⟨i,s,g⟩ := J
    have Y := (e.shape.right _ _ s le_rfl).le.trans yl
    have R := (show Reach a l from G.top.1).lower g Y
    have W := L.trans_le g
    have Dn := (m n le_rfl).2
    have Di := (m i s.le).2
    by_cases M : AnyMotion (o) d a
    · by_cases Md : Marked (Response n x y E E) (y n) d d
      · have SB : SourceRowsBefore (o) d a t κ := fun _ L A R => Rows _ L (no_step_of_reach R L) A
        rcases local_split_with_least_ancestor_from_rows hreg M G.row SB e (yl.trans_lt Lκ) s R (Y.trans T) Md with
          ⟨Marks,Eq⟩|⟨c,H,Cof,_,Pin,X,Least⟩
        · exact local_marked_parent_restore hreg U D G Lκ Rows M e m P B L Z yl s R Md Marks Eq
        have Pc := H.resolve_left (fun r => G.parent.no_cofinal (r ▸ Cof))
        have cF := Cat c Least
        have Cp := origin_before_parent G.parent Pc
        have E := fix c cF Cp
        have A' := Pin.map P cF Di Dn
        have Cy := P.mono _ cF _ Di X.motion.1
        rw [E] at A' Cy
        have Mc := Pc.above hreg M
        have Rc := Rows _ Pc.lt (no_step_of_reach Pc.reach Pc.lt) Mc
        have H' := local_source_row_forces_pin_step hreg U A' Mc.choose_spec.1.le Cy
          ((P.bound _ Dn).le.trans (G.longer.le.trans T)) ((P.bound _ Dn).trans (G.longer.trans Lκ)) Rc
        exact X.restore s e m P.mono B Z (Cp.trans pb) W H' A'
      have X := QuietObstruction.exceptional hreg U e V s (da.le.trans g) (Y.trans T) Md
      have Pin := QuietObstruction.direct hreg U X.motion (yl.trans T)
      have A' := Pin.map P dF Di Dn
      have Dy := P.mono _ dF _ Di X.motion.1
      rw [fix _ dF D.low] at A' Dy
      have H' := U.immediate hreg (A'.motion ((botElem_le hreg _).trans_lt U.limit.1) Dy)
      exact X.restore s e m P.mono B Z (D.low.trans pb) W H' A'
    have Ctl := (G.row.ordinary hreg M da).local_control hreg U da M G.top.1 T Lκ
    exact Ctl.lower_high hreg e m P B L Z yl (g.trans_lt (e.shape.right _ _ s le_rfl)) s g
  push Not at J
  exact lower_flat e m P B A pb L Z G.flat G.parent.reach
    ((show Reach a l from G.top.1).lower h yl) h (P.bound _ (m _ le_rfl).2) I J

theorem local_parent_child_no_age (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (G : SourceGeometry (o) d p a t κ l)
    (Lκ : l < κ)
    (Rows : ∀ v < a, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t κ)
    (Levels : ∀ v, p < v → v < a → ∃ b, v ≤ b ∧ b < a ∧ PrefixLevel p b)
    (L : l < r) (H : Age p a r) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
  apply K.lt.not_ge
  apply G.top.2
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => G.longer.le.trans K.le⟩,?_⟩
  intro F low
  obtain ⟨F',Inc,Range,Cat⟩ := finite_ancestor_packet F d a
  let A := insert p (F'.filter (· < a))
  have NE : A.Nonempty := Finset.insert_nonempty _ _
  let z := A.max' NE
  have pz : p ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
  have za : z < a := (Finset.mem_insert.mp (A.max'_mem NE)).elim
    (fun e => e.trans_lt G.parent.lt) (fun w => (Finset.mem_filter.mp w).2)
  have Ex : ∃ b, z ≤ b ∧ b < a ∧ PrefixLevel p b := by
    rcases pz.eq_or_lt with e|h
    · exact ⟨p,e.ge,G.parent.lt,PrefixLevel.base _⟩
    exact Levels _ h za
  obtain ⟨b,zb,ba,W,WL,Pin⟩ := Ex
  have pb := pz.trans zb
  have db := D.low.trans pb
  let T := {d,b,a} ∪ (W ∪ F')
  have B : b ∈ T := by simp [T]
  have J : a ∈ T := by simp [T]
  have dT : d ∈ T := by simp [T]
  have Sub : F' ⊆ T := Finset.subset_union_right.trans Finset.subset_union_right
  have I := Inc.trans Sub
  have TL (v) (m : v ∈ T) : v ≤ l := by
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    have BL := ba.le.trans G.longer.le
    rcases m with (rfl|rfl|rfl)|m|m
    · exact db.trans BL
    · exact BL
    · exact G.longer.le
    · exact (WL _ m).trans BL
    rcases Range _ m with w|rfl|P
    exacts [K.le_of_lt (low _ w),G.longer.le,P.lt.le.trans G.longer.le]
  have Cut (v) (m : v ∈ T) (h : v < a) : v ≤ b := by
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m|m
    exacts [db,le_rfl,(lt_irrefl _ h).elim,WL _ m,
      (A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,h⟩))).trans zb]
  obtain ⟨f,R⟩ := E.respond H T (fun v m => (TL _ m).trans_lt L)
  have P : PosCopy a p T f := ⟨R.mono,R.fix,R.bound,R.keep⟩
  have fixed (v) (m : v ∈ T) (h : v ≤ p) : f v = v := by
    rcases h.eq_or_lt with rfl|h
    exacts [R.pin 0 (by decide) m,P.fix _ m h]
  have Z := Pin T (Finset.subset_union_left.trans Finset.subset_union_right) _ _ _ P fixed
  refine ⟨restoreThrough b f,fun _ i _ s => restore_order P.mono B Z _ (I i) _ (I s),
    fun _ i h => if_pos (Cut _ (I i) h),fun _ _ i => (lt_irrefl _ (low _ i)).elim,?_,?_⟩
  · intro v m
    rcases le_or_gt v b with h|h
    · exact (show restoreThrough b f v = v from if_pos h).trans_lt (h.trans_lt ba)
    exact (show restoreThrough b f v = f v from if_neg h.not_ge).trans_lt (P.bound _ (I m))
  intro n x y e m
  exact local_parent_restore hreg U D G Lκ Rows P fixed B J dT pb ba Z Cut e
    (fun _ r => ⟨I (m _ r).1,I (m _ r).2⟩) (TL _ (I (m _ le_rfl).2))
    (fun _ h => Sub (Cat _ _ _ e m _ h))

theorem local_no_age_to_child (U : QuietObstruction q d t δ)
    (Jκ : j < κ) (Early : EarlierSourceGeometry (o) d j t κ)
    (Rows : ∀ v < j, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t κ)
    (D : ChainActive (o) d p) (A : ReachParent p r) (V : r ≤ j)
    (L : b < r) (H : Age p b r) : False := by
  obtain ⟨a,pa,ab,R,Lev⟩ := first_age hreg H
  have ar := ab.trans_lt L
  have N : ¬Step a := by
    rintro ⟨z,K⟩
    have P : PrefixLevel p z := by
      rcases (K.le_of_lt pa).eq_or_lt with e|h
      · exact e ▸ PrefixLevel.base _
      obtain ⟨s,zs,sa,Ps⟩ := Lev _ h K.lt
      exact (le_antisymm (K.le_of_lt sa) zs) ▸ Ps
    exact ar.not_ge ((P.next K).blocks R le_rfl)
  have Pa : ReachParent p a := by
    refine ⟨pa,A.reach.lower pa.le ar.le,?_⟩
    intro c pc ca T
    obtain ⟨s,cs,sa,Ps⟩ := Lev _ pc ca
    have Rd : Age p c r := E.comp (E.param T pc) R
    exact (sa.trans ar).not_ge (Ps.blocks Rd cs)
  have aj := ar.trans_le V
  obtain ⟨l,G⟩ := Early _ aj N _ D Pa
  have lr := lt_of_not_ge fun h => A.gap _ pa ar
    ((show Reach a l from G.top.1).lower ar.le h)
  exact local_parent_child_no_age hreg U D G (lr.trans (V.trans_lt Jκ)) (fun _ h => Rows _ (h.trans aj)) Lev lr R

theorem local_levels_to_child (U : QuietObstruction q d t δ)
    (Jκ : j < κ) (Early : EarlierSourceGeometry (o) d j t κ)
    (Rows : ∀ v < j, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t κ)
    (D : ChainActive (o) d p) (A : ReachParent p r) (V : r ≤ j)
    (g : p ≤ b) (L : b < r) :
    ∃ z, b ≤ z ∧ z < r ∧ PrefixLevel p z := by
  rcases g.eq_or_lt with rfl|h
  · exact ⟨_,le_rfl,L,PrefixLevel.base _⟩
  exact missing_age hreg h L.le (local_no_age_to_child hreg U Jκ Early Rows D A V L)

#print axioms local_fix_from_parent
#print axioms local_marked_parent_restore
#print axioms local_parent_restore
#print axioms local_parent_child_no_age
#print axioms local_no_age_to_child
#print axioms local_levels_to_child

end LogicUnity.CrossRepo.JointPinsClosure
