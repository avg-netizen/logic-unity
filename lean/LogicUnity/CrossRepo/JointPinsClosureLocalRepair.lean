import LogicUnity.CrossRepo.JointPinsClosureLocalPacket
import LogicUnity.CrossRepo.JointPinsClosureLocalFixed

/-!
# Repair for an independent bound on the source rows

We use one induction based on Dot’s RowsOnlyWeakRepair for both the
lowered and fixed base. The rows are needed only below κ, for arbitrary
κ above l. No comparison of κ with the ambient bound δ is needed.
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

theorem local_plain_weak_band (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u) (AU : a₀ < u)
    (NC : ¬ReachCofinal u u) (NP : ¬IncomingPin d u)
    (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t) (Lκ : l < κ)
    (RS : SourceRow (o) d u t κ) :
    WeakBandPlans (o) d a₀ u k l c t κ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro F FL
  have du := M.choose_spec.1
  have D := (RS.plain hreg NP NC).restrict du.le R Lκ T (.inr K)
    (QuietObstruction.safe_succ hreg U M K (KL.trans T))
  let G := F ∪ {o,d,u,k}
  let S : Finset Ω := {u}
  have FG : F ⊆ G := Finset.subset_union_left
  have oG : o ∈ G := by simp [G]
  have dG : d ∈ G := by simp [G]
  have uG : u ∈ G := by simp [G]
  have kG : k ∈ G := by simp [G]
  refine ⟨⟨G,S,FG,?_,?_,?_,?_⟩,fun _ m => (Finset.mem_singleton.mp m).symm ▸ AU⟩
  · intro _ m
    obtain rfl := Finset.mem_singleton.mp m
    exact uG
  · intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with m|rfl|rfl|rfl|rfl
    exacts [.inl m,.inr (botElem_le hreg _),.inr (du.le.trans K.le),.inr K.le,.inr le_rfl]
  · intro _ m
    obtain rfl := Finset.mem_singleton.mp m
    exact ⟨Compatible.refl _ _,M⟩
  intro s f P fL Fd Fg _ _ n x y e On L
  obtain ⟨z,Z⟩ := exists_covBy_of_noMaxOrder l
  rcases le_or_gt (y n) k with h|h
  · have Y (i) (g : i ≤ n) : y i ≤ k := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough k f _ = _ from
      if_pos ((e.shape.le _ g).trans (Y _ g))).symm)
      (fun _ g => (show restoreThrough k f _ = _ from if_pos (Y _ g)).symm)
  exact D.keep hreg U T e (fun _ m => ⟨FG (On _ m).1,FG (On _ m).2⟩) P oG dG uG kG
    (Fg _ (Finset.mem_singleton_self _)) (Fd.trans (du.le.trans K.le)) (FL _ (On _ le_rfl).2)
    (fL _ (FG (On _ le_rfl).2)) ((FL _ (On _ le_rfl).2).trans_lt Z.lt)
    (D.fix_below hreg U T z (fun _ h => Z.le_of_lt h))

theorem local_cofinal_weak_band_from_rows (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u) (AU : a₀ < u)
    (Q : ReachCofinal u u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t) (Lκ : l < κ)
    (RS : SourceRow (o) d u t κ) (Rows : SourceRowsBefore (o) d u t κ)
    (Fix : DotJointPinsReachLimitPlanBuild.MarkedFixAt (o) d u u k l c t κ)
    (Low : EarlierWeakBandPlans (o) d a₀ u l c t κ) :
    WeakBandPlans (o) d a₀ u k l c t κ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro F FL
  let S := insert (max d a₀) (F.filter (· < u))
  have NE := Finset.insert_nonempty (max d a₀) (F.filter (· < u))
  have X : S.max' NE < u := (Finset.mem_insert.mp (S.max'_mem NE)).elim
    (fun e => e.trans_lt (max_lt M.choose_spec.1 AU)) (fun e => (Finset.mem_filter.mp e).2)
  have du := M.choose_spec.1
  obtain ⟨v,G,V,Rv,NC,All⟩ := compatible_child_cofinal hreg U ((reach_le R).trans T) M Q _ X
  have H := (S.le_max' _ (Finset.mem_insert_self _ _)).trans_lt G
  have dv := (le_max_left _ _).trans_lt H
  have av := (le_max_right _ _).trans_lt H
  have Mv := (ChainActive.before hreg (.inr M) Rv
    dv.le).resolve_left dv.ne'
  obtain ⟨p,P⟩ := exists_covBy_of_noMaxOrder v
  have pu := le_of_not_gt (P.2 V)
  obtain ⟨LP,LS⟩ := Low _ V av Mv (reach_trans Rv R) _ P (pu.trans (K.le.trans KL)) F FL
  let C : Compatible d v u := ⟨V.le,Rv,All⟩
  obtain ⟨P,PG⟩ := local_make_weak_packet_from_rows hreg U M K KL Lκ R T RS Rows Fix C (pu.trans K.le)
    (fun _ => C.needs_of_noncofinal NC) FL
    (fun _ m x => ((S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,x⟩))).trans G.le).trans P.le) LP
  exact ⟨P,fun _ m => (PG _ m).elim (fun E => E.symm ▸ AU) (LS _)⟩

theorem local_pinned_weak_band_from_rows (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u) (AU : a₀ < u)
    (Pin : PinnedFrom d b u) (AB : a₀ < b)
    (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t) (Lκ : l < κ)
    (RS : SourceRow (o) d u t κ) (Rows : SourceRowsBefore (o) d u t κ)
    (Fix : DotJointPinsReachLimitPlanBuild.MarkedFixAt (o) d u b k l c t κ)
    (Low : EarlierWeakBandPlans (o) d a₀ u l c t κ) :
    WeakBandPlans (o) d a₀ u k l c t κ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro F FL
  obtain ⟨p,P⟩ := exists_covBy_of_noMaxOrder b
  have pu := le_of_not_gt (P.2 Pin.lt)
  obtain ⟨LP,LS⟩ := Low _ Pin.lt AB (Pin.above hreg M) (reach_trans Pin.reach R) _ P
    (pu.trans (K.le.trans KL)) F FL
  obtain ⟨P,PG⟩ := local_make_weak_packet_from_rows hreg U M K KL Lκ R T RS Rows Fix (Compatible.origin hreg Pin) (pu.trans K.le)
    (fun _ => needs_of_proper_origin hreg Pin) FL (fun _ _ x => x.le.trans P.le) LP
  exact ⟨P,fun _ m => (PG _ m).elim (fun E => E.symm ▸ AU) (LS _)⟩

theorem local_weak_repair_from_rows_only (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t) (Lκ : l < κ)
    (RS : SourceRow (o) d u t κ)
    (Rows : ∀ a < u, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ) :
    WeakBandPlans (o) d d u k l c t κ := by
  classical
  suffices H : ∀ c u, AnyMotion (o) d u → SourceRow (o) d u t κ →
      (∀ a < u, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ) →
      Reach u l →
      ∀ k, u ⋖ k → k ≤ l → WeakBandPlans (o) d d u k l c t κ by
    exact H c u M RS Rows R k K KL
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro u
    induction u using WellFoundedLT.induction with
    | ind u iv =>
      intro M RS Rows R K₀ K KL
      have SB : SourceRowsBefore (o) d u t κ := fun _ L A R => Rows _ L (no_step_of_reach R L) A
      have Sm : ∀ z < c, WeakBandPlans (o) d d u K₀ l z t κ :=
        fun _ L => ih _ L _ M RS Rows R _ K KL
      have Lp : EarlierWeakBandPlans (o) d d u l c t κ := by
        intro a L _ Ma Ra k K KL
        exact iv _ L Ma (Rows _ L (no_step_of_reach Ra (K.lt.trans_le KL)) Ma) (fun _ m => Rows _ (m.trans L))
          Ra _ K KL
      by_cases Q : ReachCofinal u u
      · exact local_cofinal_weak_band_from_rows hreg U M M.choose_spec.1 Q K KL R T Lκ RS SB
          (local_marked_fix_from_smaller_plans hreg U M RS SB K T Lκ R (fun _ L => (Sm _ L).standard)) Lp
      by_cases P : IncomingPin d u
      · obtain ⟨b,Pin⟩ := P
        rcases greatest_or_cofinal_origins hreg Pin with ⟨b,B,Max⟩|C
        · have Old : ∀ z < c, EarlierRepairPlans (o) d u l z t κ := by
            intro z Z a L Ma Ra k K KL
            exact (ih _ Z _ Ma (Rows _ L (no_step_of_reach Ra (K.lt.trans_le KL)) Ma) (fun _ m => Rows _ (m.trans L))
              Ra _ K KL).standard
          exact local_pinned_weak_band_from_rows hreg U M M.choose_spec.1 B B.low K KL R T Lκ RS SB
            (local_marked_fix_with_greatest_origin hreg U M RS Q B Max SB K T Lκ R (fun _ L => (Sm _ L).standard) Old) Lp
        exact (Q (fun a L => (C _ L).elim (fun w ⟨r,G⟩ => ⟨w,r,G.lt,G.reach⟩))).elim
      exact local_plain_weak_band hreg U M M.choose_spec.1 Q P K KL R T Lκ RS

theorem local_repair_from_rows_only (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t) (Lκ : l < κ)
    (RS : SourceRow (o) d u t κ)
    (Rows : ∀ a < u, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ)
    :
    RepairPlans (o) d u k l c t κ :=
  (local_weak_repair_from_rows_only hreg U M K KL R T Lκ RS Rows).standard

#print axioms local_plain_weak_band
#print axioms local_cofinal_weak_band_from_rows
#print axioms local_pinned_weak_band_from_rows
#print axioms local_weak_repair_from_rows_only
#print axioms local_repair_from_rows_only

end LogicUnity.CrossRepo.JointPinsClosure
