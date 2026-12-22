import LogicUnity.CrossRepo.JointPinsClosureLocalReset

/-!
# Fixing a marked row by induction on smaller roofs

Bounded forms of Dot’s PlanFixed and PlanPinnedFix. Every use of the
ambient test is justified by the independent inequality l ≤ t.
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

theorem local_marked_fix_from_smaller_plans (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d u) (R : SourceRow (o) d u t κ)
    (Earlier : SourceRowsBefore (o) d u t κ)
    (K : u ⋖ k) (T : l ≤ t) (Lκ : l < κ) (Rl : Reach u l)
    (Smaller : ∀ z < c, RepairPlans (o) d u k l z t κ) :
    MarkedFixAt (o) d u u k l c t κ := by
  classical
  intro n i x y e h C yl s ReachY By V Md Marks Agree Root
  have du := M.choose_spec.1
  have Same := source_agrees_through_next K e Marks Agree
  obtain ⟨a,ha,ua,ak⟩ := Root
  have Eq := Same _ ha.le ak
  have x0 := (Nat.zero_le a).eq_or_lt.elim
    (fun t => (congrArg x t).le.trans ak) (fun t => (e.shape.left _ _ t ha.le).le.trans ak)
  have Xn := lt_of_not_ge fun t => h.not_ge ((Same _ le_rfl t).symm.le.trans t)
  intro F LF
  have kl := h.le.trans yl
  obtain ⟨P⟩ := Smaller _ C F (fun _ m => (LF _ m).le.trans yl)
  let S := P.guard ∪ P.test.filter (NeedsPin d u)
  have Mark (z) (Z : z ∈ S) : Marked (Response n x y E E) (y n) z z := by
    rcases Finset.mem_union.mp Z with m|m
    · obtain ⟨C,M'⟩ := P.guard_sound _ m
      rcases C.le.eq_or_lt with rfl|L
      · exact Marks.here
      exact control_marked hreg C (Earlier L M' C.reach) e V s By ReachY Md Marks
    rcases (Finset.mem_filter.mp m).2 with P|⟨rfl,_⟩
    · exact Marks.prior _ P
    exact Marks.here
  obtain ⟨J,JL,JT⟩ := simultaneous_mark_support S Mark
  obtain ⟨r,B0,nz,rd,LFd,A,AL,AT⟩ := QuietObstruction.earlier_test hreg U e ((yl.trans T).trans_lt U.base.bound) s
    (du.le.trans (reach_le ReachY)) By P.test
  obtain ⟨D,DL,DT⟩ := Md
  obtain ⟨U₁,UL,UT⟩ := Marks.here
  let C' := {o,r,d,u,k,y a,y i} ∪ P.test
  let G := C' ∪ (A ∪ (D ∪ (J ∪ U₁)))
  have sub : C' ⊆ G := Finset.subset_union_left
  have PC : P.test ⊆ C' := Finset.subset_union_right
  have PG := PC.trans sub
  have pL (z) (m : z ∈ P.test) : z < y n :=
    (P.test_range _ m).elim (LF _) (fun t => t.trans_lt h)
  have LL (z) (m : z ∈ C') : z < y n := by
    simp only [C',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _ |>.trans_lt (du.trans (K.lt.trans h)),rd.trans (du.trans (K.lt.trans h)),
      du.trans (K.lt.trans h),K.lt.trans h,h,e.shape.right _ _ ha le_rfl,e.shape.right _ _ s le_rfl,pL _ m]
  obtain ⟨f,Q⟩ := e.respond G (by
    intro z m
    simp only [G,Finset.mem_union] at m
    rcases m with m|m|m|m|m
    exacts [LL _ m,AL _ m,DL _ m,JL _ m,UL _ m])
  have fr := AT _ _ Q (fun _ m => by simp [G,m])
  have fd := DT _ _ Q (fun _ m => by simp [G,m])
  have fu := UT _ _ Q (fun _ m => by simp [G,m])
  have Cfor (z) (m : z ∈ S) := JT _ _ Q (fun _ m => by simp [G,m]) _ m
  have UC : u ∈ C' := by simp [C']
  have aC : y a ∈ C' := by simp [C']
  have fA := (Q.pin _ ha.le (sub aC)).trans Eq
  have fixu : f u = u := by
    rcases (ua.trans_eq Eq).eq_or_lt with H|H
    · exact (congrArg f H).trans (fA.trans H.symm)
    have L := (Q.mono _ (sub UC) _ (sub aC) H).trans_eq fA
    exact fu.antisymm' (K.le_of_lt (L.trans_le (Eq.symm ▸ ak)))
  let Pos : PosCopy (x n) (x 0) C' f := ⟨fun _ m _ p => Q.mono _ (sub m) _ (sub p),
    fun _ m => Q.fix _ (sub m),fun _ m => Q.bound _ (sub m),
    fun _ _ _ e m => Q.keep _ _ _ e (fun _ r => ⟨sub (m _ r).1,sub (m _ r).2⟩)⟩
  have dC : d ∈ C' := by simp [C']
  have EC (z) (m : z ∈ C') (zd : z < d) : z ≤ r := by
    simp only [C',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ zd).elim,(du.not_gt zd).elim,((du.trans K.lt).not_gt zd).elim,
      ((du.le.trans ua).trans_eq Eq).not_gt zd |>.elim, (du.le.trans (reach_le ReachY)).not_gt zd |>.elim,
      LFd _ m zd]
  have N := local_normalize_before_later_origin hreg U du Lκ Earlier M Pos (by simp [C']) dC Rl T
    (fun _ m => (LL _ m).le.trans yl) (fun _ m => (Pos.bound _ m).le.trans ((e.shape.le _ le_rfl).trans yl))
    B0 nz rd (by simp [C']) EC fr UC le_rfl fd
    ((Pos.mono _ dC _ UC du).trans_eq fixu) fixu.ge
  let g := restoreThrough d f
  have gd : g d = d := if_pos le_rfl
  have same (a) (m : d < a) : g a = f a := if_neg m.not_ge
  have gu : g u = u := (same _ du).trans fixu
  have imgBounds (z) (m : z ∈ P.test) : g z ≤ l := by
    unfold g restoreThrough
    split
    exacts [(pL _ m).le.trans yl,(Pos.bound _ (PC m)).le.trans ((e.shape.le _ le_rfl).trans yl)]
  have Mk (z) (m : z ∈ P.guard) : z ≤ g z :=
    (Cfor _ (Finset.mem_union_left _ m)).trans_eq (same _ (P.guard_sound _ m).2.choose_spec.1).symm
  have OM : OriginMoves d u P.test g := by
    intro z m Pin
    rcases Pin with Anc|⟨rfl,_⟩
    · have Gz := Cfor _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,Or.inl Anc⟩))
      have R : Reach (g z) (g u) := N.keep _ _ _ Anc.reach (fun _ _ => ⟨PC m,UC⟩)
      exact ⟨Gz.trans_eq (same _ Anc.low).symm,fun h => Anc.trim hreg h (gu ▸ R)⟩
    exact ⟨gu.ge,fun h => (h.ne gu.symm).elim⟩
  have RI : RowsAtImages (o) d u t κ P.test g := by
    intro z m Pin
    rcases Pin with Anc|⟨rfl,_⟩
    · have H := (N.mono _ (PC m) _ UC Anc.lt).trans_eq gu
      have Ru : Reach (g z) (g u) := N.keep _ _ _ Anc.reach (fun _ _ => ⟨PC m,UC⟩)
      have R' : Reach (g z) u := gu ▸ Ru
      have dm := Anc.low.trans_le (OM _ m (.inl Anc)).1
      exact Earlier H ((ChainActive.before hreg (.inr M) R' dm.le).resolve_left dm.ne') R'
    exact gu.symm ▸ R
  let g' := restoreThrough k g
  have kC : k ∈ C' := by simp [C']
  have gk : k ≤ g k := le_of_not_gt (K.2 (gu.ge.trans_lt (N.mono _ UC _ kC K.lt)))
  refine ⟨g',⟨fun _ m _ r => restore_order N.mono kC gk _ (PC (P.contains m)) _ (PC (P.contains r)),?_,?_,?_,?_⟩,
    fun _ _ a => if_pos a⟩
  · exact fun z m a => if_pos (a.le.trans x0)
  · intro a r m
    rcases le_or_gt (y a) k with h|h
    · exact (show g' (y a) = y a from if_pos h).trans (Same _ r ((e.shape.le _ r).trans h)).symm
    exact (show g' (y a) = g (y a) from if_neg h.not_ge).trans
      ((same _ (du.trans (K.lt.trans h))).trans (Q.pin _ r (PG (P.contains m))))
  · intro z m
    rcases le_or_gt z k with h|h
    · exact (show g' z = z from if_pos h).trans_lt (h.trans_lt Xn)
    exact (show g' z = g z from if_neg h.not_ge).trans_lt (N.bound _ (PC (P.contains m)))
  · intro n x' y' e' O
    exact P.preserve (N.restrict PC) imgBounds gd Mk OM RI e'
      (fun _ m => ⟨(O _ m).1,(O _ m).2⟩) (LF _ (O _ le_rfl).2)

theorem local_marked_fix_with_greatest_origin (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d u) (R : SourceRow (o) d u t κ)
    (NC : ¬ReachCofinal u u) (Pin : PinnedFrom d b u)
    (Max : ∀ a, PinnedFrom d a u → a ≤ b)
    (Earlier : SourceRowsBefore (o) d u t κ)
    (K : u ⋖ k) (T : l ≤ t) (Lκ : l < κ) (Rl : Reach u l)
    (Smaller : ∀ z < c, RepairPlans (o) d u k l z t κ)
    (Lower : ∀ z < c, EarlierRepairPlans (o) d u l z t κ) :
    MarkedFixAt (o) d u b k l c t κ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro n i x y e h C yl s ReachY By V Md Marks Agree Root
  have du := M.choose_spec.1
  have Same := source_agrees_through_next K e Marks Agree
  obtain ⟨a,ha,ba,ak⟩ := Root
  have Eq := Same _ ha.le ak
  have x0 := (Nat.zero_le a).eq_or_lt.elim
    (fun t => (congrArg x t).le.trans ak) (fun t => (e.shape.left _ _ t ha.le).le.trans ak)
  have Xn := lt_of_not_ge fun t => h.not_ge ((Same _ le_rfl t).symm.le.trans t)
  intro F LF
  have kl := h.le.trans yl
  obtain ⟨P⟩ := Smaller _ C F (fun _ m => (LF _ m).le.trans yl)
  have pL (z) (m : z ∈ P.test) : z < y n :=
    (P.test_range _ m).elim (LF _) (fun t => t.trans_lt h)
  obtain ⟨kb,Kb⟩ := exists_covBy_of_noMaxOrder b
  have Mb := Pin.above hreg M
  have kbU := (le_of_not_gt (Kb.2 Pin.lt)).lt_of_ne fun e =>
    QuietObstruction.safe_succ hreg U Mb Kb (e.le.trans ((reach_le Rl).trans T)) (e.symm ▸ M)
  have kbL := kbU.le.trans (reach_le Rl)
  have PR := reach_trans Pin.reach Rl
  obtain ⟨Q⟩ := Lower _ C _ Pin.lt Mb PR kb Kb kbL P.test (fun _ m => (pL _ m).le.trans yl)
  let S := P.guard ∪ (Q.guard ∪ (Q.test.filter (NeedsPin d b) ∪ {u,b}))
  have Mark (z) (Z : z ∈ S) : Marked (Response n x y E E) (y n) z z := by
    simp only [S,Finset.mem_union,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at Z
    rcases Z with m|m|⟨_,m⟩|rfl|rfl
    · obtain ⟨C,M'⟩ := P.guard_sound _ m
      rcases C.le.eq_or_lt with rfl|L
      · exact Marks.here
      exact control_marked hreg C (Earlier L M' C.reach) e V s By ReachY Md Marks
    · obtain ⟨CQ,M'⟩ := Q.guard_sound _ m
      let C := CQ.trans (Compatible.origin hreg Pin)
      exact control_marked hreg C (Earlier (CQ.le.trans_lt Pin.lt) M' C.reach) e V s By ReachY Md Marks
    · have Z := needs_of_proper_origin hreg Pin m
      rcases Z with Z|⟨eq,_⟩
      · exact Marks.prior _ Z
      exact eq.symm ▸ Marks.here
    · exact Marks.here
    exact Marks.prior _ Pin
  obtain ⟨J,JL,JT⟩ := simultaneous_mark_support S Mark
  obtain ⟨r,B0,nz,rd,LFd,A,AL,AT⟩ := QuietObstruction.earlier_test hreg U e ((yl.trans T).trans_lt U.base.bound) s
    (du.le.trans (reach_le ReachY)) By Q.test
  obtain ⟨D,DL,DT⟩ := Md
  let C' := {o,r,d,b,kb,u,k,y a,y i} ∪ Q.test
  let G := C' ∪ (A ∪ (D ∪ J))
  have sub : C' ⊆ G := Finset.subset_union_left
  have QC : Q.test ⊆ C' := Finset.subset_union_right
  have PC := Q.contains.trans QC
  have qL (z) (m : z ∈ Q.test) : z < y n :=
    (Q.test_range _ m).elim (pL _) (fun t => t.trans_lt (kbU.trans (K.lt.trans h)))
  have LL (z) (m : z ∈ C') : z < y n := by
    simp only [C',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _ |>.trans_lt (du.trans (K.lt.trans h)),rd.trans (du.trans (K.lt.trans h)),
      du.trans (K.lt.trans h),Pin.lt.trans (K.lt.trans h),kbU.trans (K.lt.trans h),K.lt.trans h,h,
      e.shape.right _ _ ha le_rfl,e.shape.right _ _ s le_rfl,qL _ m]
  obtain ⟨f,W⟩ := e.respond G (by
    intro z m
    simp only [G,Finset.mem_union] at m
    rcases m with m|m|m|m
    exacts [LL _ m,AL _ m,DL _ m,JL _ m])
  have fr := AT _ _ W (fun _ m => by simp [G,m])
  have fd := DT _ _ W (fun _ m => by simp [G,m])
  have MarkF (z) (m : z ∈ S) := JT _ _ W (fun _ m => by simp [G,m]) _ m
  have fu := MarkF u (by simp [S])
  have fb := MarkF b (by simp [S])
  have uC : u ∈ C' := by simp [C']
  have kC : k ∈ C' := by simp [C']
  have bC : b ∈ C' := by simp [C']
  have aC : y a ∈ C' := by simp [C']
  have fA := W.pin _ ha.le (sub aC)
  have fbK : f b ≤ k := (ba.trans_eq Eq).eq_or_lt.elim
    (fun e => (congrArg f e).le.trans (fA.le.trans ak))
    (fun e => (W.mono _ (sub bC) _ (sub aC) e).le.trans (fA.le.trans ak))
  let Pos : PosCopy (x n) (x 0) C' f := ⟨fun _ m _ p => W.mono _ (sub m) _ (sub p),
    fun _ m => W.fix _ (sub m),fun _ m => W.bound _ (sub m),
    fun _ _ _ e m => W.keep _ _ _ e (fun _ r => ⟨sub (m _ r).1,sub (m _ r).2⟩)⟩
  have PC0 := (Pin.pin.choose_spec.pull (reach_refl _) Pin.lt K).map Pos bC uC kC
  have Cof := PC0.cofinal (Pos.mono _ bC _ uC Pin.lt)
  have fbu : f b < u := by
    apply lt_of_not_ge
    intro L
    rcases L.eq_or_lt with E|E
    · exact NC (E.symm ▸ Cof)
    exact Cof.no_step ⟨_,((le_of_not_gt (K.2 E)).antisymm fbK) ▸ K⟩
  have dC : d ∈ C' := by simp [C']
  have fdu := (Pos.mono _ dC _ bC Pin.low).trans fbu
  have EC (z) (m : z ∈ C') (zd : z < d) : z ≤ r := by
    simp only [C',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ zd).elim,(Pin.low.not_gt zd).elim,
      ((Pin.low.trans Kb.lt).not_gt zd).elim,(du.not_gt zd).elim,((du.trans K.lt).not_gt zd).elim,
      ((Pin.low.le.trans (ba.trans (e.shape.le _ ha.le))).not_gt zd).elim,
      ((du.le.trans (reach_le ReachY)).not_gt zd).elim,LFd _ m zd]
  have N := local_normalize_before_later_origin hreg U du Lκ Earlier M Pos (by simp [C']) dC Rl T
    (fun _ m => (LL _ m).le.trans yl) (fun _ m => (Pos.bound _ m).le.trans ((e.shape.le _ le_rfl).trans yl))
    B0 nz rd (by simp [C']) EC fr uC le_rfl fd fdu fu
  let g := restoreThrough d f
  have gd : g d = d := if_pos le_rfl
  have same (a) (m : d < a) : g a = f a := if_neg m.not_ge
  have gu := fu.trans_eq (same _ du).symm
  have gb := fb.trans_eq (same _ Pin.low).symm
  have BG (z) (m : z ∈ C') : g z ≤ l := by
    unfold g restoreThrough
    split
    exacts [(LL _ m).le.trans yl,(Pos.bound _ m).le.trans ((e.shape.le _ le_rfl).trans yl)]
  have bru : Reach (g b) u := (same _ Pin.low).symm ▸ PC0.reach.lower fbu.le fu
  have BR (h : b < g b) := Pin.trim hreg h bru
  have Qm (z) (m : z ∈ Q.guard) : z ≤ g z :=
    (MarkF _ (by simp [S,m])).trans_eq (same _ (Q.guard_sound _ m).2.choose_spec.1).symm
  have OM : OriginMoves d b Q.test g := by
    intro z m Need
    have U' := needs_of_proper_origin hreg Pin Need
    have az := U'.elim (fun A => A.low) (fun s => s.1.symm ▸ du)
    have Fz := (MarkF _ (by simp [S,m,Need])).trans_eq (same _ az).symm
    refine ⟨Fz,?_⟩
    intro L
    rcases Need with A|⟨rfl,_⟩
    · exact raised_ancestors_inherit_pin hreg A gb BR N (QC m) bC L
    exact BR L
  have RI : RowsAtImages (o) d b t κ Q.test g := by
    intro z m Need
    have Z : z ≤ b := Need.elim (fun A => A.lt.le) (fun h => h.1.le)
    have V : g z ≤ g b := Z.eq_or_lt.elim (fun e => (congrArg g e).le)
      (fun e => (N.mono _ (QC m) _ bC e).le)
    have L := V.trans_lt ((same _ Pin.low).trans_lt fbu)
    have ReachU : Reach (g z) u := by
      rcases Need with A|⟨rfl,_⟩
      · exact reach_trans (N.keep _ _ _ A.reach (fun _ _ => ⟨QC m,bC⟩)) bru
      exact bru
    have dz := Need.elim (fun A => A.low) (fun E => E.1.symm ▸ Pin.low)
    have dG := dz.trans_le (OM _ m Need).1
    exact Earlier L ((ChainActive.before hreg (.inr M) ReachU dG.le).resolve_left dG.ne') ReachU
  let g' := restoreThrough kb g
  have sameHigh (z) (H : kb < z) : g' z = f z :=
    (show g' z = g z from if_neg H.not_ge).trans (same _ (Pin.low.trans (Kb.lt.trans H)))
  have kbC : kb ∈ C' := by simp [C']
  have gkb : kb ≤ g kb := le_of_not_gt (Kb.2 (gb.trans_lt (N.mono _ bC _ kbC Kb.lt)))
  have G' : PosCopy (x n) d P.test g' := by
    refine ⟨fun _ m _ p => restore_order N.mono kbC gkb _ (PC m) _ (PC p),
      fun _ _ h => if_pos (h.le.trans (Pin.low.le.trans Kb.le)),?_,?_⟩
    · intro z m
      rcases le_or_gt z kb with Kz|Kz
      · exact (show g' z = z from if_pos Kz).trans_lt (Kz.trans_lt (gkb.trans_lt (N.bound _ kbC)))
      exact (show g' z = g z from if_neg Kz.not_ge).trans_lt (N.bound _ (PC m))
    intro n x y e On
    exact Q.preserve (N.restrict QC) (fun _ m => BG _ (QC m)) gd Qm OM RI e
      (fun _ m => ⟨(On _ m).1,(On _ m).2⟩) (pL _ (On _ le_rfl).2)
  have Mk (z) (m : z ∈ P.guard) : z ≤ g' z := by
    rcases le_or_gt z kb with h|h
    · exact (show g' z = z from if_pos h).ge
    exact (MarkF _ (by simp [S,m])).trans_eq (sameHigh _ h).symm
  have Moves : OriginMoves d u P.test g' := by
    intro a m H
    rcases H with A|⟨rfl,C⟩
    · have T := (Max _ A).trans Kb.le
      exact ⟨(if_pos T : g' a = a).ge,fun h => (h.ne (if_pos T : g' a = a).symm).elim⟩
    exact (NC C).elim
  have Im : RowsAtImages (o) d u t κ P.test g' := by
    intro a m H
    rcases H with A|⟨rfl,C⟩
    · rw [show g' a = a from if_pos ((Max _ A).trans Kb.le)]
      exact Earlier A.lt (A.above hreg M) A.reach
    exact (NC C).elim
  have Gup : ∀ a ∈ P.test, g' a ≤ l := by
    intro a m
    unfold g' restoreThrough
    split
    exacts [(pL _ m).le.trans yl,BG _ (PC m)]
  let out := restoreThrough k g'
  have K' : k ≤ g' k := by
    rw [sameHigh _ (kbU.trans K.lt)]
    exact le_of_not_gt (K.2 (fu.trans_lt (Pos.mono _ uC _ kC K.lt)))
  have Ug' : OrderOn C' g' := restore_order N.mono kbC gkb
  refine ⟨out,⟨fun _ m _ p => restore_order Ug' kC K' _ (PC (P.contains m)) _ (PC (P.contains p)),
    fun _ _ r => if_pos (r.le.trans x0),?_,?_,?_⟩,fun _ _ h => if_pos h⟩
  · intro a r m
    rcases le_or_gt (y a) k with L|L
    · exact (show out (y a) = y a from if_pos L).trans (Same _ r ((e.shape.le _ r).trans L)).symm
    exact (show out (y a) = g' (y a) from if_neg L.not_ge).trans
      ((sameHigh _ (kbU.trans (K.lt.trans L))).trans (W.pin _ r (sub (PC (P.contains m)))))
  · intro z m
    rcases le_or_gt z k with L|L
    · exact (show out z = z from if_pos L).trans_lt (L.trans_lt Xn)
    exact (show out z = g' z from if_neg L.not_ge).trans_lt (G'.bound _ (P.contains m))
  · intro n x' y' e' O
    have gd : g' d = d := if_pos (Pin.low.le.trans Kb.le)
    exact P.preserve G' Gup gd Mk Moves Im e'
      (fun _ m => ⟨(O _ m).1,(O _ m).2⟩) (LF _ (O _ le_rfl).2)

#print axioms local_marked_fix_from_smaller_plans
#print axioms local_marked_fix_with_greatest_origin

end LogicUnity.CrossRepo.JointPinsClosure
