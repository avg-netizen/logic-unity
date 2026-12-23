import LogicUnity.CrossRepo.DotJointPinsAccumulationThinRows

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c c₀ d p q t : Ω} {n : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r r₀ δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}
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

abbrev ThinImmediateBetween := @ImmediateBetween

theorem ThinImmediateBetween.first (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r₀ t δ) (L : ThinImmediateBetween (o) d r₀ c)
    (Rp : r₀ ≤ p) (M : AnyMotion (o) d p) (e : E n x y) (V : y n < c) (B : y n ≤ t)
    (s : i < n) (R : Reach p (y i)) (X : p ≤ x i)
    (Md : Marked (Response n x y E E) (y n) d d)
    (pv : p < v) (vl : v ≤ y i)
    (W : Marked (Response n x y E E) (y n) p v)
    (Min : ∀ z, p ≤ z → z < v → ¬Marked (Response n x y E E) (y n) p z)
    (K : v ⋖ j) (Room : j ≤ y i ∨ x i < y i ∨ Reach p j) : y n ≤ j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra! J
  obtain ⟨l, H⟩ := exists_covBy_of_noMaxOrder j
  have dp := M.choose_spec.1
  have od := (botElem_le hreg _).trans_lt U.limit.1
  have op := od.trans dp
  have Y := e.shape.right _ _ s le_rfl
  have D := row_system hreg e s op (R.lower X (e.shape.le _ s.le))
  have N := D.rise pv vl W Min K
  have Act := moves_chain hreg M ⟨_, N⟩
  obtain ⟨b, P⟩ := exists_covBy_of_noMaxOrder p
  have vb := le_of_not_gt (P.2 pv)
  have bv := vb.lt_of_ne fun h => QuietObstruction.safe_succ hreg U M (h ▸ P)
    (vl.trans (Y.le.trans B)) Act
  have lc := (le_of_not_gt (H.2 J)).trans_lt V
  refine (L Rp M (R.lower pv.le vl) (motion_of_tight_pairs hreg K H pv op ?_) lc).2 K.lt H.lt
  intro F LF
  obtain ⟨A, AL, AT⟩ := Md
  obtain ⟨S', SL, ST⟩ := W
  let T := {o, d, p, v, j, y i} ∪ (A ∪ (S' ∪ F))
  obtain ⟨G, f, Q, I, Low⟩ := D.compress_to pv vl Min (F := T) (by
    intro z h
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | h | h | h
    exacts [op.trans (pv.trans (K.lt.trans J)), dp.trans (pv.trans (K.lt.trans J)),
      pv.trans (K.lt.trans J), K.lt.trans J, J, Y, AL _ h, SL _ h, (LF _ h).trans_lt J])
  have oG : o ∈ G := I (by simp [T])
  have dG : d ∈ G := I (by simp [T])
  have pG : p ∈ G := I (by simp [T])
  have vG : v ∈ G := I (by simp [T])
  have jG : j ∈ G := I (by simp [T])
  have yG : y i ∈ G := I (by simp [T])
  have P' := D.copy _ _ Q
  have fo := D.start _ _ Q oG
  have Z := N.map P' oG pG vG jG
  rw [fo] at Z
  have fd := AT _ _ Q (fun _ h => I (by simp [T, h]))
  have df := fd.trans_lt (P'.mono _ dG _ pG dp)
  have fv := ST _ _ Q (fun _ h => I (by simp [T, h]))
  have fp := Low _ (by simp [T]) pv
  have RF : Reach (f p) (f v) := P'.keep _ _ _ (R.lower pv.le vl) (fun _ _ => ⟨pG, vG⟩)
  have rfp : r₀ ≤ f p := PB.source_above (Rp.trans fv) df RF
  have Mf := (ChainActive.before hreg (.inr M) (RF.lower fp.le fv) df.le).resolve_left df.ne'
  have Mv := moves_chain hreg Mf ⟨_, Z⟩
  have fc := (P'.bound _ jG).trans_le (e.shape.le _ le_rfl)
  have Step' := L rfp Mf RF Z (fc.trans V)
  have X' := Q.pin _ s.le yG
  have fv' := (vl.eq_or_lt.elim (fun h => (congrArg f h).le)
    (fun h => (P'.mono _ vG _ yG h).le)).trans_eq X'
  have PJ := fv.trans Step'.le
  have R' : Reach p (f j) := by
    rcases Room with h | h | h
    · exact R.lower PJ (((h.eq_or_lt.elim (fun h => (congrArg f h).le)
        (fun h => (P'.mono _ jG _ yG h).le)).trans_eq X').trans (e.shape.le _ s.le))
    · exact R.lower PJ (le_of_not_gt (Step'.2 (fv'.trans_lt h)))
    rcases le_or_gt j (y i) with h' | h'
    · exact R.lower PJ (((h'.eq_or_lt.elim (fun t => (congrArg f t).le)
        (fun t => (P'.mono _ jG _ yG t).le)).trans_eq X').trans (e.shape.le _ s.le))
    exact h.lower PJ (le_of_not_gt (Step'.2 ((fv'.trans (e.shape.le _ s.le)).trans_lt h')))
  let F' := {o, v, j} ∪ F
  have Inc : F' ⊆ T := by
    intro z h
    simp only [F', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with (rfl | rfl | rfl) | h <;> simp [T, *]
  have U' (z) (h : z ∈ F') : z ≤ j := by
    simp only [F', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with (rfl | rfl | rfl) | h
    exacts [botElem_le hreg _, K.le, le_rfl, LF _ h]
  obtain ⟨g, E, Gv, _, Same⟩ := tighten_last_pair_at hreg U (P'.restrict (Inc.trans I)) op.le
    (by simp [F']) (by simp [F']) K U' (fun _ h => Low _ (Inc h)) Mv Step' (fc.le.trans B) R' fv P bv
  exact ⟨g, E.restrict Finset.subset_union_right, (Same _ (by simp [F']) (op.trans pv)).trans fo, Gv⟩

theorem ThinImmediateBetween.mark (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r₀ t δ) (L : ThinImmediateBetween (o) d r₀ c)
    (Rp : r₀ ≤ p) (M : AnyMotion (o) d p) (e : E n x y) (V : y n < c) (B : y n ≤ t)
    (s : i < n) (R : Reach p (y i)) (X : p ≤ x i)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Z : ¬AnyMotion (o) d (y i) ∨ (x i < y i ∧ ¬y i ⋖ y n)) :
    Marked (Response n x y E E) (y n) p p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have op := (botElem_le hreg _).trans_lt M.choose_spec.1
  have D := row_system hreg e s op (R.lower X (e.shape.le _ s.le))
  obtain ⟨v, ⟨l, W⟩, N⟩ := (@wellFounded_lt Ω _ _).has_min
    {v | p ≤ v ∧ Marked (Response n x y E E) (y n) p v} ⟨y i, D.band, D.mark⟩
  have h := le_of_not_gt (N _ ⟨D.band, D.mark⟩)
  rcases l.eq_or_lt with rfl | pv
  · exact W
  have Min : ∀ z, p ≤ z → z < v → ¬Marked (Response n x y E E) (y n) p z :=
    fun z g k H => N _ ⟨g, H⟩ k
  obtain ⟨j, K⟩ := exists_covBy_of_noMaxOrder v
  have A := moves_chain hreg M ⟨_, D.rise pv h W Min K⟩
  have H := L.first hreg U PB Rp M e V B s R X Md pv h W Min K
  rcases h.eq_or_lt with r | r
  · obtain rfl := r
    rcases Z with z | z
    · exact (z A).elim
    exact (z.2 ⟨D.high, fun u l h => K.2 l (h.trans_le (H (.inr (.inl z.1))))⟩).elim
  exact (H (.inl (le_of_not_gt (K.2 r))) |>.not_gt ((le_of_not_gt (K.2 r)).trans_lt D.high)).elim

theorem thin_skip_compress_at_compatible
    (U : QuietObstruction q d t δ) (db : d < b) (bj : b < j)
    (Prev : Compatible d b j) (NC : ¬ReachCofinal b b)
    (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (AJ : SourceRowsBefore (o) d j t κ)
    (e : E n x y) (V : y n < κ) (Cap : κ ≤ δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i)
    (M : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z)
    (L : ∀ z ∈ F, z ≤ w) :
    ∃ f, PosCopy (x n) b F f ∧ f b = b ∧ j ≤ f w ∧ f w ≤ x i ∧
      ∀ z ∈ F, z < w → f z < j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have dj := db.trans bj
  let H := insert j (F.filter (· < w))
  have NE := Finset.insert_nonempty j (F.filter (· < w))
  let z := H.max' NE
  have jz : j ≤ z := H.le_max' _ (Finset.mem_insert_self _ _)
  have zw : z < w := (Finset.mem_insert.mp (H.max'_mem NE)).elim
    (fun e => e.trans_lt h) (fun g => (Finset.mem_filter.mp g).2)
  have bjw := bj.trans h
  have Bact := (ChainActive.before hreg (.inr Act) Prev.reach db.le).resolve_left db.ne'
  have Lκ := (e.shape.right _ _ s le_rfl).trans V
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder b
  have kj : k < j :=
    (le_of_not_gt (K.2 bj)).lt_of_ne fun a => Q.no_step ⟨_, a ▸ K⟩
  obtain ⟨c, Cc⟩ := exists_covBy_of_noMaxOrder (y i)
  have Rby := reach_trans Prev.reach R
  have Rbw := Rby.lower bjw.le W
  have bRow := AJ bj Bact Prev.reach
  have SBb : SourceRowsBefore (o) d b t κ :=
    fun _ g A' R' => AJ (g.trans bj) A' (reach_trans R' Prev.reach)
  obtain ⟨Pack⟩ := (repair_from_reaching_sources hreg U Bact K (kj.le.trans (reach_le R)) Rby B Lκ bRow SBb).standard
    (c := c) F (fun _ m => (L _ m).trans W)
  have PackW (a) (m : a ∈ Pack.test) : a ≤ w :=
    (Pack.test_range _ m).elim (L _) (fun H => H.trans (kj.trans h).le)
  obtain ⟨r, B0, nz, p, Lr, ETest, EL, EM⟩ := QuietObstruction.earlier_test hreg U e (V.trans_le Cap) s
    ((dj.trans h).le.trans W) B Pack.test
  have AncMark : SourceMark d b n x y :=
    ((bRow e V s (reach_le Rby) B Rby M).resolve_right (by
      rintro ⟨_, _, a, ab, P, N⟩
      exact N (Marks _ (P.trim hreg (ab.trans_lt bj) R)))).1
  let Needed := Pack.guard ∪ Pack.test.filter (NeedsPin d b)
  have Each (a) (m : a ∈ Needed) : Marked (Response n x y E E) (y n) a a := by
    rcases Finset.mem_union.mp m with m | m
    · obtain ⟨C, A⟩ := Pack.guard_sound _ m
      rcases C.le.eq_or_lt with rfl | p
      · exact AncMark.here
      exact control_marked hreg C (SBb p A C.reach) e V s B Rby M AncMark
    exact ((Finset.mem_filter.mp m).2).elim (AncMark.prior _) (fun H => H.1.symm ▸ AncMark.here)
  obtain ⟨VI, VIL, VIT⟩ := DotJointPinsReachLimitPlanFixed.simultaneous_mark_support Needed Each
  obtain ⟨DI, DIL, DIT⟩ := M
  obtain ⟨BI, BIL, BIT⟩ := AncMark.here
  obtain ⟨WI, WIL, WIT⟩ := Y
  have X := N z jz zw
  unfold Marked at X
  push Not at X
  let C := {o, r, d, b, k, z, w} ∪ Pack.test
  have Cw (a) (aC : a ∈ C) : a ≤ w := by
    simp only [C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at aC
    rcases aC with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | aC
    exacts [botElem_le hreg _, p.le.trans (dj.trans h).le, (dj.trans h).le, bjw.le,
      (kj.trans h).le, zw.le, le_rfl, PackW _ aC]
  let All := insert (y i) (C ∪ (ETest ∪ (VI ∪ (DI ∪ (BI ∪ WI)))))
  have yh := e.shape.right _ _ s le_rfl
  obtain ⟨A, f, P, AI, fz⟩ := X All (by
    intro a m
    simp only [All, Finset.mem_union, Finset.mem_insert] at m
    rcases m with rfl | m | m | m | m | m | m
    exacts [yh, (Cw _ m).trans_lt (W.trans_lt yh), EL _ m, VIL _ m, DIL _ m, BIL _ m, WIL _ m])
  have CA : C ⊆ A := fun _ m => AI (by simp [All, m])
  have TC : Pack.test ⊆ C := Finset.subset_union_right
  have FC : F ⊆ C := Pack.contains.trans TC
  have dC : d ∈ C := by simp [C]
  have rC : r ∈ C := by simp [C]
  have oC : o ∈ C := by simp [C]
  have bC : b ∈ C := by simp [C]
  have kC : k ∈ C := by simp [C]
  have wC : w ∈ C := by simp [C]
  have zC : z ∈ C := by simp [C]
  have fr := EM _ _ P (fun _ m => AI (by simp [All, m]))
  have fd := DIT _ _ P (fun _ m => AI (by simp [All, m]))
  have fb := BIT _ _ P (fun _ m => AI (by simp [All, m]))
  have fp a (m : a ∈ Needed) := VIT _ _ P (fun _ m => AI (by simp [All, m])) a m
  have fw := WIT _ _ P (fun _ m => AI (by simp [All, m]))
  have fy := P.pin _ s.le (AI (by simp [All]))
  have fW (z) (m : z ∈ C) : f z ≤ x i := ((Cw _ m).trans W).eq_or_lt.elim
    (fun e => (congrArg f e).le.trans fy.le)
    (fun l => (P.mono _ (CA m) _ (AI (by simp [All])) l).le.trans fy.le)
  have fK := (P.mono _ (CA dC) _ (CA zC) (dj.trans_le jz)).trans fz
  have fbK := (P.mono _ (CA bC) _ (CA zC) (bj.trans_le jz)).trans fz
  have Pos : PosCopy (x n) (x 0) C f := ⟨fun _ m _ n => P.mono _ (CA m) _ (CA n),
    fun _ m => P.fix _ (CA m), fun _ m => P.bound _ (CA m),
    fun _ _ _ e m => P.keep _ _ _ e (fun _ i => ⟨CA (m _ i).1, CA (m _ i).2⟩)⟩
  have CR (a) (m : a ∈ C) (ad : a < d) : a ≤ r := by
    simp only [C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [botElem_le hreg _, le_rfl, (lt_irrefl _ ad).elim, (db.not_gt ad).elim,
      ((db.trans K.lt).not_gt ad).elim, ((dj.trans_le jz).not_gt ad).elim,
      ((dj.trans h).not_gt ad).elim, Lr _ m ad]
  have Norm := local_normalize_before_later_origin hreg U dj Lκ AJ Act Pos oC dC R B
    (fun _ m => (Cw _ m).trans W) (fun _ m => (fW _ m).trans (e.shape.le _ s.le))
    B0 nz p rC CR fr wC h.le fd fK fw
  let f' := restoreThrough d f
  have Fd : f' d = d := if_pos le_rfl
  have same (a) (m : d < a) : f' a = f a := if_neg m.not_ge
  have fb0 := fb.trans_eq (same _ db).symm
  have fB' := (same _ db).trans_lt fbK
  have Fbv : Reach (f b) (f w) := Pos.keep _ _ _ Rbw (fun _ _ => ⟨bC, wC⟩)
  have jb' := Fbv.lower fbK.le fw
  have jr' : Reach (f' b) j := (same _ db).symm ▸ jb'
  have fCL (a) (m : a ∈ C) : f' a ≤ y i := by
    unfold f' restoreThrough
    split
    exacts [(Cw _ m).trans W, (fW _ m).trans (e.shape.le _ s.le)]
  have NeedMoves : OriginMoves d b Pack.test f' := by
    intro a m Need
    have da := Need.elim (fun A => A.low) (fun H => H.1.symm ▸ db)
    have Fa := (fp _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m, Need⟩))).trans_eq (same _ da).symm
    refine ⟨Fa, ?_⟩
    intro L
    rcases Need with A | H
    · have R' := reach_trans (Norm.keep _ _ _ A.reach (fun _ _ => ⟨TC m, bC⟩)) jr'
      exact (Prev.inherit _ A).trim hreg L R'
    exact (NC H.2).elim
  have ImageRows : RowsAtImages (o) d b t κ Pack.test f' := by
    intro a m Need
    rcases Need with A | H
    · have O := (Norm.mono _ (TC m) _ bC A.lt).trans fB'
      have R := reach_trans (Norm.keep _ _ _ A.reach (fun _ _ => ⟨TC m, bC⟩)) jr'
      have L := A.low.trans_le (NeedMoves _ m (.inl A)).1
      exact AJ O ((ChainActive.before hreg (.inr Act) R L.le).resolve_left L.ne') R
    exact (NC H.2).elim
  let g := restoreThrough k f'
  have WB : g w = f w := (show g w = f' w from if_neg (kj.trans h).not_ge).trans (same _ (dj.trans h))
  have Gk := le_of_not_gt (K.2 (fb0.trans_lt (Norm.mono _ bC _ kC K.lt)))
  refine ⟨g, ⟨fun _ m _ p => restore_order Norm.mono kC Gk _ (FC m) _ (FC p),
    fun _ m a => if_pos (a.le.trans K.le), ?_, ?_⟩,
    if_pos K.le, fw.trans_eq WB.symm, WB.le.trans (fW _ wC), ?_⟩
  · intro a m
    rcases le_or_gt a k with L | L
    · exact (show g a = a from if_pos L).trans_lt (L.trans_lt (Gk.trans_lt (Norm.bound _ kC)))
    exact (show g a = f' a from if_neg L.not_ge).trans_lt (Norm.bound _ (FC m))
  · intro n x' y' e' T
    exact Pack.preserve (Norm.restrict TC) (fun _ m => fCL _ (TC m)) Fd
      (fun a m => (fp _ (Finset.mem_union_left _ m)).trans_eq (same _ (Pack.guard_sound _ m).2.choose_spec.1).symm)
      NeedMoves ImageRows e' T ((L _ (T _ le_rfl).2).trans_lt (W.trans_lt Cc.lt))
  intro a m aw
  rcases le_or_gt a k with aK | aK
  · exact (show g a = a from if_pos aK).trans_lt (aK.trans_lt kj)
  have az : a ≤ z := H.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m, aw⟩))
  have Ef : g a = f a := (show g a = f' a from if_neg aK.not_ge).trans
    (same _ ((db.trans K.lt).trans aK))
  exact Ef.trans_lt (az.eq_or_lt.elim (fun e => (congrArg f e).trans_lt fz)
    (fun L => (P.mono _ (CA (FC m)) _ (CA zC) L).trans fz))

theorem thin_skip_compatible_rise (db : d < b) (bj : b < j)
    (Prev : Compatible d b j) (NC : ¬ReachCofinal b b)
    (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (U : QuietObstruction q d t δ) (AJ : SourceRowsBefore (o) d j t κ)
    (e : E n x y) (V : y n < κ) (Cap : κ ≤ δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i) (K : w ⋖ k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (M : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z) :
    Motion b k j w := by
  classical
  have B0 := bj
  refine ⟨h, unfold_E.mpr ⟨trip_shape B0 h.le K.lt, ?_⟩⟩
  intro F low
  have L (z) (m : z ∈ F) := K.le_of_lt (low _ m)
  obtain ⟨f, P, H, X, A, T⟩ := thin_skip_compress_at_compatible hreg U db bj Prev NC Q Act AJ e V Cap s R B h W Md M Y N L
  have O : OrderOn F (Function.update f w j) := by
    intro a m z n g
    have p := g.trans_le (L _ n)
    rw [Function.update_of_ne p.ne]
    rcases (L _ n).eq_or_lt with rfl | r
    · rw [Function.update_self]
      exact T _ m p
    rw [Function.update_of_ne r.ne]
    exact P.mono _ m _ n g
  refine ⟨Function.update f w j, O, ?_, ?_, ?_, ?_⟩
  · intro z m t
    exact (Function.update_of_ne (t.trans (B0.trans h)).ne _ _).trans (P.fix _ m t)
  · intro i r m
    interval_cases i
    · exact (Function.update_of_ne (B0.trans h).ne _ _).trans H
    · exact Function.update_self ..
    exact (lt_irrefl k (low _ m)).elim
  · intro z m
    change Function.update f w j z < k
    rcases (L _ m).eq_or_lt with rfl | g
    · rw [Function.update_self]
      exact h.trans K.lt
    rw [Function.update_of_ne g.ne]
    exact (T _ m g).trans (h.trans K.lt)
  intro n' x' y' E a
  have W' : Reach (Function.update f w j w) (f w) := by
    rw [Function.update_self]
    exact R.lower X (A.trans (e.shape.le _ s.le))
  apply (top_iff O L a W').mp
  rw [Function.update_idem, Function.update_eq_self]
  exact P.keep _ _ _ E a

theorem thin_skip_cofinal_first_mark_pin (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (U : QuietObstruction q d t δ) (AJ : SourceRowsBefore (o) d j t κ)
    (e : E n x y) (V : y n < κ) (Cap : κ ≤ δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i) (K : w ⋖ k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (M : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z) :
    DirectPin j w k := by
  have dj := Act.choose_spec.1
  apply cofinal_motions_supply_outgoing hreg ((botElem_le hreg _).trans_lt dj) h K
  intro a L
  obtain ⟨b, g, bj, Rb, NC, I⟩ := compatible_child_cofinal hreg U ((reach_le R).trans B) Act Q _ (max_lt dj L)
  have db := (le_max_left _ _).trans_lt g
  exact ⟨b, (le_max_right _ _).trans_lt g, bj,
    thin_skip_compatible_rise hreg db bj ⟨bj.le, Rb, I⟩ NC Q Act U AJ e V Cap s R B h W K Md M Y N⟩

theorem ThinImmediateBetween.cofinal_row (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r₀ t δ) (L : ThinImmediateBetween (o) d r₀ κ) (Cap : κ ≤ t)
    (Rj : r₀ ≤ j) (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (AJ : SourceRowsBefore (o) d j t κ) :
    SourceRow (o) d j t κ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro n x y i e V s _ B R M
  by_cases Marks : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a
  · obtain ⟨X, Eq⟩ := cofinal_origin_floor hreg Q U Act AJ e V s R B M Marks
    have Z : Marked (Response n x y E E) (y n) j (y i) :=
      ⟨{y i}, by simpa using e.shape.right _ _ s le_rfl,
        fun _ _ H G => X.trans_eq (H.pin _ s.le (G (Finset.mem_singleton_self _))).symm⟩
    obtain ⟨w, ⟨l, Y⟩, K⟩ := (@wellFounded_lt Ω _ _).has_min
      {w | j ≤ w ∧ Marked (Response n x y E E) (y n) j w} ⟨y i, reach_le R, Z⟩
    have wY : w ≤ y i := le_of_not_gt (K _ ⟨reach_le R, Z⟩)
    rcases l.eq_or_lt with rfl | h
    · left
      refine ⟨⟨Y, Marks⟩, ?_⟩
      intro m r E
      rcases E.eq_or_lt with g | g
      · exact marked_finite e Y r (g.symm ▸ FiniteLayer.base _)
      exact Eq _ r g
    obtain ⟨k, W⟩ := exists_covBy_of_noMaxOrder w
    have N (z) (g : j ≤ z) (r : z < w) (T : Marked (Response n x y E E) (y n) j z) := K _ ⟨g, T⟩ r
    have P := thin_skip_cofinal_first_mark_pin hreg Q Act U AJ e V (Cap.trans U.base.bound.le)
      s R B h wY W M Marks Y N
    have A := quiet_outgoing_roof_reached hreg U Q Act ((reach_le R).trans B) P h W
    have End := L.first hreg U PB Rj Act e V (V.le.trans Cap) s R X M h wY Y N W (.inr (.inr A))
    have Step' : w ⋖ y n :=
      ⟨wY.trans_lt (e.shape.right _ _ s le_rfl), fun _ g H => W.2 g (H.trans_le End)⟩
    have W' := wY.eq_or_lt.resolve_right fun g => Step'.2 g (e.shape.right _ _ s le_rfl)
    subst w
    exact .inr ⟨Step', P.active hreg Act h, j, le_rfl, ⟨Act.choose_spec.1, h, _, P⟩, N _ le_rfl h⟩
  push Not at Marks
  exact .inr (local_escape_from_first_unmarked_origin_from_rows hreg Act AJ e V s R B M Marks)

theorem ThinImmediateBetween.rows_of_geometry (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r₀ t δ) (L : ThinImmediateBetween (o) d r₀ κ) (Cap : κ ≤ t) (B : j ≤ t)
    (Earlier : EarlierSourceGeometryFrom (o) d r₀ j t κ) :
    RowsFrom (o) d r₀ j t κ := by
  intro a ra
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro h N M
    by_cases Q : ReachCofinal a a
    · have Rows_a : RowsFrom (o) d r₀ a t κ := fun b rb ba => ih b ba rb (ba.trans h)
      exact L.cofinal_row hreg U PB Cap ra Q M (PB.rows_before Rows_a ra le_rfl)
    have da := M.choose_spec.1
    obtain ⟨u, Y, P⟩ := reach_parent_of_gap hreg
      ((U.limit.reach hreg U.lt.le).2.lower da.le (h.le.trans B)) da Q
    obtain ⟨l, Child⟩ := Earlier _ ra h N _ (ChainActive.before hreg (.inr M) P.reach Y) P
    exact Child.row

theorem ThinImmediateBetween.geometry (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r₀ t δ) (J : LeastObstructionBound δ)
    (L : ThinImmediateBetween (o) d r₀ κ) (Cap : κ ≤ t) :
    EarlierSourceGeometryFrom (o) d r₀ κ t κ := by
  intro j rj
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro jκ N p D A
    have B := jκ.le.trans Cap
    have Cκ := Cap.trans U.base.bound.le
    have Early : EarlierSourceGeometryFrom (o) d r₀ j t κ := fun _ rv g => ih _ g rv (g.trans jκ)
    have Rows := L.rows_of_geometry hreg U PB Cap B Early
    have W : ThinMovingWindowFrom (o) d r₀ p j t κ :=
      ⟨D, A, rj, B, Early, Rows, fun {_ _ _ _} H =>
        thin_skip_no_actual_move hreg U PB Cκ A D rj B J Early Rows H⟩
    exact thin_skip_window_geometry hreg W U PB Cκ jκ N

theorem ThinImmediateBetween.no_move (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r₀ t δ) (J : LeastObstructionBound δ)
    (L : ThinImmediateBetween (o) d r₀ κ) (Cap : κ ≤ t)
    (D : ChainActive (o) d p) (A : ReachParent p j) (Rj : r₀ ≤ j)
    (H : ActualMove (o) d p j t δ n i x y) (Y : y n < κ) : False := by
  have Jκ := H.roof.trans_lt Y
  have B := Jκ.le.trans Cap
  have Cκ := Cap.trans U.base.bound.le
  have Early := (L.geometry hreg U PB J Cap).mono Jκ.le
  have Rows := L.rows_of_geometry hreg U PB Cap B Early
  have H' : ActualMove (o) d p j t κ n i x y :=
    ⟨H.row, Y, H.roof, H.openRoof, H.index, H.parent, H.left, H.move,
      H.reach, H.inside, H.baseMarked, H.parentMarked, H.noEscape⟩
  exact thin_skip_no_actual_move hreg U PB Cκ A D Rj B J Early Rows H'

section ThinGeometryHelpers
variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (PB : ThinProtectedBelow (botElem hreg) d r₀ t δ) (Ra : r₀ < a)
  (D : SealedInterior d a w k c t)
  (Early : EarlierSourceGeometryFrom (botElem hreg) d r₀ a t δ)
  (Rows : RowsFrom (botElem hreg) d r₀ a t δ)

include hreg U J PB Ra D Early Rows in
theorem SealedInterior.thin_entry_from :
    ∃ r', r₀ ≤ r' ∧ r' ≤ a ∧ Reach r' c ∧ ThinMovingWindowFrom (o) d r₀ d r' t δ := by
  obtain ⟨r', g, Z, R⟩ := first_reaching D.low
  have H := reach_le R
  have rr' : r₀ ≤ r' := PB.source_above Ra.le g R
  have E := H.trans (reach_le D.reach)
  have B := E.trans D.bound
  have A : ReachParent d r' := ⟨g, (U.limit.reach hreg U.lt.le).2.lower g.le B, Z⟩
  exact ⟨r', rr', H, reach_trans R D.reach, .inl rfl, A, rr', B, Early.mono H,
    Rows.mono H, fun {_ _ _ _} Mv =>
      thin_skip_no_actual_move hreg U PB le_rfl A (.inl rfl) rr' B J (Early.mono H) (Rows.mono H) Mv⟩

include hreg U Ra D Rows in
theorem SealedInterior.thin_agree_inside_from (Rp : r₀ ≤ p) (Mp : AnyMotion (o) d p)
    (e : E n x y) (V : y n < c) (s : i < n)
    (R : Reach p (y i)) (N : ¬AnyMotion (o) d (y i)) :
    ∀ m ≤ n, x m ≤ p → x m = y m := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have od := (botElem_le hreg _).trans_lt U.limit.1
  have dp := Mp.choose_spec.1
  have py := (reach_le R).lt_of_ne (fun z => N (z ▸ Mp))
  have Y := e.shape.right _ _ s le_rfl
  have pw := py.trans_le (D.first.le_of_lt (Y.trans_le (D.second.le_of_lt V)))
  obtain ⟨j, K⟩ := exists_covBy_of_noMaxOrder p
  obtain ⟨A, AL, H⟩ := nonmoving_test hreg od (dp.trans py) N
  let G := {o, d, r₀, p, j, w} ∪ (A ∪ rowSupport n x y)
  have oG : o ∈ G := by simp [G]
  have dG : d ∈ G := by simp [G]
  have r0G : r₀ ∈ G := by simp [G]
  have pG : p ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have I : On G n x y := fun _ h => ⟨Finset.mem_union_right _ (Finset.mem_union_right _
      (mem_rowSupport_left h)), Finset.mem_union_right _ (Finset.mem_union_right _
      (mem_rowSupport_right h))⟩
  obtain ⟨f, P⟩ := E.respond D.longPin G (by
    intro z b
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
    have pc := py.trans (Y.trans V)
    rcases b with (rfl | rfl | rfl | rfl | rfl | rfl) | b | b
    exacts [od.trans (dp.trans pc), dp.trans pc, Rp.trans_lt pc, pc,
      (le_of_not_gt (K.2 py)).trans_lt (Y.trans V),
      D.first.lt.trans D.second.lt, (AL _ b).trans_lt (Y.trans V), rowSupport_lt_of_roof_lt e V _ b])
  have Q : PosCopy c a G f := ⟨P.mono, P.fix, P.bound, P.keep⟩
  have fo := Q.fix _ oG (od.trans D.low)
  have fd := Q.fix _ dG D.low
  have fr0 := Q.fix _ r0G Ra
  have fw : f w = a := P.pin 0 (by decide) wG
  have Z := (Mp.choose_spec.trim K).map Q oG dG pG (by simp [G])
  rw [fo, fd] at Z
  have A' := H G (fun _ b => by simp [G, b]) _ _ _ Q fo
  have fp := (Q.mono _ pG _ wG pw).trans_eq fw
  have rfp : r₀ ≤ f p := fr0.symm.le.trans (Rp.eq_or_lt.elim (fun e => (congrArg f e).le)
    (fun e => (Q.mono _ r0G _ pG e).le))
  have B := I _ s.le
  have J' := Q.mono _ pG _ B.2 py
  have RF : Reach (f p) (f (y i)) := Q.keep _ _ _ R (fun _ _ => ⟨pG, B.2⟩)
  have Row := Rows _ rfp fp (no_step_of_reach RF J') ⟨_, Z⟩
  have E' := Q.keep _ _ _ e I
  have T := (Q.bound _ B.2).le.trans D.bound
  have L := (Q.bound _ (I _ le_rfl).2).trans (D.bound.trans_lt U.base.bound)
  have Md : Marked (Response n (f ∘ x) (f ∘ y) E E) ((f ∘ y) n) d d := by
    by_contra h
    exact A' ⟨_, (QuietObstruction.exceptional hreg U E' L s (Z.1.trans J').le T h).motion⟩
  have Eq := ((Row E' L s J'.le T RF Md).resolve_right fun H => A' H.active).2
  intro m r X
  have P' := I _ r
  have H' := Eq _ r (X.eq_or_lt.elim (fun z => (congrArg f z).le)
    (fun z => (Q.mono _ P'.1 _ pG z).le))
  exact (e.shape.le _ r).eq_or_lt.resolve_right fun h => (Q.mono _ P'.1 _ P'.2 h).ne H'

include hreg U PB Ra D Rows in
theorem SealedInterior.thin_inside_mark_from (Rp : r₀ ≤ p) (Mp : AnyMotion (o) d p)
    (e : E n x y) (V : y n < c) (s : i < n)
    (R : Reach p (y i)) (N : ¬AnyMotion (o) d (y i)) :
    Marked (Response n x y E E) (y n) p p := by
  have Y := V.le.trans D.bound
  have T := (e.shape.right _ _ s le_rfl).le.trans Y
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra h
    exact N ⟨_, (QuietObstruction.exceptional hreg U e (Y.trans_lt U.base.bound) s
      (Mp.choose_spec.1.le.trans (reach_le R)) T h).motion⟩
  exact (show ThinImmediateBetween (o) d r₀ c from D.immediate_from hreg U Ra Rows).mark hreg U PB Rp Mp e V Y s R
    (le_of_not_gt fun h => h.not_ge ((reach_le R).trans_eq
      (D.thin_agree_inside_from hreg U Ra Rows Rp Mp e V s R N _ s.le h.le).symm)) Md (.inl N)

include hreg U PB Ra D Rows in
theorem SealedInterior.thin_inside_row_from (Rp : r₀ ≤ p) (Mp : AnyMotion (o) d p)
    (e : E n x y) (V : y n < c) (s : i < n)
    (R : Reach p (y i)) (N : ¬AnyMotion (o) d (y i)) :
    SourceMark d p n x y ∧ ∀ m ≤ n, x m ≤ p → x m = y m :=
  ⟨⟨D.thin_inside_mark_from hreg U PB Ra Rows Rp Mp e V s R N, fun _ P =>
    D.thin_inside_mark_from hreg U PB Ra Rows (PB.source_above Rp P.low P.reach)
      (P.above hreg Mp) e V s (reach_trans P.reach R) N⟩,
    D.thin_agree_inside_from hreg U Ra Rows Rp Mp e V s R N⟩

include hreg U PB Ra D Rows in
theorem InnerFailure.thin_move_from (H : InnerFailure (o) d a p b v l w) :
    ∃ n i x y, ActualMove (o) d p b t δ n i x y ∧ y n ≤ l := by
  classical
  by_contra N
  have db := H.active.choose_spec.1.trans H.parent.lt
  have Rl : Reach b l := H.top.1
  have lc := H.below.trans (D.first.lt.trans D.second.lt)
  have T := lc.le.trans D.bound
  apply H.failure
  suffices W : RootControl b b l from
    W.last_test hreg ((botElem_le hreg _).trans_lt db) H.long.le H.top
  refine ⟨Or.inl rfl, Rl, ?_⟩
  intro n x y i e L B s g
  have Y := (e.shape.right _ _ s le_rfl).le.trans B
  have R := Rl.lower g Y
  have Rt := reach_trans H.parent.reach R
  have V := B.trans_lt (T.trans_lt U.base.bound)
  have Z := H.idle_through hreg g Y
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra A
    exact Z ⟨_, (QuietObstruction.exceptional hreg U e V s
      (db.le.trans g) (Y.trans T) A).motion⟩
  obtain ⟨Pm, Eq⟩ := D.thin_inside_row_from hreg U PB Ra Rows (Ra.le.trans H.above) H.active e (B.trans_lt lc) s Rt Z
  have K (m) (r : m ≤ i) (X : x m < b) : x m = y m := by
    have r' := r.trans s.le
    rcases le_or_gt (x m) p with h | h
    · exact Eq _ r' h
    have YM := r.eq_or_lt.elim (fun z => (congrArg y z).le)
      (fun z => (e.shape.right _ _ z s.le).le)
    have RM := Rt.lower (h.le.trans (e.shape.le _ r')) YM
    refine (e.shape.le _ r').eq_or_lt.resolve_right fun t => ?_
    refine N ⟨n, m, x, y, ⟨e, V, L.le, .inl L, r.trans_lt s, h.le, X, t, RM, YM.trans
      (Y.trans T), Md, Pm, ?_⟩, B⟩
    intro A
    rcases r.eq_or_lt with rfl | h
    · exact Z A.active
    exact A.step.2 (e.shape.right _ _ h s.le) (e.shape.right _ _ s le_rfl)
  have X := le_of_not_gt fun h => h.not_ge (g.trans_eq (K _ le_rfl h).symm)
  have W := H.parent.mark e s X R Pm.here
  refine ⟨W, ?_⟩
  intro m r a
  rcases a.eq_or_lt with E' | h
  · exact marked_finite e W r (E'.symm ▸ FiniteLayer.base _)
  exact K _ (le_of_not_gt fun z => h.not_ge (X.trans (e.shape.left _ _ z r).le)) h


end ThinGeometryHelpers

#print axioms ThinImmediateBetween.geometry
#print axioms ThinImmediateBetween.no_move
#print axioms SealedInterior.thin_entry_from
#print axioms InnerFailure.thin_move_from
end LogicUnity.CrossRepo.JointPinsClosure
