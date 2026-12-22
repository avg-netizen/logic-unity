import LogicUnity.CrossRepo.JointPinsClosureLocalRepair

/-!
# Compression at any compatible noncofinal predecessor

The source need not be a pin origin. Its row forces its mark, while
every pin that needs to rise already points to j by compatibility.
This strengthens Dot’s RowsOnlyCompress and also localizes its bound.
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

theorem compress_at_compatible
    (U : QuietObstruction q d t δ) (db : d < b) (bj : b < j)
    (Prev : Compatible d b j) (NC : ¬ReachCofinal b b)
    (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ)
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
  have AJ : SourceRowsBefore (o) d j t κ := fun _ L M R => Rows _ L (no_step_of_reach R L) M
  have Bact := (ChainActive.before hreg (.inr Act) Prev.reach db.le).resolve_left db.ne'
  have Lκ := (e.shape.right _ _ s le_rfl).trans V
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder b
  have kj : k < j :=
    (le_of_not_gt (K.2 bj)).lt_of_ne fun a => Q.no_step ⟨_,a ▸ K⟩
  obtain ⟨c,Cc⟩ := exists_covBy_of_noMaxOrder (y i)
  have Rby := reach_trans Prev.reach R
  have Rbw := Rby.lower bjw.le W
  have bRow := Rows _ bj (no_step_of_reach Prev.reach bj) Bact
  obtain ⟨Pack⟩ := local_repair_from_rows_only hreg U Bact K (kj.le.trans (reach_le R)) Rby B Lκ bRow
    (fun _ g => Rows _ (g.trans bj))
    (c:=c) F (fun _ m => (L _ m).trans W)
  have PackW (a) (m : a ∈ Pack.test) : a ≤ w :=
    (Pack.test_range _ m).elim (L _) (fun H => H.trans (kj.trans h).le)
  obtain ⟨r,B0,nz,p,Lr,ETest,EL,EM⟩ := QuietObstruction.earlier_test hreg U e (V.trans_le Cap) s
    ((dj.trans h).le.trans W) B Pack.test
  have AncMark : SourceMark d b n x y :=
    ((bRow e V s (reach_le Rby) B Rby M).resolve_right (by
      rintro ⟨_,_,a,ab,P,N⟩
      exact N (Marks _ (P.trim hreg (ab.trans_lt bj) R)))).1
  let Needed := Pack.guard ∪ Pack.test.filter (NeedsPin d b)
  have Each (a) (m : a ∈ Needed) : Marked (Response n x y E E) (y n) a a := by
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨C,A⟩ := Pack.guard_sound _ m
      rcases C.le.eq_or_lt with rfl|p
      · exact AncMark.here
      exact control_marked hreg C (Rows _ (p.trans bj) (no_step_of_reach C.reach p) A) e V s B Rby M AncMark
    exact ((Finset.mem_filter.mp m).2).elim (AncMark.prior _) (fun H => H.1.symm ▸ AncMark.here)
  obtain ⟨VI,VIL,VIT⟩ := DotJointPinsReachLimitPlanFixed.simultaneous_mark_support Needed Each
  obtain ⟨DI,DIL,DIT⟩ := M
  obtain ⟨BI,BIL,BIT⟩ := AncMark.here
  obtain ⟨WI,WIL,WIT⟩ := Y
  have X := N z jz zw
  unfold Marked at X
  push Not at X
  let C := {o,r,d,b,k,z,w} ∪ Pack.test
  have Cw (a) (aC : a ∈ C) : a ≤ w := by
    simp only [C,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at aC
    rcases aC with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|aC
    exacts [botElem_le hreg _,p.le.trans (dj.trans h).le,(dj.trans h).le,bjw.le,
      (kj.trans h).le,zw.le,le_rfl,PackW _ aC]
  let All := insert (y i) (C ∪ (ETest ∪ (VI ∪ (DI ∪ (BI ∪ WI)))))
  have yh := e.shape.right _ _ s le_rfl
  obtain ⟨A,f,P,AI,fz⟩ := X All (by
    intro a m
    simp only [All,Finset.mem_union,Finset.mem_insert] at m
    rcases m with rfl|m|m|m|m|m|m
    exacts [yh,(Cw _ m).trans_lt (W.trans_lt yh),EL _ m,VIL _ m,DIL _ m,BIL _ m,WIL _ m])
  have CA : C ⊆ A := fun _ m => AI (by simp [All,m])
  have TC : Pack.test ⊆ C := Finset.subset_union_right
  have FC : F ⊆ C := Pack.contains.trans TC
  have dC : d ∈ C := by simp [C]
  have rC : r ∈ C := by simp [C]
  have oC : o ∈ C := by simp [C]
  have bC : b ∈ C := by simp [C]
  have kC : k ∈ C := by simp [C]
  have wC : w ∈ C := by simp [C]
  have zC : z ∈ C := by simp [C]
  have fr := EM _ _ P (fun _ m => AI (by simp [All,m]))
  have fd := DIT _ _ P (fun _ m => AI (by simp [All,m]))
  have fb := BIT _ _ P (fun _ m => AI (by simp [All,m]))
  have fp a (m : a ∈ Needed) := VIT _ _ P (fun _ m => AI (by simp [All,m])) a m
  have fw := WIT _ _ P (fun _ m => AI (by simp [All,m]))
  have fy := P.pin _ s.le (AI (by simp [All]))
  have fW (z) (m : z ∈ C) : f z ≤ x i := ((Cw _ m).trans W).eq_or_lt.elim
    (fun e => (congrArg f e).le.trans fy.le)
    (fun l => (P.mono _ (CA m) _ (AI (by simp [All])) l).le.trans fy.le)
  have fK := (P.mono _ (CA dC) _ (CA zC) (dj.trans_le jz)).trans fz
  have fbK := (P.mono _ (CA bC) _ (CA zC) (bj.trans_le jz)).trans fz
  have Pos : PosCopy (x n) (x 0) C f := ⟨fun _ m _ n => P.mono _ (CA m) _ (CA n),
    fun _ m => P.fix _ (CA m),fun _ m => P.bound _ (CA m),
    fun _ _ _ e m => P.keep _ _ _ e (fun _ i => ⟨CA (m _ i).1,CA (m _ i).2⟩)⟩
  have CR (a) (m : a ∈ C) (ad : a < d) : a ≤ r := by
    simp only [C,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ ad).elim,(db.not_gt ad).elim,
      ((db.trans K.lt).not_gt ad).elim,((dj.trans_le jz).not_gt ad).elim,
      ((dj.trans h).not_gt ad).elim,Lr _ m ad]
  have Norm := local_normalize_before_later_origin hreg U dj Lκ AJ Act Pos oC dC R B (fun _ m => (Cw _ m).trans W) (fun _ m => (fW _ m).trans (e.shape.le _ s.le))
    B0 nz p rC CR fr wC h.le fd fK fw
  let f' := restoreThrough d f
  have Fd : f' d = d := if_pos le_rfl
  have same (a) (m : d < a) : f' a = f a := if_neg m.not_ge
  have fb0 := fb.trans_eq (same _ db).symm
  have fB' := (same _ db).trans_lt fbK
  have Fbv : Reach (f b) (f w) := Pos.keep _ _ _ Rbw (fun _ _ => ⟨bC,wC⟩)
  have jb' := Fbv.lower fbK.le fw
  have jr' : Reach (f' b) j := (same _ db).symm ▸ jb'
  have fCL (a) (m : a ∈ C) : f' a ≤ y i := by
    unfold f' restoreThrough
    split
    exacts [(Cw _ m).trans W,(fW _ m).trans (e.shape.le _ s.le)]
  have NeedMoves : OriginMoves d b Pack.test f' := by
    intro a m Need
    have da := Need.elim (fun A => A.low) (fun H => H.1.symm ▸ db)
    have Fa := (fp _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,Need⟩))).trans_eq (same _ da).symm
    refine ⟨Fa,?_⟩
    intro L
    rcases Need with A|H
    · have R' := reach_trans (Norm.keep _ _ _ A.reach (fun _ _ => ⟨TC m,bC⟩)) jr'
      exact (Prev.inherit _ A).trim hreg L R'
    exact (NC H.2).elim
  have ImageRows : RowsAtImages (o) d b t κ Pack.test f' := by
    intro a m Need
    rcases Need with A|H
    · have O := (Norm.mono _ (TC m) _ bC A.lt).trans fB'
      have R := reach_trans (Norm.keep _ _ _ A.reach (fun _ _ => ⟨TC m,bC⟩)) jr'
      have L := A.low.trans_le (NeedMoves _ m (.inl A)).1
      exact AJ O ((ChainActive.before hreg (.inr Act) R L.le).resolve_left L.ne') R
    exact (NC H.2).elim
  let g := restoreThrough k f'
  have WB : g w = f w := (show g w = f' w from if_neg (kj.trans h).not_ge).trans (same _ (dj.trans h))
  have Gk := le_of_not_gt (K.2 (fb0.trans_lt (Norm.mono _ bC _ kC K.lt)))
  refine ⟨g,⟨fun _ m _ p => restore_order Norm.mono kC Gk _ (FC m) _ (FC p),
    fun _ m a => if_pos (a.le.trans K.le),?_,?_⟩,
    if_pos K.le,fw.trans_eq WB.symm,WB.le.trans (fW _ wC),?_⟩
  · intro a m
    rcases le_or_gt a k with L|L
    · exact (show g a = a from if_pos L).trans_lt (L.trans_lt (Gk.trans_lt (Norm.bound _ kC)))
    exact (show g a = f' a from if_neg L.not_ge).trans_lt (Norm.bound _ (FC m))
  · intro n x' y' e' T
    exact Pack.preserve (Norm.restrict TC) (fun _ m => fCL _ (TC m)) Fd
      (fun a m => (fp _ (Finset.mem_union_left _ m)).trans_eq (same _ (Pack.guard_sound _ m).2.choose_spec.1).symm)
      NeedMoves ImageRows e' T ((L _ (T _ le_rfl).2).trans_lt (W.trans_lt Cc.lt))
  intro a m aw
  rcases le_or_gt a k with aK|aK
  · exact (show g a = a from if_pos aK).trans_lt (aK.trans_lt kj)
  have az : a ≤ z := H.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,aw⟩))
  have Ef : g a = f a := (show g a = f' a from if_neg aK.not_ge).trans
    (same _ ((db.trans K.lt).trans aK))
  exact Ef.trans_lt (az.eq_or_lt.elim (fun e => (congrArg f e).trans_lt fz)
    (fun L => (P.mono _ (CA (FC m)) _ (CA zC) L).trans fz))

#print axioms compress_at_compatible

end LogicUnity.CrossRepo.JointPinsClosure
