import LogicUnity.CrossRepo.JointPinsClosureSkipRows

/-!
# Successive and accumulating interval extension for JOINTPINS E

Using the lifted skip-repair / stop / no-move / window stack (`JointPinsClosureSkipBase`
through `JointPinsClosureSkipRows`), we seal the next interior obstruction past any
protected interval `[d, r₀)` anchored by `ActiveLevel (o) d c₀` (`c₀ < a`,
`∀ u, c₀ < u → r₀ ≤ u`).

Main theorems:
1. `ImmediateBetween.geometry` / `ImmediateBetween.no_move`: immediacy on `[r₀, κ)`
   yields full `EarlierSourceGeometryFrom` and excludes actual moves below `κ`.
2. `SealedInterior.protectedThroughAct_above`: any `SealedInterior` above `[d, r₀)`
   anchored by `ActiveLevel (o) d c₀` seals into `ProtectedThroughAct (o) d c t δ`
   with `r₀ < a < c < t`.
3. `ProtectedThroughAct.extend_next`: **unconditional successive interval extension** —
   on an unpassed path, every `ProtectedThroughAct (o) d c t δ` extends to some
   `c' > c` with `ProtectedThroughAct (o) d c' t δ`.
4. `exists_omega_chain_protectedThrough`: on an unpassed path, there is a strictly
   increasing ω-chain `c : ℕ → Ω` of `ProtectedThroughAct (o) d (c n) t δ` whose
   accumulating limit `r_ω < t` satisfies `ProtectedBelow (o) d r_ω t δ` and `¬Step r_ω`.
5. `ProtectedBelow.extend_of_activeLevel` and
   `ProtectedBelow.extend_of_activeLevel_horizon`: **accumulating limit extension** —
   any protected accumulating limit `r₀ < t` with `ActiveLevel (o) d r₀`, or with
   `ActiveLevel (o) d l` for its horizon `l` below the next interior `a` (in particular
   whenever `¬AnyMotion (o) d r₀` and `ActiveLevel (o) d l`), extends strictly past `r₀`
   to a new `ProtectedThroughAct (o) d c t δ` (`r₀ < c < t`).
6. `gap_maximal_protected_limit`: in any hypothetical strict gap `S < C`, the supremum
   `r*` of all sealed intervals on the first unpassed path is a strictly accumulating
   limit `d < r* < t` satisfying `ProtectedBelow (o) d r* t δ`, `¬Step r*`,
   `ReachParent d r*`, `SourceGeometry (o) d d r* t δ l` (`∀ z > l, ¬Age d r* z`),
   `¬ActiveLevel (o) d r*`, and a first interior obstruction `InteriorE d a* t δ` with
   `r* < a* < t`, `EarlierSourceGeometryFrom (o) d r* a* t δ`, and `RowsFrom (o) d r* a* t δ`.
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

/-! ### ImmediateBetween on `[r₀, κ)` -/

/-- Immediacy of motions for active sources at or above `r₀` with roof strictly below `κ`. -/
def ImmediateBetween (z₀ d r₀ κ : Ω) : Prop :=
  ∀ ⦃p v l⦄, r₀ ≤ p → AnyMotion z₀ d p → Reach p v → Motion z₀ l p v → l < κ → v ⋖ l

theorem ImmediateBetween.first (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (L : ImmediateBetween (o) d r₀ c)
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

theorem ImmediateBetween.mark (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (L : ImmediateBetween (o) d r₀ c)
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

theorem skip_compress_at_compatible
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

theorem skip_compatible_rise (db : d < b) (bj : b < j)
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
  obtain ⟨f, P, H, X, A, T⟩ := skip_compress_at_compatible hreg U db bj Prev NC Q Act AJ e V Cap s R B h W Md M Y N L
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

theorem skip_cofinal_first_mark_pin (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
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
    skip_compatible_rise hreg db bj ⟨bj.le, Rb, I⟩ NC Q Act U AJ e V Cap s R B h W K Md M Y N⟩

theorem ImmediateBetween.cofinal_row (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (L : ImmediateBetween (o) d r₀ κ) (Cap : κ ≤ t)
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
    have P := skip_cofinal_first_mark_pin hreg Q Act U AJ e V (Cap.trans U.base.bound.le)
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

theorem ImmediateBetween.rows_of_geometry (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (L : ImmediateBetween (o) d r₀ κ) (Cap : κ ≤ t) (B : j ≤ t)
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

theorem ImmediateBetween.geometry (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (J : LeastObstructionBound δ)
    (L : ImmediateBetween (o) d r₀ κ) (Cap : κ ≤ t) :
    EarlierSourceGeometryFrom (o) d r₀ κ t κ := by
  intro j rj
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro jκ N p D A
    have B := jκ.le.trans Cap
    have Cκ := Cap.trans U.base.bound.le
    have Early : EarlierSourceGeometryFrom (o) d r₀ j t κ := fun _ rv g => ih _ g rv (g.trans jκ)
    have Rows := L.rows_of_geometry hreg U PB Cap B Early
    have W : MovingWindowFrom (o) d r₀ p j t κ :=
      ⟨D, A, rj, B, Early, Rows, fun {_ _ _ _} H =>
        skip_no_actual_move hreg U PB Cκ A D rj B J Early Rows H⟩
    exact skip_window_geometry hreg W U PB Cκ jκ N

theorem ImmediateBetween.no_move (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (J : LeastObstructionBound δ)
    (L : ImmediateBetween (o) d r₀ κ) (Cap : κ ≤ t)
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
  exact skip_no_actual_move hreg U PB Cκ A D Rj B J Early Rows H'

/-! ### Sealing an interior past `ProtectedBelow` anchored by `ActiveLevel (o) d c₀` -/

theorem long_pin_block_above (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Act₀ : ActiveLevel (o) d c₀) (C0step : ∀ u, c₀ < u → r₀ ≤ u) (C0a : c₀ < a)
    (Rows : RowsFrom (o) d r₀ a t δ)
    (P : DirectPin a w c) (R : Reach a c) (AW : a < w) (WK : w < k) (KC : k < c)
    (T : c ≤ t) : BlockThrough d d a c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, G⟩ := exists_covBy_of_noMaxOrder a
  obtain ⟨A₀, A₀L, A₀T⟩ := Act₀
  have da := M.choose_spec.1
  have WC := WK.trans KC
  have AC := AW.trans WC
  have PC := le_of_not_gt (G.2 AC)
  have Z := QuietObstruction.direct hreg U (M.choose_spec.trim G) (PC.trans T)
  refine ⟨{d, c₀, a, p, w, k, c} ∪ A₀, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [(da.trans AC).le, (C0a.trans AC).le, AC.le, PC, WC.le, KC.le, le_rfl,
      (A₀L _ m).trans (C0a.trans AC).le]
  intro F I l f D fd _
  have dF : d ∈ F := I (by simp)
  have c0F : c₀ ∈ F := I (by simp)
  have aF : a ∈ F := I (by simp)
  have pF : p ∈ F := I (by simp)
  have wF : w ∈ F := I (by simp)
  have kF : k ∈ F := I (by simp)
  have cF : c ∈ F := I (by simp)
  by_contra! fa
  have fc0 : c₀ ≤ f c₀ := A₀T (Finset.subset_union_right.trans I) D (.inl fd)
  have rfa : r₀ ≤ f a := C0step _ (fc0.trans_lt (D.mono _ c0F _ aF C0a))
  have A := Z.map D dF aF pF
  rw [fd] at A
  have df := fd.symm.trans_lt (D.mono _ dF _ aF da)
  have U' : AnyMotion (o) d (f a) :=
    ⟨_, A.motion ((botElem_le hreg _).trans_lt U.limit.1) df⟩
  have X := P.map D aF wF cF
  have L := D.mono _ aF _ wF AW
  have Y : Reach (f a) (f c) := D.keep _ _ _ R (fun _ _ => ⟨aF, cF⟩)
  have V : f c ≤ t := U.base.top.2 (reach_trans (Reach.lower U.base.top.1
    (U.limit.1.trans df).le (fa.le.trans (AC.le.trans T))) Y)
  have I' := source_row_forces_pin_step hreg U X df.le L V
    (Rows _ rfa fa (no_step_of_reach X.reach L) U')
  exact I'.2 (D.mono _ wF _ kF WK) (D.mono _ kF _ cF KC)

theorem InteriorE_sealed_above (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (Ra : r₀ < a) (M : AnyMotion (o) d a)
    (Act₀ : ActiveLevel (o) d c₀) (C0step : ∀ u, c₀ < u → r₀ ≤ u) (C0a : c₀ < a)
    (I : InteriorE d a t δ) (Rows : RowsFrom (o) d r₀ a t δ) :
    ∃ w k c, SealedInterior d a w k c t := by
  obtain ⟨n, x, y, i, w, k, e, s, R, Y, V, AW, WY, K, KY, P, Ka, Md, Marks, Wm, First⟩ := I.witness
  obtain ⟨H, Pin, Ra', T⟩ := skip_interior_roof_exact hreg U M I.reachLimit I.origins
    (PB.rows_before Rows Ra.le le_rfl) e V s R Y AW WY K KY P Ka Md Marks Wm First
  exact ⟨w, k, y n, M.choose_spec.1, AW, K, H, P, Pin, Ra', T,
    long_pin_block_above hreg U M Act₀ C0step C0a Rows Pin Ra' AW K.lt H.lt T, I.origins⟩

/-- Positive diagram for a long pin strictly above `c₀`. -/
def PinIntervalAbove (d c₀ c : Ω) : Prop :=
  ∃ a p w k, c₀ < a ∧ p ≤ c ∧ DirectPin d a p ∧ a < w ∧ w < k ∧ k < c ∧
    DirectPin a w c ∧ Reach a c

theorem PinIntervalAbove.activeLevel (U : QuietObstruction q d t δ)
    (dc₀ : d ≤ c₀) (Act₀ : ActiveLevel (o) d c₀) (B : c ≤ t)
    (H : PinIntervalAbove d c₀ c) (Min : ∀ v < c, ¬PinIntervalAbove d c₀ v) :
    ActiveLevel (o) d c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨A₀, A₀L, A₀T⟩ := Act₀
  obtain ⟨a, p, w, k, c0a, pc, X, aw, wk, kc, P, R⟩ := H
  have da : d < a := dc₀.trans_lt c0a
  have ac := aw.trans (wk.trans kc)
  refine ⟨{d, c₀, a, p, w, k, c} ∪ A₀, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [(da.trans ac).le, (c0a.trans ac).le, ac.le, pc, (wk.trans kc).le, kc.le, le_rfl,
      (A₀L _ m).trans (c0a.trans ac).le]
  intro F l f I Q V
  by_contra! L
  have dF : d ∈ F := I (by simp)
  have c0F : c₀ ∈ F := I (by simp)
  have aF : a ∈ F := I (by simp)
  have pF : p ∈ F := I (by simp)
  have wF : w ∈ F := I (by simp)
  have kF : k ∈ F := I (by simp)
  have cF : c ∈ F := I (by simp)
  have fc0 : c₀ ≤ f c₀ := A₀T (Finset.subset_union_right.trans I) Q V
  have c0fa : c₀ < f a := fc0.trans_lt (Q.mono _ c0F _ aF c0a)
  have A := X.map Q dF aF pF
  have Y := Q.mono _ dF _ aF da
  have Act_fa : AnyMotion (o) d (f a) := by
    rcases V with e | N
    · rw [e] at A Y
      exact ⟨_, A.motion ((botElem_le hreg _).trans_lt U.limit.1) Y⟩
    exact A.active hreg N Y
  have B' := Q.mono _ aF _ wF aw
  have Z' := Q.mono _ wF _ kF wk
  have T' := Q.mono _ kF _ cF kc
  obtain ⟨j, J⟩ := exists_covBy_of_noMaxOrder (f a)
  have K := le_of_not_gt (J.2 (B'.trans (Z'.trans T')))
  exact Min _ L ⟨_, j, _, _, c0fa, K,
    QuietObstruction.direct hreg U (Act_fa.choose_spec.trim J) (K.trans (L.le.trans B)),
    B', Z', T', P.map Q aF wF cF, Q.keep _ _ _ R (fun _ _ => ⟨aF, cF⟩)⟩

section SealAbove

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (PB : ProtectedBelow (botElem hreg) d r₀ t δ) (Ra : r₀ < a)
  (dc₀ : d ≤ c₀) (Act₀ : ActiveLevel (botElem hreg) d c₀)
  (C0step : ∀ u, c₀ < u → r₀ ≤ u) (C0a : c₀ < a)
  (M : AnyMotion (botElem hreg) d a) (D : SealedInterior d a w k c t)
  (Early : EarlierSourceGeometryFrom (botElem hreg) d r₀ a t δ)
  (Rows : RowsFrom (botElem hreg) d r₀ a t δ)

include hreg U Ra D Rows in
theorem SealedInterior.immediate_from : ImmediateBetween (o) d r₀ c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro p v l Rp A R N L
  refine ⟨N.hi, ?_⟩
  intro z vz zl
  obtain ⟨j, K⟩ := exists_covBy_of_noMaxOrder p
  have jv := le_of_not_gt (K.2 N.1)
  have dp := A.choose_spec.1
  have pv := N.1
  have vc := N.hi.trans L
  have pc := pv.trans vc
  have od := (botElem_le hreg _).trans_lt U.limit.1
  let G : Finset Ω := {o, d, r₀, p, j, v, z, l, w}
  have oG : o ∈ G := by simp [G]
  have dG : d ∈ G := by simp [G]
  have r0G : r₀ ∈ G := by simp [G]
  have pG : p ∈ G := by simp [G]
  have vG : v ∈ G := by simp [G]
  have zG : z ∈ G := by simp [G]
  have lG : l ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  obtain ⟨f, T⟩ := E.respond D.longPin G (by
    intro x h
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [od.trans (dp.trans pc), dp.trans pc, Rp.trans_lt pc, pc, jv.trans_lt vc, vc,
      zl.trans L, L, D.first.lt.trans D.second.lt])
  have P : PosCopy c a G f := ⟨T.mono, T.fix, T.bound, T.keep⟩
  have fo := P.fix _ oG (od.trans D.low)
  have fd := P.fix _ dG D.low
  have fr0 := P.fix _ r0G Ra
  have fw : f w = a := T.pin 0 (by decide) wG
  have pw := pv.trans_le (D.first.le_of_lt (vz.trans_le (D.second.le_of_lt (zl.trans L))))
  have pa := (P.mono _ pG _ wG pw).trans_eq fw
  have rfp : r₀ ≤ f p := fr0.symm.le.trans (Rp.eq_or_lt.elim (fun e => (congrArg f e).le)
    (fun e => (P.mono _ r0G _ pG e).le))
  have M' := (A.choose_spec.trim K).map P oG dG pG (by simp [G])
  rw [fo, fd] at M'
  have Y := N.map P oG pG vG lG
  rw [fo] at Y
  have Z : Reach (f p) (f v) := P.keep _ _ _ R (fun _ _ => ⟨pG, vG⟩)
  have H : ¬f v ⋖ f l := fun h => h.2 (P.mono _ vG _ zG vz) (P.mono _ zG _ lG zl)
  have B := (P.bound _ lG).le.trans D.bound
  have V := B.trans_lt U.base.bound
  have I := Y.hi.le.trans B
  have Mark : Marked (Response 2 (triple (o) (f p) (f l)) (triple (o) (f v) (f l)) E E)
      (f l) d d := by
    by_contra m
    exact H (U.immediate hreg (QuietObstruction.exceptional hreg U Y.2 V (i := 1)
      (by decide) (M'.1.trans Y.1).le I m).motion)
  rcases Rows _ rfp pa (no_step_of_reach Z Y.1) ⟨_, M'⟩ Y.2 V (i := 1) (by decide) Y.1.le I Z Mark with Q | Q
  · exact Y.1.ne (Q.2 1 (by decide) le_rfl)
  exact H Q.step

include hreg U C0a M D in
theorem SealedInterior.interval_above : PinIntervalAbove d c₀ c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, G⟩ := exists_covBy_of_noMaxOrder a
  have V := le_of_not_gt (G.2 (D.pinLt.trans (D.first.lt.trans D.second.lt)))
  exact ⟨a, p, w, k, C0a, V, QuietObstruction.direct hreg U (M.choose_spec.trim G)
    (V.trans D.bound), D.pinLt, D.first.lt, D.second.lt, D.longPin, D.reach⟩

include hreg U dc₀ Act₀ C0step D Rows in
theorem SealedInterior.least_above : ∀ v < c, ¬PinIntervalAbove d c₀ v := by
  rintro v VC Hv
  obtain ⟨b, B, Min⟩ := (@wellFounded_lt Ω _ _).has_min {z | PinIntervalAbove d c₀ z} ⟨v, Hv⟩
  have L := (le_of_not_gt (Min _ Hv)).trans_lt VC
  have T := (PinIntervalAbove.activeLevel hreg U dc₀ Act₀ (L.le.trans D.bound) B
    (fun _ g m => Min _ m g)).to_blockThrough
  have ba := lt_of_not_ge fun h => L.not_ge (T.seals D.low h le_rfl D.reach)
  obtain ⟨r', p, z, m, c0r, _, H, rz, zm, mb, P, _⟩ := B
  have ra := (rz.trans (zm.trans mb)).trans ba
  have dr := dc₀.trans_lt c0r
  have A : AnyMotion (o) d r' := ⟨_, H.motion ((botElem_le hreg _).trans_lt U.limit.1) dr⟩
  have Z := source_row_forces_pin_step hreg U P dr.le rz (L.le.trans D.bound)
    (Rows _ (C0step _ c0r) ra (no_step_of_reach P.reach rz) A)
  exact Z.2 zm mb

include hreg U dc₀ Act₀ C0step C0a M D Rows in
theorem SealedInterior.activeLevel_above : ActiveLevel (o) d c :=
  PinIntervalAbove.activeLevel hreg U dc₀ Act₀ D.bound
    (D.interval_above hreg U C0a M) (D.least_above hreg U dc₀ Act₀ C0step Rows)

include hreg U dc₀ Act₀ C0step C0a M D Rows in
theorem SealedInterior.roof_test_above : BlockThrough d d c c :=
  (D.activeLevel_above hreg U dc₀ Act₀ C0step C0a M Rows).to_blockThrough

include hreg U dc₀ Act₀ C0step C0a M D Rows in
theorem SealedInterior.level_above : PrefixLevel d c :=
  (D.activeLevel_above hreg U dc₀ Act₀ C0step C0a M Rows).to_prefixLevel
    (D.low.le.trans (reach_le D.reach))

include hreg U dc₀ Act₀ C0step C0a M D Rows in
theorem SealedInterior.stop_above (C' : c < j) (J' : j ≤ t) (V : j < l)
    (G : ChainActive (o) d v) (X : v ≤ c) : ChainStop d d v l := by
  classical
  obtain ⟨A, B, H⟩ := D.activeLevel_above hreg U dc₀ Act₀ C0step C0a M Rows
  have L := D.low.le.trans (reach_le D.reach)
  refine ⟨{d, c, j} ∪ A, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl) | m
    exacts [L.trans_lt (C'.trans V), C'.trans V, V, (B _ m).trans_lt (C'.trans V)]
  intro F s f I P R
  by_contra! g
  have Z := H (Finset.subset_union_right.trans I) P (G.before hreg R g.le)
  have Y := (U.limit.reach hreg U.lt.le).2.lower (L.trans C'.le) J'
  have FR : Reach (f d) (f j) := P.keep _ _ _ Y (fun _ _ => ⟨I (by simp), I (by simp)⟩)
  exact (Z.trans_lt (P.mono _ (I (by simp)) _ (I (by simp)) C')).not_ge
    (D.test.isolates D.low D.reach g ((reach_le R).trans X) FR)

include hreg U J PB Ra D Early Rows in
theorem SealedInterior.entry_from :
    ∃ r', r₀ ≤ r' ∧ r' ≤ a ∧ Reach r' c ∧ MovingWindowFrom (o) d r₀ d r' t δ := by
  obtain ⟨r', g, Z, R⟩ := first_reaching D.low
  have H := reach_le R
  have rr' : r₀ ≤ r' := PB.source_above Ra.le g R
  have E := H.trans (reach_le D.reach)
  have B := E.trans D.bound
  have A : ReachParent d r' := ⟨g, (U.limit.reach hreg U.lt.le).2.lower g.le B, Z⟩
  exact ⟨r', rr', H, reach_trans R D.reach, .inl rfl, A, rr', B, Early.mono H,
    Rows.mono H, fun {_ _ _ _} Mv =>
      skip_no_actual_move hreg U PB le_rfl A (.inl rfl) rr' B J (Early.mono H) (Rows.mono H) Mv⟩

include hreg U J PB Ra dc₀ Act₀ C0step C0a M D Early Rows in
theorem SealedInterior.high_above
    (e : E n x y) (H : t < x n) (V : y n < δ) (s : i < n)
    (G : d < x i) (m : x i < y i) (Y : y i ≤ t) : c < x i := by
  classical
  have W := H.trans_le (e.shape.le _ le_rfl)
  have R := (U.limit.reach hreg U.lt.le).2
  have L := U.limit.1.trans G
  have Z := (U.minimal.local_lower hreg U.base e H V s L m Y).1
  have Mark : Marked (Response n x y E E) (y n) d d := by
    by_contra N
    exact (U.immediate hreg (QuietObstruction.exceptional hreg U e V s
      (G.trans m).le Y N).motion).2 Z W
  obtain ⟨r', _, _, Rc, B⟩ := D.entry_from hreg U J PB Ra Early Rows
  have RX : r' ≤ x i := by
    refine le_of_not_gt fun k => ?_
    have A : SourceMark d d n x y := ⟨Mark, fun _ P => (P.lt.not_ge P.low.le).elim⟩
    have E' := B.bound.trans_lt W
    rcases skip_window_fixed_or_escape hreg B e V E'.le (.inl E') s G.le k
        (R.lower (G.trans m).le Y) Y Mark A with E' | X
    exacts [m.ne E', X.step.2 Z W]
  by_contra! X
  refine m.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 e s L X ?_)
  intro F FL
  have CT := D.strict hreg U M
  obtain ⟨B', BL, BT⟩ := D.roof_test_above hreg U dc₀ Act₀ C0step C0a M Rows
  let Z' := insert q (B'.filter (· < d))
  have NE := Finset.insert_nonempty q (B'.filter (· < d))
  have J' : Z'.max' NE < d := (Finset.mem_insert.mp (Z'.max'_mem NE)).elim
    (fun h => h.trans_lt U.limit.1) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨p, zp, pd, _, Reg⟩ := U.limit.2 _ J'
  have qp := (Z'.le_max' _ (Finset.mem_insert_self _ _)).trans_lt zp
  obtain ⟨A, AL, AT⟩ := Mark
  let T := {q, d, r', c, t, y i} ∪ (A ∪ (B' ∪ F))
  have dr := B.parent.lt
  obtain ⟨I, f, P, N, E', ft⟩ :=
    DotJointPinsReachLimitHighTopRespond.high_respond_fixing_region_top hreg U.minimal Reg
      e H V s (pd.trans G) m Y T (by
        intro z h
        simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | h | h | h
        exacts [U.base.lt.trans W, U.lt.trans W, B.bound.trans_lt W, CT.trans W, W, Y.trans_lt W,
          AL _ h, (BL _ h).trans_lt (CT.trans W), (FL _ h).trans_lt (CT.trans W)])
  have dI : d ∈ I := E' (by simp [T])
  have rI : r' ∈ I := E' (by simp [T])
  have cI : c ∈ I := E' (by simp [T])
  have tI : t ∈ I := E' (by simp [T])
  have yI : y i ∈ I := E' (by simp [T])
  have fy := P.pin _ s.le yI
  have fr := (N.mono _ rI _ yI (RX.trans_lt m)).trans_eq fy
  have fd := AT _ _ P (fun _ l => E' (by simp [T, l]))
  have RT : Reach (f d) t := ft ▸ N.keep _ _ _ R (fun _ _ => ⟨dI, tI⟩)
  have RI : Reach (f r') (f c) := N.keep _ _ _ Rc (fun _ _ => ⟨rI, cI⟩)
  have df := fd.trans_lt (N.mono _ dI _ rI dr)
  have U' := D.test.isolates D.low D.reach df (fr.le.trans X) RI
  have fd' := (fd.eq_or_lt.resolve_right fun h =>
    CT.not_ge (D.test.isolates D.low D.reach h
      ((N.mono _ dI _ rI dr).le.trans (fr.le.trans X)) RT)).symm
  have Q' := N.restrict (show B' ⊆ I from fun _ h => E' (by simp [T, h]))
  have Q'' : PosCopy (x n) d B' f := ⟨Q'.mono, fun _ l h => Q'.fix _ l
    ((Z'.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨l, h⟩))).trans_lt zp),
    Q'.bound, Q'.keep⟩
  have fc := le_antisymm U' (BT _ (Finset.Subset.refl _) _ _ Q'' fd' fd)
  exact ⟨f, (show PosCopy (x n) q I f from
    ⟨N.mono, fun _ l h => N.fix _ l (h.trans qp), N.bound, N.keep⟩).restrict
      (fun _ l => E' ((Finset.mem_insert.mp l).elim (fun h => by simp [T, h])
        (fun h => by simp [T, h]))), N.fix _ (E' (by simp [T])) qp, fy, fc⟩

include hreg U J PB Ra dc₀ Act₀ C0step C0a M D Early Rows in
theorem SealedInterior.no_over_above : NoOver d c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro l u v N X CL
  have Y := (D.level_above hreg U dc₀ Act₀ C0step C0a M Rows).blocks (age_motion N) X
  have YT := Y.trans D.bound
  have R := (U.limit.reach hreg U.lt.le).2
  rcases lt_or_ge t l with h | h
  · obtain ⟨b, H⟩ := exists_covBy_of_noMaxOrder t
    have Z : IsGreatest {z | Reach d z} t := ⟨R, fun _ g => U.base.top.2 (reach_trans
      (Reach.lower U.base.top.1 U.limit.1.le U.lt.le) g)⟩
    have P := clip_above_base Z H N YT h
    exact X.not_gt (D.high_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows P.2 H.lt (U.room le_rfl H)
      (i := 1) (by decide) P.lo P.1 YT)
  obtain ⟨r', _, _, Rc, B⟩ := D.entry_from hreg U J PB Ra Early Rows
  have RX : r' ≤ u := by
    refine le_of_not_gt fun g => ?_
    have Mark := QuietObstruction.anchored hreg U le_rfl N (h.trans_lt U.base.bound) YT
    have A : SourceMark d d 2 (triple d u l) (triple d v l) :=
      ⟨Mark, fun _ P => (P.lt.not_ge P.low.le).elim⟩
    have W := (reach_le Rc).trans_lt CL
    rcases skip_window_fixed_or_escape hreg B N.2 (h.trans_lt U.base.bound) W.le (.inl W)
        (i := 1) (by decide) N.lo.le g (R.lower (N.lo.trans N.1).le YT) YT Mark A with E' | E'
    · exact N.1.ne E'
    have I := E'.unmarked
    obtain ⟨z, Z', P, _⟩ := I
    have Z : v = c := Y.eq_or_lt.resolve_right fun p => E'.step.2 p CL
    change PinnedFrom d z v at P
    rw [Z] at P
    rcases Z'.eq_or_lt with rfl | g
    · exact B.parent.no_cofinal P.cofinal
    exact B.parent.gap _ P.low g (P.reach.lower g.le (reach_le Rc))
  refine N.1.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 N.2 (i := 1) (by decide)
    (U.limit.1.trans N.lo) X ?_)
  intro F FL
  obtain ⟨A, AL, AT⟩ := D.roof_test_above hreg U dc₀ Act₀ C0step C0a M Rows
  let G := {d, r', c, q, v} ∪ (A ∪ F)
  have dr := B.parent.lt
  have rc := reach_le Rc
  obtain ⟨f, P⟩ := N.2.respond G (by
    intro z m
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl) | m | m
    exacts [dr.trans (rc.trans_lt CL), rc.trans_lt CL, CL, U.limit.1.trans (dr.trans (rc.trans_lt CL)),
      N.hi, (AL _ m).trans_lt CL, (FL _ m).trans_lt CL])
  have Q : PosCopy l d G f := ⟨P.mono, P.fix, P.bound, P.keep⟩
  have rG : r' ∈ G := by simp [G]
  have cG : c ∈ G := by simp [G]
  have vG : v ∈ G := by simp [G]
  have fd : f d = d := P.pin 0 (by decide) (show d ∈ G from by simp [G])
  have fy : f v = u := P.pin 1 (by decide) vG
  have df := fd.symm.trans_lt (Q.mono _ (by simp [G]) _ rG dr)
  have fr := (Q.mono _ rG _ vG (RX.trans_lt N.1)).trans_eq fy
  have I : Reach (f r') (f c) := Q.keep _ _ _ Rc (fun _ _ => ⟨rG, cG⟩)
  have fc := le_antisymm (D.test.isolates D.low D.reach df (fr.le.trans X) I)
    (AT _ (fun _ m => by simp [G, m]) _ _ Q fd fd.ge)
  have Q' : PosCopy l q G f := ⟨Q.mono, fun _ m h => Q.fix _ m (h.trans U.limit.1), Q.bound, Q.keep⟩
  have T : insert v F ⊆ G := fun _ m => (Finset.mem_insert.mp m).elim
    (fun h => by simp [G, h]) (fun h => by simp [G, h])
  exact ⟨f, Q'.restrict T, Q.fix _ (by simp [G]) U.limit.1, fy, fc⟩

include hreg U J PB Ra dc₀ Act₀ C0step C0a M D Early Rows in
theorem SealedInterior.fixed_above (e : E n x y) (V : c < y n)
    (Z : FixThrough d n x y) (s : i < n) (X : x i ≤ c) : x i = y i := by
  rcases le_or_gt (x i) d with g | g
  · exact Z.lock e s g
  exact (e.shape.le _ s.le).eq_or_lt.resolve_right fun h =>
    D.no_over_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows _ _ _ (Z.relative_motion e s g h) X V

include hreg U PB Ra dc₀ Act₀ C0step C0a M D Early Rows in
theorem SealedInterior.stop_below_above (K : c ⋖ j) (V : j < l)
    (G : d ≤ v) (X : v ≤ a) : ChainStop d d v l := by
  rcases lt_or_ge v r₀ with vr | rv
  · exact PB.stop G vr (Ra.le.trans ((reach_le D.reach).trans K.le)) (.inl V)
  have JT := le_of_not_gt (K.2 (D.strict hreg U M))
  have AC := reach_le D.reach
  rcases X.eq_or_lt with rfl | X
  · exact D.stop_above hreg U dc₀ Act₀ C0step C0a M Rows K.lt JT V (.inr M) AC
  rcases G.eq_or_lt with rfl | G
  · exact .base _ _ _
  have A := D.test.next_parent D.low D.reach K
    ((U.limit.reach hreg U.lt.le).2.lower (D.low.le.trans (AC.trans K.le)) JT)
  apply stop_from_first_inactive hreg U A (.inl rfl) G (X.trans_le (AC.trans K.le))
    JT V.le (.inl V)
  · exact fun _ _ h m => D.stop_above hreg U dc₀ Act₀ C0step C0a M Rows K.lt JT V m (h.trans (X.le.trans AC))
  intro b db S' R N u _ L H
  have rb : r₀ ≤ b := PB.source_above rv db R
  obtain ⟨s, Z⟩ := Early b rb ((reach_le R).trans_lt X) S' _ L H
  exact ⟨s, Z.top, SourceGeometry.relative hreg U Z L.low N⟩

include hreg U Ra D Rows in
theorem SealedInterior.agree_inside_from (Rp : r₀ ≤ p) (Mp : AnyMotion (o) d p)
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
theorem SealedInterior.inside_mark_from (Rp : r₀ ≤ p) (Mp : AnyMotion (o) d p)
    (e : E n x y) (V : y n < c) (s : i < n)
    (R : Reach p (y i)) (N : ¬AnyMotion (o) d (y i)) :
    Marked (Response n x y E E) (y n) p p := by
  have Y := V.le.trans D.bound
  have T := (e.shape.right _ _ s le_rfl).le.trans Y
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra h
    exact N ⟨_, (QuietObstruction.exceptional hreg U e (Y.trans_lt U.base.bound) s
      (Mp.choose_spec.1.le.trans (reach_le R)) T h).motion⟩
  exact (D.immediate_from hreg U Ra Rows).mark hreg U PB Rp Mp e V Y s R
    (le_of_not_gt fun h => h.not_ge ((reach_le R).trans_eq
      (D.agree_inside_from hreg U Ra Rows Rp Mp e V s R N _ s.le h.le).symm)) Md (.inl N)

include hreg U PB Ra D Rows in
theorem SealedInterior.inside_row_from (Rp : r₀ ≤ p) (Mp : AnyMotion (o) d p)
    (e : E n x y) (V : y n < c) (s : i < n)
    (R : Reach p (y i)) (N : ¬AnyMotion (o) d (y i)) :
    SourceMark d p n x y ∧ ∀ m ≤ n, x m ≤ p → x m = y m :=
  ⟨⟨D.inside_mark_from hreg U PB Ra Rows Rp Mp e V s R N, fun _ P =>
    D.inside_mark_from hreg U PB Ra Rows (PB.source_above Rp P.low P.reach)
      (P.above hreg Mp) e V s (reach_trans P.reach R) N⟩,
    D.agree_inside_from hreg U Ra Rows Rp Mp e V s R N⟩

section MarkedDrop

variable (e : E n x y) (V : y n < δ) (s : i < n) (g : d ≤ x i) (X : x i ≤ c)
  (m : x i < y i) (C' : c < y n) (Md : Marked (Response n x y E E) (y n) d d)

include hreg U J PB Ra dc₀ Act₀ C0step C0a M D Early Rows e V s g X m C' Md

theorem SealedInterior.rising_above (F : Finset Ω) (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      d < f d ∧ f d < x i ∧ Reach (f d) (x i) ∧ f (y i) = x i ∧
      f c ≤ c ∧ (ChainActive (o) d (f d) → f c = c) := by
  classical
  obtain ⟨A, H, T⟩ := D.activeLevel_above hreg U dc₀ Act₀ C0step C0a M Rows
  have dc := D.low.trans_le (reach_le D.reach)
  have N : ¬FixThrough d n x y := fun z => m.ne (D.fixed_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e C' z s X)
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans g) (X.trans D.bound)
  let G := {d, c} ∪ (A ∪ F)
  obtain ⟨f, P, Q, B, Z, R, I⟩ := rising_replies hreg U e V s (g.trans_lt m) Y Md N G (by
    intro z b
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
    rcases b with (rfl | rfl) | b | b
    exacts [dc.trans C', C', (H _ b).trans_lt C', L _ b])
  have W : Reach (f d) (f c) := Q.keep _ _ _ ((U.limit.reach hreg U.lt.le).2.lower dc.le D.bound)
    (fun _ _ => ⟨by simp [G], by simp [G]⟩)
  have K := D.test.isolates D.low D.reach B (Z.le.trans X) W
  have F' : F ⊆ G := fun _ b => by simp [G, b]
  have G' := Q.restrict F'
  exact ⟨f, ⟨G'.mono, fun _ b => P.fix _ (F' b), fun _ h b => P.pin _ h (F' b), G'.bound, G'.keep⟩,
    G', B, Z, R, I, K, fun h => le_antisymm K (T (fun _ b => by simp [G, b]) Q h)⟩

theorem SealedInterior.no_stop_above : ¬ChainStop d d (x i) (y n) := by
  rintro ⟨A, H, T⟩
  obtain ⟨_, _, P, L, _, R, _⟩ := D.rising_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md A H
  exact L.not_ge (T (Finset.Subset.refl _) P R)

theorem SealedInterior.input_above : w ≤ y i := by
  classical
  by_contra! h
  have qx := U.limit.1.trans_le g
  have yc := h.trans (D.first.lt.trans D.second.lt)
  have L : Motion q c (x i) (y i) := by
    refine ⟨m, unfold_E.mpr ⟨trip_shape qx m.le yc, ?_⟩⟩
    intro F low
    let G := {c, q} ∪ F
    have I : F ⊆ G := Finset.subset_union_right
    have cG : c ∈ G := by simp [G]
    obtain ⟨f, _, P, _, _, _, Y, Z, _⟩ := D.rising_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md G (by
      intro z b
      simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
      rcases b with (rfl | rfl) | b
      exacts [C', qx.trans (X.trans_lt C'), (low _ b).trans C'])
    have T := P.restrict I
    refine ⟨f, T.mono, fun _ b h => T.fix _ b (h.trans U.limit.1), ?_,
      fun _ b => (P.mono _ (I b) _ cG (low _ b)).trans_le Z, T.keep⟩
    intro j h b
    interval_cases j
    exacts [P.fix q (by simp [G]) U.limit.1, Y, (lt_irrefl c (low _ b)).elim]
  exact quiet_pair_low (D.quiet hreg U M) D.first D.second L qx.le h

theorem SealedInterior.inactive_above : ¬AnyMotion (o) d (x i) := by
  classical
  intro A
  exact m.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 e s (U.limit.1.trans_le g) X (by
    intro F L
    let G := insert q (insert (y i) F)
    have yc := e.shape.right _ _ s le_rfl
    obtain ⟨f, _, P, B, _, R, Y, _, H⟩ := D.rising_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md G (by
      intro z b
      simp only [G, Finset.mem_insert] at b
      rcases b with rfl | rfl | b
      exacts [U.limit.1.trans ((g.trans_lt m).trans yc), yc, (L _ b).trans_lt C'])
    have P' : PosCopy (x n) q G f :=
      ⟨P.mono, fun _ b h => P.fix _ b (h.trans U.limit.1), P.bound, P.keep⟩
    exact ⟨f, P'.restrict (Finset.subset_insert _ _),
      P.fix _ (by simp [G]) U.limit.1, Y, H (ChainActive.before hreg (.inr A) R B.le)⟩))

theorem SealedInterior.output_above : x i < w := by
  classical
  by_contra! h
  have Q := D.pin.active hreg M D.pinLt
  have dc := D.low.trans_le (reach_le D.reach)
  have wc := D.first.lt.trans D.second.lt
  let G : Finset Ω := {d, w, k, c}
  have dG : d ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have kG : k ∈ G := by simp [G]
  have cG : c ∈ G := by simp [G]
  have K : ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, PosCopy (x n) d F f ∧ f (y i) = x i ∧ f c = c := by
    intro F L
    obtain ⟨u, _, E, B', _, S', I, Z'', H'⟩ := D.rising_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md
      (G ∪ F) (by
        intro z b
        rcases Finset.mem_union.mp b with b | b
        · simp only [G, Finset.mem_insert, Finset.mem_singleton] at b
          rcases b with rfl | rfl | rfl | rfl
          exacts [dc.trans C', wc.trans C', D.second.lt.trans C', C']
        exact L _ b)
    have P' := E.restrict (show G ⊆ G ∪ F from Finset.subset_union_left)
    have U' := D.first.le_of_lt ((P'.mono _ wG _ kG D.first.lt).trans_le
      (D.second.le_of_lt ((P'.mono _ kG _ cG D.second.lt).trans_le Z'')))
    exact ⟨u, E.restrict Finset.subset_union_right, I, H' (ChainActive.before hreg (.inr Q) (S'.lower
      ((P'.mono _ dG _ wG (D.low.trans D.pinLt)).le.trans U') h) B'.le)⟩
  exact m.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 e s (U.limit.1.trans_le g) X (by
    intro F L
    obtain ⟨u, P, I, W⟩ := K (insert q (insert (y i) F)) (by
      intro z b
      simp only [Finset.mem_insert] at b
      rcases b with rfl | rfl | b
      exacts [U.limit.1.trans (dc.trans C'), e.shape.right _ _ s le_rfl, (L _ b).trans_lt C'])
    have Q' := P.restrict (show insert (y i) F ⊆ _ from Finset.subset_insert _ _)
    exact ⟨u, ⟨Q'.mono, fun _ b H => Q'.fix _ b (H.trans U.limit.1), Q'.bound, Q'.keep⟩,
      P.fix _ (by simp) U.limit.1, I, W⟩))

theorem SealedInterior.above_from : a < x i := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have L := D.input_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md
  have N := D.inactive_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md
  by_contra! B
  have h := B.lt_of_ne fun e => N (e.symm ▸ M)
  rcases le_or_gt (y i) c with H | H
  · obtain ⟨z, Z, P⟩ := D.origins _ h
    have A := D.ancestor P
    have Y := P.lt.trans (D.pinLt.trans_le L)
    have R : Reach z (y i) := Reach.lower A.1 Y.le H
    have rz : r₀ ≤ z := PB.source_above Ra.le P.low P.reach
    have Q := Rows z rz P.lt (no_step_of_reach R Y) (P.above hreg M)
    rcases Q e V s Y.le (H.trans D.bound) R Md with G | W
    · exact m.ne (G.2 _ s.le Z.le)
    have E' := H.eq_or_lt.resolve_right fun u => W.step.2 u C'
    exact D.end_inactive hreg U (E' ▸ W.active)
  obtain ⟨r, K⟩ := exists_covBy_of_noMaxOrder c
  have R := (le_of_not_gt (K.2 H)).trans_lt (e.shape.right _ _ s le_rfl)
  exact D.no_stop_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md
    (D.stop_below_above hreg U PB Ra dc₀ Act₀ C0step C0a M Early Rows K R g B)

theorem SealedInterior.inside_from (F : Finset Ω) (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      a < f d ∧ f d < x i ∧ Reach (f d) (x i) ∧ f (y i) = x i ∧
      Reach (f d) (f c) ∧ f c < w ∧ ¬AnyMotion (o) d (f d) := by
  classical
  have B := D.above_from hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md
  have T := D.output_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md
  have W := D.input_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md
  have ac := reach_le D.reach
  let G := {d, a, w, k, c, y i} ∪ F
  have I : F ⊆ G := Finset.subset_union_right
  have dG : d ∈ G := by simp [G]
  have aG : a ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have cG : c ∈ G := by simp [G]
  obtain ⟨f, P, Q, df, fx, R, Y, _, A⟩ := D.rising_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md G (by
    intro z b
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
    rcases b with (rfl | rfl | rfl | rfl | rfl | rfl) | b
    exacts [D.low.trans (ac.trans_lt C'), ac.trans_lt C', D.first.lt.trans (D.second.lt.trans C'),
      D.second.lt.trans C', C', e.shape.right _ _ s le_rfl, L _ b])
  have N : ¬ChainActive (o) d (f d) := by
    intro H
    have qa := U.limit.1.trans (df.trans (Q.mono _ dG _ aG D.low))
    have J' := (D.fixed_pair hreg (D.quiet hreg U M) Q aG wG (by simp [G]) cG
      qa.le ((botElem_le hreg _).trans_lt qa) (A H)).1
    exact T.not_ge (J'.ge.trans ((W.eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun e => (Q.mono _ wG _ (by simp [G]) e).le)).trans_eq Y))
  have RC : Reach (f d) (f c) := Q.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (D.low.le.trans ac) D.bound)
    (fun _ _ => ⟨dG, cG⟩)
  have S' := Q.restrict I
  refine ⟨f, ⟨S'.mono, fun _ b => P.fix _ (I b), fun _ h b => P.pin _ h (I b), S'.bound, S'.keep⟩,
    S', ?_, fx, R, Y, RC, ?_, fun h => N (.inr h)⟩
  · exact lt_of_not_ge fun h => N (ChainActive.before hreg (.inr M) (R.lower h B.le) df.le)
  exact lt_of_not_ge fun h => N (ChainActive.before hreg (.inr (D.pin.active hreg M D.pinLt))
    (RC.lower (fx.trans T).le h) df.le)

theorem SealedInterior.inner_failure_from :
    ∃ p b l, InnerFailure (o) d a p b (x i) l w := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have B := D.above_from hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md
  have W := D.output_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md
  have N := D.inactive_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md
  have od := (botElem_le hreg _).trans_lt U.limit.1
  have R := (U.limit.reach hreg U.lt.le).2
  obtain ⟨p, H⟩ := moving_maximum hreg od (R.lower g (X.trans D.bound))
  have L := H.greatest _ (D.reach.lower B.le X) M
  have dp := D.low.trans_le L
  have Mp := H.moves dp
  have px := (reach_le H.reaches).lt_of_ne fun t => N (t ▸ Mp)
  obtain ⟨b, pb, Gap, Rb⟩ := first_reaching px
  have A : ReachParent p b := ⟨pb, H.reaches.lower pb.le (reach_le Rb), Gap⟩
  have db := dp.trans pb
  have bx := reach_le Rb
  have Nb : ¬AnyMotion (o) d b := fun h => pb.not_ge (H.greatest _ Rb h)
  obtain ⟨l, Top⟩ := bounded_reach_top (fun z (h : Reach b z) =>
    D.test.isolates D.low D.reach db (bx.trans X) h)
  have Rl : Reach b l := Top.1
  have bl := reach_le Rl
  have lw : l < w := by
    by_contra! h
    exact Nb ((ChainActive.before hreg (.inr (D.pin.active hreg M D.pinLt))
      (Rl.lower (bx.trans W.le) h) db.le).resolve_left db.ne')
  have Fail : ¬RelativeBlock b l l := by
    rintro ⟨T, TL, Test⟩
    obtain ⟨r, K⟩ := exists_covBy_of_noMaxOrder l
    have rw := le_of_not_gt (K.2 lw)
    have wy := D.first.lt.trans (D.second.lt.trans C')
    let G := {d, b, l, r} ∪ T
    have dG : d ∈ G := by simp [G]
    have bG : b ∈ G := by simp [G]
    have rG : r ∈ G := by simp [G]
    obtain ⟨f, _, P, af, fx, Z, _, _, _, Q⟩ := D.inside_from hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md G (by
      intro z h
      simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with (rfl | rfl | rfl | rfl) | h
      exacts [D.low.trans (D.pinLt.trans wy), bl.trans_lt (lw.trans wy), lw.trans wy,
        rw.trans_lt wy, (TL _ h).trans_lt (lw.trans wy)])
    have X' : b ≤ f d := by
      by_contra! h
      have L' := Z.lower h.le bx
      have Y := le_of_not_gt (fun g => A.gap _ g h L')
      exact Q ((ChainActive.before hreg (.inr Mp) (L'.lower Y pb.le)
        (D.low.trans af).le).resolve_left (D.low.trans af).ne')
    have Z' := Test _ Finset.subset_union_right _ _ _ P (X'.trans (P.mono _ dG _ bG db).le)
    have R' := R.lower (db.le.trans (bl.trans K.le))
      (rw.trans (D.first.le.trans (D.second.le.trans D.bound)))
    have T' : Reach (f d) (f r) := P.keep _ _ _ R' (fun _ _ => ⟨dG, rG⟩)
    exact (Z'.trans_lt (P.mono _ (by simp [G]) _ rG K.lt)).not_ge
      (Top.2 (reach_trans (Rb.lower X' fx.le) T'))
  exact ⟨p, b, l, A, Mp, L, Rb, Top, lw, bl.lt_of_ne (fun t => by subst l; exact Fail (.base _)), Nb, Fail⟩

end MarkedDrop

include hreg U PB Ra D Rows in
theorem InnerFailure.move_from (H : InnerFailure (o) d a p b v l w) :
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
  obtain ⟨Pm, Eq⟩ := D.inside_row_from hreg U PB Ra Rows (Ra.le.trans H.above) H.active e (B.trans_lt lc) s Rt Z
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

include hreg U J PB Ra dc₀ Act₀ C0step C0a M D Early Rows in
theorem SealedInterior.marked_fixed_above
    (e : E n x y) (V : y n < δ) (C' : c < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (s : i < n) (g : d ≤ x i) (X : x i ≤ c) : x i = y i := by
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  obtain ⟨p, b, l, F⟩ := D.inner_failure_from hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows e V s g X m C' Md
  obtain ⟨n', i', x', y', H, L⟩ := F.move_from hreg U PB Ra D Rows
  exact (D.immediate_from hreg U Ra Rows).no_move hreg U PB J D.bound (.inr F.active) F.parent
    (Ra.le.trans (F.above.trans F.parent.lt.le)) H
    (L.trans_lt (F.below.trans (D.first.lt.trans D.second.lt)))

include hreg U J PB Ra dc₀ Act₀ C0step C0a M D Rows in
theorem SealedInterior.stop_all_above
    (G : d ≤ v) (X : v ≤ c) (C' : c < j) (V : j < l) :
    ChainStop d d v l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases lt_or_ge v r₀ with vr | rv
  · exact PB.stop G vr (Ra.le.trans ((reach_le D.reach).trans C'.le)) (.inl V)
  rcases G.eq_or_lt with rfl | G
  · exact .base _ _ _
  obtain ⟨r, K⟩ := exists_covBy_of_noMaxOrder c
  have JT := le_of_not_gt (K.2 (D.strict hreg U M))
  have rl := (le_of_not_gt (K.2 C')).trans_lt V
  have A := D.test.next_parent D.low D.reach K
    ((U.limit.reach hreg U.lt.le).2.lower (G.le.trans (X.trans K.le)) JT)
  apply stop_from_first_inactive hreg U A (.inl rfl) G (X.trans_lt K.lt) JT rl.le (.inl rl)
  · exact fun _ _ h m => D.stop_above hreg U dc₀ Act₀ C0step C0a M Rows K.lt JT rl m (h.trans X)
  intro b db S' R N u _ L H
  have rb : r₀ ≤ b := PB.source_above rv db R
  have bc := ((reach_le R).trans X).lt_of_ne (fun e => S' ⟨_, e.symm ▸ D.second⟩)
  have bk := (D.second.le_of_lt bc).lt_of_ne (fun e => S' ⟨_, e.symm ▸ D.first⟩)
  have bw := D.first.le_of_lt bk
  obtain ⟨s, Z⟩ := (D.immediate_from hreg U Ra Rows).geometry hreg U PB J D.bound b rb bc S' _ L H
  have sw : s < w := by
    by_contra! h
    have RR := (show Reach b s from Z.top.1).lower bw h
    exact N ((ChainActive.before hreg (.inr (D.pin.active hreg M D.pinLt)) RR db.le).resolve_left db.ne')
  exact ⟨s, Z.top, local_source_relative hreg U Z (sw.trans (D.first.lt.trans D.second.lt)) L.low N⟩

include hreg U J PB Ra dc₀ Act₀ C0step C0a M D Early Rows in
/-- Any `SealedInterior` above `[d, r₀)` anchored by `ActiveLevel (o) d c₀`
seals into a full `ProtectedThroughAct (o) d c t δ` (`r₀ < a < c < t`). -/
theorem SealedInterior.protectedThroughAct_above :
    ProtectedThroughAct (o) d c t δ :=
  ⟨⟨D.low.le.trans (reach_le D.reach),
    D.strict hreg U M,
    D.level_above hreg U dc₀ Act₀ C0step C0a M Rows,
    fun {_ _} => D.test.isolates D.low D.reach,
    fun {_ _ _} => D.stop_all_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Rows,
    fun {_ _ _ _} => D.marked_fixed_above hreg U J PB Ra dc₀ Act₀ C0step C0a M Early Rows⟩,
   D.activeLevel_above hreg U dc₀ Act₀ C0step C0a M Rows⟩

end SealAbove

/-! ### Main extension theorems: base, successive, ω-chain, accumulating limits, maximal limit -/

/-- Base step: on any unpassed path, there is a first sealed interval
`ProtectedThroughAct (o) d c t δ` with `d < c < t`. -/
theorem exists_first_protectedThroughAct (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (No : ¬PathSuccess (o) q d t δ) :
    ∃ c, d < c ∧ ProtectedThroughAct (o) d c t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r₀, K⟩ := exists_covBy_of_noMaxOrder d
  have PB := ProtectedBelow.of_base (z₀ := o) U K
  obtain ⟨a, ra, _, M, Early, I, Rows⟩ := unpassed_path_requires_interior_from hreg U J PB No
  obtain ⟨w, k, c, D⟩ := InteriorE_sealed_above hreg U PB ra M (ActiveLevel.base (o) d)
    (fun _ du => le_of_not_gt (K.2 du)) (K.lt.trans ra) I Rows
  exact ⟨c, D.low.trans_le (reach_le D.reach),
    D.protectedThroughAct_above hreg U J PB ra le_rfl (ActiveLevel.base (o) d)
      (fun _ du => le_of_not_gt (K.2 du)) (K.lt.trans ra) M Early Rows⟩

/-- **Unconditional successive interval extension**: on any unpassed path,
every sealed interval `ProtectedThroughAct (o) d c t δ` extends strictly to
some `c' > c` with `ProtectedThroughAct (o) d c' t δ`. -/
theorem ProtectedThroughAct.extend_next (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (No : ¬PathSuccess (o) q d t δ)
    (D : ProtectedThroughAct (o) d c t δ) :
    ∃ c', c < c' ∧ ProtectedThroughAct (o) d c' t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r₀, K⟩ := exists_covBy_of_noMaxOrder c
  have PB := D.to_below K
  obtain ⟨a, ra, _, M, Early, I, Rows⟩ := unpassed_path_requires_interior_from hreg U J PB No
  have C0step : ∀ u, c < u → r₀ ≤ u := fun _ cu => le_of_not_gt (K.2 cu)
  obtain ⟨w, k, c', D'⟩ := InteriorE_sealed_above hreg U PB ra M D.activeLevel C0step (K.lt.trans ra) I Rows
  exact ⟨c', (K.lt.trans ra).trans_le (reach_le D'.reach),
    D'.protectedThroughAct_above hreg U J PB ra D.through.low D.activeLevel C0step (K.lt.trans ra) M Early Rows⟩

/-- **Induced ω-chain and first accumulating limit**: on any unpassed path,
iterating `ProtectedThroughAct.extend_next` produces a strictly increasing
ω-chain `c : ℕ → Ω` of sealed intervals strictly below `t`, together with its
accumulating limit `r_ω < t` satisfying `ProtectedBelow (o) d r_ω t δ` and `¬Step r_ω`. -/
theorem exists_omega_chain_protectedThrough (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (No : ¬PathSuccess (o) q d t δ) :
    ∃ (c : ℕ → Ω) (r_ω : Ω),
      d < c 0 ∧
      (∀ n, c n < c (n + 1)) ∧
      (∀ n, ProtectedThroughAct (o) d (c n) t δ) ∧
      (∀ n, c n < r_ω) ∧
      r_ω < t ∧ ¬Step r_ω ∧
      ProtectedBelow (o) d r_ω t δ ∧
      (∀ x < r_ω, ∃ n, x < c n) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨c₀, dc₀, P₀⟩ := exists_first_protectedThroughAct hreg U J No
  let step : ∀ x : {c // ProtectedThroughAct (o) d c t δ},
      {c' // x.1 < c' ∧ ProtectedThroughAct (o) d c' t δ} :=
    fun x =>
      let h := x.2.extend_next hreg U J No
      ⟨h.choose, h.choose_spec⟩
  let seq : ℕ → {c // ProtectedThroughAct (o) d c t δ} :=
    Nat.rec ⟨c₀, P₀⟩ (fun _ prev => ⟨(step prev).1, (step prev).2.2⟩)
  let c : ℕ → Ω := fun n => (seq n).1
  have hP : ∀ n, ProtectedThroughAct (o) d (c n) t δ := fun n => (seq n).2
  have hInc : ∀ n, c n < c (n + 1) := fun n => (step (seq n)).2.1
  let succ (x : Ω) : Ω := (exists_covBy_of_noMaxOrder x).choose
  have hSucc : ∀ x, x ⋖ succ x := fun x => (exists_covBy_of_noMaxOrder x).choose_spec
  let S : Set Ω := {r | ∃ n, r = succ (c n)}
  have S_ne : S.Nonempty := ⟨succ (c 0), 0, rfl⟩
  have S_sub : ∀ r ∈ S, ProtectedBelow (o) d r t δ := by
    rintro r ⟨n, rfl⟩
    exact (hP n).to_below (hSucc (c n))
  obtain ⟨r_ω, PB_ω, UB_ω, Mem_or_Lim⟩ := ProtectedBelow.exists_max_of_family hreg S S_ne S_sub
  have NotMem : r_ω ∉ S := by
    rintro ⟨n, rfl⟩
    have lt1 : succ (c n) ≤ c (n + 1) := le_of_not_gt ((hSucc (c n)).2 (hInc n))
    have lt2 : succ (c n) < succ (c (n + 1)) := lt1.trans_lt (hSucc (c (n + 1))).lt
    exact lt2.not_ge (UB_ω _ ⟨n + 1, rfl⟩)
  obtain ⟨NStep, Lim⟩ := Mem_or_Lim.resolve_left NotMem
  refine ⟨c, r_ω, dc₀, hInc, hP, ?_, PB_ω.strict hreg U, NStep, PB_ω, ?_⟩
  · intro n
    exact (hSucc (c n)).lt.trans_le (UB_ω _ ⟨n, rfl⟩)
  · intro x hx
    obtain ⟨r, ⟨n, rfl⟩, xr, _⟩ := Lim x hx
    have xcn : x < c (n + 1) := xr.trans_le (le_of_not_gt ((hSucc (c n)).2 (hInc n)))
    exact ⟨n + 1, xcn⟩

/-- **Accumulating limit extension (direct active-level case)**: if a protected
boundary `r₀` satisfies `ActiveLevel (o) d r₀`, it extends strictly past `r₀`
to a new `ProtectedThroughAct (o) d c t δ` (`r₀ < c < t`). -/
theorem ProtectedBelow.extend_of_activeLevel (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (No : ¬PathSuccess (o) q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (Act : ActiveLevel (o) d r₀) :
    ∃ c, r₀ < c ∧ ProtectedThroughAct (o) d c t δ := by
  obtain ⟨a, ra, _, M, Early, I, Rows⟩ := unpassed_path_requires_interior_from hreg U J PB No
  obtain ⟨w, k, c, D⟩ := InteriorE_sealed_above hreg U PB ra M Act (fun _ h => h.le) ra I Rows
  exact ⟨c, ra.trans_le (reach_le D.reach),
    D.protectedThroughAct_above hreg U J PB ra PB.low.le Act (fun _ h => h.le) ra M Early Rows⟩

/-- **Accumulating limit extension (horizon active-level case)**: if an anchor
`c₀` with `r₀ ≤ c₀ < a` satisfies `ActiveLevel (o) d c₀`, where `a` is the first
interior obstruction above `r₀`, then `r₀` extends strictly past `c₀` to a new
`ProtectedThroughAct (o) d c t δ` (`r₀ ≤ c₀ < a < c < t`). -/
theorem ProtectedBelow.extend_of_anchor_below_interior (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (PB : ProtectedBelow (o) d r₀ t δ)
    (M : AnyMotion (o) d a) (Early : EarlierSourceGeometryFrom (o) d r₀ a t δ)
    (I : InteriorE d a t δ) (Rows : RowsFrom (o) d r₀ a t δ)
    (Rc₀ : r₀ ≤ c₀) (C0a : c₀ < a) (Act : ActiveLevel (o) d c₀) :
    ∃ c, c₀ < c ∧ ProtectedThroughAct (o) d c t δ := by
  have ra : r₀ < a := Rc₀.trans_lt C0a
  obtain ⟨w, k, c, D⟩ := InteriorE_sealed_above hreg U PB ra M Act (fun _ h => Rc₀.trans h.le) C0a I Rows
  exact ⟨c, C0a.trans_le (reach_le D.reach),
    D.protectedThroughAct_above hreg U J PB ra (PB.low.le.trans Rc₀) Act
      (fun _ h => Rc₀.trans h.le) C0a M Early Rows⟩

/-- At an inactive accumulating limit `¬AnyMotion (o) d r₀`, any first interior
`a > r₀` necessarily lies strictly beyond `l` (`l < a`), where `l` is the
greatest reach of `r₀`. -/
theorem ProtectedBelow.inactive_limit_interior_above_horizon
    (PB : ProtectedBelow (o) d r₀ t δ) (NAct : ¬AnyMotion (o) d r₀)
    (Top : IsGreatest {z | Reach r₀ z} l)
    (Ra : r₀ < a) (M : AnyMotion (o) d a) : l < a := by
  by_contra! al
  have R : Reach r₀ a := (show Reach r₀ l from Top.1).lower Ra.le al
  exact NAct ((ChainActive.before hreg (.inr M) R PB.low.le).resolve_left PB.low.ne')

/-- **Maximal accumulating limit in any strict gap `S < C`**:
on the first unpassed path of a hypothetical strict gap `S < C`, the supremum `r*`
of all sealed intervals `ProtectedThroughAct (o) d c t δ` is strictly below `t`,
is a nonstep accumulating limit of sealed intervals, satisfies `ProtectedBelow (o) d r* t δ`,
has `ReachParent d r*` and full `SourceGeometry (o) d d r* t δ l` with `∀ z > l, ¬Age d r* z`,
fails `ActiveLevel (o) d r*`, and still leaves a first interior obstruction
`InteriorE d a* t δ` with `r* < a* < t` (and no `c₀ ∈ [r*, a*)` can carry `ActiveLevel (o) d c₀`). -/
theorem gap_maximal_protected_limit (Gap : Subtype.val (iterCore hreg 1) < coreLimit hreg) :
    ∃ q d t δ r_star l a_star,
      δ ≤ Subtype.val (iterCore hreg 1) ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      d < r_star ∧ r_star < t ∧ ¬Step r_star ∧
      ProtectedBelow (o) d r_star t δ ∧
      (∀ c, ProtectedThroughAct (o) d c t δ → c < r_star) ∧
      (∀ x < r_star, ∃ c, x < c ∧ c < r_star ∧ ProtectedThroughAct (o) d c t δ) ∧
      ReachParent d r_star ∧
      SourceGeometry (o) d d r_star t δ l ∧
      (∀ z, l < z → ¬Age d r_star z) ∧
      ¬ActiveLevel (o) d r_star ∧
      r_star < a_star ∧ a_star < t ∧
      AnyMotion (o) d a_star ∧ InteriorE d a_star t δ ∧
      EarlierSourceGeometryFrom (o) d r_star a_star t δ ∧
      RowsFrom (o) d r_star a_star t δ ∧
      (∀ c₀, r_star ≤ c₀ → c₀ < a_star → ¬ActiveLevel (o) d c₀) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q, d, t, δ, hδ, J, U, _, Prior, Fail⟩ := first_path_in_gap hreg Gap
  let succ (x : Ω) : Ω := (exists_covBy_of_noMaxOrder x).choose
  have hSucc : ∀ x, x ⋖ succ x := fun x => (exists_covBy_of_noMaxOrder x).choose_spec
  let Fam : Set Ω := {r | ∃ c, r = succ c ∧ ProtectedThroughAct (o) d c t δ}
  obtain ⟨c₀, _, P₀⟩ := exists_first_protectedThroughAct hreg U J Fail
  have Fam_ne : Fam.Nonempty := ⟨succ c₀, c₀, rfl, P₀⟩
  have Fam_sub : ∀ r ∈ Fam, ProtectedBelow (o) d r t δ := by
    rintro r ⟨c, rfl, Pc⟩
    exact Pc.to_below (hSucc c)
  obtain ⟨r_star, PB, UB, Mem_or_Lim⟩ := ProtectedBelow.exists_max_of_family hreg Fam Fam_ne Fam_sub
  have NotMem : r_star ∉ Fam := by
    rintro ⟨c, rfl, Pc⟩
    obtain ⟨c', cc', Pc'⟩ := Pc.extend_next hreg U J Fail
    have lt1 : succ c ≤ c' := le_of_not_gt ((hSucc c).2 cc')
    have lt2 : succ c < succ c' := lt1.trans_lt (hSucc c').lt
    exact lt2.not_ge (UB _ ⟨c', rfl, Pc'⟩)
  obtain ⟨NStep, Lim⟩ := Mem_or_Lim.resolve_left NotMem
  have AllBelow : ∀ c, ProtectedThroughAct (o) d c t δ → c < r_star := fun c Pc =>
    (hSucc c).lt.trans_le (UB _ ⟨c, rfl, Pc⟩)
  have CofSealed : ∀ x < r_star, ∃ c, x < c ∧ c < r_star ∧ ProtectedThroughAct (o) d c t δ := by
    intro x hx
    obtain ⟨r, ⟨c, rfl, Pc⟩, xr, rr⟩ := Lim x hx
    obtain ⟨c', cc', Pc'⟩ := Pc.extend_next hreg U J Fail
    have xc' : x < c' := xr.trans_le (le_of_not_gt ((hSucc c).2 cc'))
    exact ⟨c', xc', AllBelow c' Pc', Pc'⟩
  obtain ⟨l, G, NoAge⟩ := PB.at_limit_geometry hreg U J NStep
  obtain ⟨a_star, ra, at', Ma, Early, Int, Rows⟩ := unpassed_path_requires_interior_from hreg U J PB Fail
  have NoAct : ¬ActiveLevel (o) d r_star := fun Act => by
    obtain ⟨c, rc, Pc⟩ := PB.extend_of_activeLevel hreg U J Fail Act
    exact rc.not_gt (AllBelow c Pc)
  have NoAnchor : ∀ c₀, r_star ≤ c₀ → c₀ < a_star → ¬ActiveLevel (o) d c₀ := fun c₀ rc₀ c₀a Act => by
    obtain ⟨c, c₀c, Pc⟩ := PB.extend_of_anchor_below_interior hreg U J Ma Early Int Rows rc₀ c₀a Act
    exact (rc₀.trans_lt c₀c).not_gt (AllBelow c Pc)
  exact ⟨q, d, t, δ, r_star, l, a_star, hδ, J, U, Prior, Fail,
    PB.low, PB.strict hreg U, NStep, PB, AllBelow, CofSealed,
    PB.parent_base hreg U, G, NoAge, NoAct, ra, at', Ma, Int, Early, Rows, NoAnchor⟩

#print axioms ImmediateBetween.geometry
#print axioms ImmediateBetween.no_move
#print axioms SealedInterior.protectedThroughAct_above
#print axioms exists_first_protectedThroughAct
#print axioms ProtectedThroughAct.extend_next
#print axioms exists_omega_chain_protectedThrough
#print axioms ProtectedBelow.extend_of_activeLevel
#print axioms ProtectedBelow.extend_of_anchor_below_interior
#print axioms gap_maximal_protected_limit

end LogicUnity.CrossRepo.JointPinsClosure
