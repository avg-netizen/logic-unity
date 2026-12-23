import LogicUnity.CrossRepo.DotJointPinsAccumulationOuterStops

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationOuterMarked
open JointPinsClosure DotJointPinsAccumulationRoof DotJointPinsAccumulationOuterStops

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

variable {h : Ω}

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (PB : ProtectedBelow (botElem hreg) d r₀ t δ)
  (G₀ : SourceGeometry (botElem hreg) d d r₀ t δ h)
  (Hol : PrefixLevel d h) (ha : h < a)
  (M : AnyMotion (botElem hreg) d a) (D : SealedInterior d a w k c t)
  (Early : EarlierSourceGeometryFrom (botElem hreg) d r₀ a t δ)
  (Rows : RowsFrom (botElem hreg) d r₀ a t δ)


include hreg U G₀ Hol ha M D Rows in
theorem outer_prefix_level : PrefixLevel d c :=
  pin_interval_prefix_fixed hreg U (G₀.parent.lt.le.trans G₀.longer.le) Hol D.bound
    (D.interval_above hreg U ha M)
    (sealed_roof_least_fixed hreg U (G₀.parent.lt.le.trans G₀.longer.le) Hol G₀.longer.le D Rows)

include hreg U G₀ Hol ha M D Rows in
theorem outer_roof_test : BlockThrough d d c c :=
  fixed_level_to_roof_test (outer_prefix_level hreg U G₀ Hol ha M D Rows) (D.low.le.trans (reach_le D.reach))
include hreg U J PB G₀ Hol ha M D Early Rows in
theorem outer_high_above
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
  obtain ⟨r', _, _, Rc, B⟩ := D.entry_from hreg U J PB (G₀.longer.trans ha) Early Rows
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
  obtain ⟨B', BL, BT⟩ := outer_roof_test hreg U G₀ Hol ha M D Rows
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

include hreg U J PB G₀ Hol ha M D Early Rows in
theorem outer_no_over_above : NoOver d c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro l u v N X CL
  have Y := (outer_prefix_level hreg U G₀ Hol ha M D Rows).blocks (age_motion N) X
  have YT := Y.trans D.bound
  have R := (U.limit.reach hreg U.lt.le).2
  rcases lt_or_ge t l with h | h
  · obtain ⟨b, H⟩ := exists_covBy_of_noMaxOrder t
    have Z : IsGreatest {z | Reach d z} t := ⟨R, fun _ g => U.base.top.2 (reach_trans
      (Reach.lower U.base.top.1 U.limit.1.le U.lt.le) g)⟩
    have P := clip_above_base Z H N YT h
    exact X.not_gt (outer_high_above hreg U J PB G₀ Hol ha M D Early Rows P.2 H.lt (U.room le_rfl H)
      (i := 1) (by decide) P.lo P.1 YT)
  obtain ⟨r', _, _, Rc, B⟩ := D.entry_from hreg U J PB (G₀.longer.trans ha) Early Rows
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
  obtain ⟨A, AL, AT⟩ := outer_roof_test hreg U G₀ Hol ha M D Rows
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

include hreg U J PB G₀ Hol ha M D Early Rows in
theorem outer_fixed_above (e : E n x y) (V : c < y n)
    (Z : FixThrough d n x y) (s : i < n) (X : x i ≤ c) : x i = y i := by
  rcases le_or_gt (x i) d with g | g
  · exact Z.lock e s g
  exact (e.shape.le _ s.le).eq_or_lt.resolve_right fun h =>
    outer_no_over_above hreg U J PB G₀ Hol ha M D Early Rows _ _ _ (Z.relative_motion e s g h) X V


section Drop
variable (e : E n x y) (V : y n < δ) (s : i < n) (g : d ≤ x i) (X : x i ≤ c)
  (m : x i < y i) (C' : c < y n) (Md : Marked (Response n x y E E) (y n) d d)

include hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md

theorem outer_drop_above_horizon : h < x i := by
  by_contra! xh
  obtain ⟨r', rr', _, R, W⟩ := D.entry_from hreg U J PB (G₀.longer.trans ha) Early Rows
  have hr' := image_base_above_horizon (hreg := hreg) PB G₀ (ha.trans_le (reach_le D.reach)) W.parent.lt R
  have Ry := (reach_le R).trans_lt C'
  have Stop := skip_geometry_stops hreg U PB (W.bound.trans_lt U.base.bound) W.parent W.active rr'
    W.bound W.earlier W.controls.rows g (xh.trans_lt hr') Ry.le (.inl Ry)
  obtain ⟨A, AL, AT⟩ := Stop
  have N : ¬FixThrough d n x y := fun z =>
    m.ne (outer_fixed_above hreg U J PB G₀ Hol ha M D Early Rows e C' z s X)
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans g) (X.trans D.bound)
  obtain ⟨_, _, P, B, _, R', _⟩ :=
    rising_replies hreg U e V s (g.trans_lt m) Y Md N A AL
  exact B.not_ge (AT (Finset.Subset.refl _) P R')

end Drop

#print axioms outer_prefix_level
#print axioms outer_high_above
#print axioms outer_no_over_above
#print axioms outer_drop_above_horizon
end LogicUnity.CrossRepo.DotJointPinsAccumulationOuterMarked
