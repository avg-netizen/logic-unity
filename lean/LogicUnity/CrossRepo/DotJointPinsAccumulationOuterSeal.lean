import LogicUnity.CrossRepo.DotJointPinsAccumulationOuterMarked

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationOuterSeal
open JointPinsClosure DotJointPinsAccumulationRoof DotJointPinsAccumulationOuterStops DotJointPinsAccumulationOuterMarked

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


section MarkedDrop

variable (e : E n x y) (V : y n < δ) (s : i < n) (g : d ≤ x i) (X : x i ≤ c)
  (m : x i < y i) (C' : c < y n) (Md : Marked (Response n x y E E) (y n) d d)

include hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md

theorem outer_rising_above (F : Finset Ω) (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      d < f d ∧ f d < x i ∧ Reach (f d) (x i) ∧ f (y i) = x i ∧
      f c ≤ c ∧ (ChainActive (o) d (f d) → f c = c) := by
  classical
  obtain ⟨A, H, T⟩ := pin_interval_above_test hreg U (G₀.parent.lt.le.trans G₀.longer.le) D.bound (D.interval_above hreg U ha M) (sealed_roof_least_fixed hreg U (G₀.parent.lt.le.trans G₀.longer.le) Hol G₀.longer.le D Rows)
  have dc := D.low.trans_le (reach_le D.reach)
  have N : ¬FixThrough d n x y := fun z => m.ne (outer_fixed_above hreg U J PB G₀ Hol ha M D Early Rows e C' z s X)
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
    G', B, Z, R, I, K, fun h => le_antisymm K (T (fun _ b => by simp [G, b]) Q h (image_base_above_horizon (hreg := hreg) PB G₀ (outer_drop_above_horizon hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md) B R))⟩

theorem outer_no_stop_above : ¬ChainStop d d (x i) (y n) := by
  rintro ⟨A, H, T⟩
  obtain ⟨_, _, P, L, _, R, _⟩ := outer_rising_above hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md A H
  exact L.not_ge (T (Finset.Subset.refl _) P R)

theorem outer_input_above : w ≤ y i := by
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
    obtain ⟨f, _, P, _, _, _, Y, Z, _⟩ := outer_rising_above hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md G (by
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

theorem outer_inactive_above : ¬AnyMotion (o) d (x i) := by
  classical
  intro A
  exact m.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 e s (U.limit.1.trans_le g) X (by
    intro F L
    let G := insert q (insert (y i) F)
    have yc := e.shape.right _ _ s le_rfl
    obtain ⟨f, _, P, B, _, R, Y, _, H⟩ := outer_rising_above hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md G (by
      intro z b
      simp only [G, Finset.mem_insert] at b
      rcases b with rfl | rfl | b
      exacts [U.limit.1.trans ((g.trans_lt m).trans yc), yc, (L _ b).trans_lt C'])
    have P' : PosCopy (x n) q G f :=
      ⟨P.mono, fun _ b h => P.fix _ b (h.trans U.limit.1), P.bound, P.keep⟩
    exact ⟨f, P'.restrict (Finset.subset_insert _ _),
      P.fix _ (by simp [G]) U.limit.1, Y, H (ChainActive.before hreg (.inr A) R B.le)⟩))

theorem outer_output_above : x i < w := by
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
    obtain ⟨u, _, E, B', _, S', I, Z'', H'⟩ := outer_rising_above hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md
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

theorem outer_above_from : a < x i := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have L := outer_input_above hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md
  have N := outer_inactive_above hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md
  by_contra! B
  have h := B.lt_of_ne fun e => N (e.symm ▸ M)
  rcases le_or_gt (y i) c with H | H
  · obtain ⟨z, Z, P⟩ := D.origins _ h
    have A := D.ancestor P
    have Y := P.lt.trans (D.pinLt.trans_le L)
    have R : Reach z (y i) := Reach.lower A.1 Y.le H
    have rz : r₀ ≤ z := PB.source_above (G₀.longer.trans ha).le P.low P.reach
    have Q := Rows z rz P.lt (no_step_of_reach R Y) (P.above hreg M)
    rcases Q e V s Y.le (H.trans D.bound) R Md with G | W
    · exact m.ne (G.2 _ s.le Z.le)
    have E' := H.eq_or_lt.resolve_right fun u => W.step.2 u C'
    exact D.end_inactive hreg U (E' ▸ W.active)
  obtain ⟨r, K⟩ := exists_covBy_of_noMaxOrder c
  have R := (le_of_not_gt (K.2 H)).trans_lt (e.shape.right _ _ s le_rfl)
  exact outer_no_stop_above hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md
    (outer_stop_all hreg U J PB G₀ Hol ha M D Early Rows g X K.lt R)

theorem outer_inside_from (F : Finset Ω) (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      a < f d ∧ f d < x i ∧ Reach (f d) (x i) ∧ f (y i) = x i ∧
      Reach (f d) (f c) ∧ f c < w ∧ ¬AnyMotion (o) d (f d) := by
  classical
  have B := outer_above_from hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md
  have T := outer_output_above hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md
  have W := outer_input_above hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md
  have ac := reach_le D.reach
  let G := {d, a, w, k, c, y i} ∪ F
  have I : F ⊆ G := Finset.subset_union_right
  have dG : d ∈ G := by simp [G]
  have aG : a ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have cG : c ∈ G := by simp [G]
  obtain ⟨f, P, Q, df, fx, R, Y, _, A⟩ := outer_rising_above hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md G (by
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

theorem outer_inner_failure_from :
    ∃ p b l, InnerFailure (o) d a p b (x i) l w := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have B := outer_above_from hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md
  have W := outer_output_above hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md
  have N := outer_inactive_above hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md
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
    obtain ⟨f, _, P, af, fx, Z, _, _, _, Q⟩ := outer_inside_from hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md G (by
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


include hreg U J PB G₀ Hol ha M D Early Rows in
theorem outer_marked_fixed_above
    (e : E n x y) (V : y n < δ) (C' : c < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (s : i < n) (g : d ≤ x i) (X : x i ≤ c) : x i = y i := by
  have Ra := G₀.longer.trans ha
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  obtain ⟨p, b, l, F⟩ := outer_inner_failure_from hreg U J PB G₀ Hol ha M D Early Rows e V s g X m C' Md
  obtain ⟨n', i', x', y', H, L⟩ := F.move_from hreg U PB Ra D Rows
  exact (D.immediate_from hreg U Ra Rows).no_move hreg U PB J D.bound (.inr F.active) F.parent
    (Ra.le.trans (F.above.trans F.parent.lt.le)) H
    (L.trans_lt (F.below.trans (D.first.lt.trans D.second.lt)))

include hreg U J PB G₀ Hol ha M D Early Rows in
theorem outer_protected_through : ProtectedThrough d c t δ :=
  ⟨D.low.le.trans (reach_le D.reach),
    D.strict hreg U M,
    outer_prefix_level hreg U G₀ Hol ha M D Rows,
    fun {_ _} => D.test.isolates D.low D.reach,
    fun {_ _ _} => outer_stop_all hreg U J PB G₀ Hol ha M D Early Rows,
    fun {_ _ _ _} => outer_marked_fixed_above hreg U J PB G₀ Hol ha M D Early Rows⟩

#print axioms outer_rising_above
#print axioms outer_marked_fixed_above
#print axioms outer_protected_through
end LogicUnity.CrossRepo.DotJointPinsAccumulationOuterSeal
