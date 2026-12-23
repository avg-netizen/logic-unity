import LogicUnity.CrossRepo.DotJointPinsAccumulationHorizonRows

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationHorizonEdge
open JointPinsClosure DotJointPinsAccumulationInner DotJointPinsAccumulationInnerMin DotJointPinsAccumulationInnerStops DotJointPinsAccumulationGlue DotJointPinsAccumulationInnerAtHorizon DotJointPinsAccumulationHorizonRows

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


section InnerEdgeHelpers
variable (U : QuietObstruction q d t δ) (PB : ThinProtectedBelow (botElem hreg) d r₀ t δ)
  (Ra : r₀ < a) (D : InnerSeal d r₀ a w k c t)
  (Rows : RowsFrom (botElem hreg) d r₀ a t δ)
include hreg U Ra D Rows in
theorem InnerSeal.edge_agree_inside_from (Rp : r₀ ≤ p) (Mp : AnyMotion (o) d p)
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
theorem InnerSeal.edge_inside_mark_from (Rp : r₀ ≤ p) (Mp : AnyMotion (o) d p)
    (e : E n x y) (V : y n < c) (s : i < n)
    (R : Reach p (y i)) (N : ¬AnyMotion (o) d (y i)) :
    Marked (Response n x y E E) (y n) p p := by
  have Y := V.le.trans D.bound
  have T := (e.shape.right _ _ s le_rfl).le.trans Y
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra h
    exact N ⟨_, (QuietObstruction.exceptional hreg U e (Y.trans_lt U.base.bound) s
      (Mp.choose_spec.1.le.trans (reach_le R)) T h).motion⟩
  exact (D.immediate hreg U Rows).mark hreg U PB Rp Mp e V Y s R
    (le_of_not_gt fun h => h.not_ge ((reach_le R).trans_eq
      (InnerSeal.edge_agree_inside_from hreg U Ra D Rows Rp Mp e V s R N _ s.le h.le).symm)) Md (.inl N)

include hreg U PB Ra D Rows in
theorem InnerSeal.edge_inside_row_from (Rp : r₀ ≤ p) (Mp : AnyMotion (o) d p)
    (e : E n x y) (V : y n < c) (s : i < n)
    (R : Reach p (y i)) (N : ¬AnyMotion (o) d (y i)) :
    SourceMark d p n x y ∧ ∀ m ≤ n, x m ≤ p → x m = y m :=
  ⟨⟨InnerSeal.edge_inside_mark_from hreg U PB Ra D Rows Rp Mp e V s R N, fun _ P =>
    InnerSeal.edge_inside_mark_from hreg U PB Ra D Rows (PB.source_above Rp P.low P.reach)
      (P.above hreg Mp) e V s (reach_trans P.reach R) N⟩,
    InnerSeal.edge_agree_inside_from hreg U Ra D Rows Rp Mp e V s R N⟩

include hreg U PB Ra D Rows in
theorem InnerFailure.edge_move_from (H : InnerFailure (o) d a p b v l w) :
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
  obtain ⟨Pm, Eq⟩ := InnerSeal.edge_inside_row_from hreg U PB Ra D Rows (Ra.le.trans H.above) H.active e (B.trans_lt lc) s Rt Z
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


end InnerEdgeHelpers

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (PB : ThinProtectedBelow (botElem hreg) d r₀ t δ)
  (G₀ : SourceGeometry (botElem hreg) d d r₀ t δ c)
  (Hol : PrefixLevel d c) (M : AnyMotion (botElem hreg) d a)
  (D : InnerSeal d r₀ a w k c t)
  (Rows : RowsFrom (botElem hreg) d r₀ a t δ)
  (Orig : ∀ z < a, ∃ b, z < b ∧ PinnedFrom d b a)
section MarkedDrop

variable (e : E n x y) (V : y n < δ) (s : i < n) (g : d ≤ x i) (X : x i ≤ c)
  (m : x i < y i) (Kroof : c ⋖ y n) (rx : r₀ ≤ x i) (Md : Marked (Response n x y E E) (y n) d d)

include hreg U PB G₀ Hol M D Rows e V s g X m Kroof rx Md

theorem edge_rising_above (F : Finset Ω) (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      d < f d ∧ f d < x i ∧ Reach (f d) (x i) ∧ f (y i) = x i ∧
      f c ≤ c ∧ (ChainActive (o) d (f d) → f c = c) := by
  classical
  
  obtain ⟨A, H, T⟩ := inner_pin_roof_test hreg U PB.low.le D.bound (D.interval hreg U M) (first_inner_roof_min hreg U PB.low.le D.after D.reach D.bound Rows)
  have dc := D.low.trans_le (reach_le D.reach)
  have N : ¬FixThrough d n x y := fun z => m.ne (horizon_fixed_through_marked hreg U PB G₀ Hol M D e V Kroof.lt s rx X Md z)
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans g) (X.trans D.bound)
  let G := {d, r₀, c} ∪ (A ∪ F)
  obtain ⟨f, P, Q, B, Z, R, I⟩ := rising_replies hreg U e V s (g.trans_lt m) Y Md N G (by
    intro z b
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
    rcases b with (rfl | rfl | rfl) | b | b
    exacts [dc.trans Kroof.lt, G₀.longer.trans Kroof.lt, Kroof.lt, (H _ b).trans_lt Kroof.lt, L _ b])
  have W : Reach (f d) (f c) := Q.keep _ _ _ ((U.limit.reach hreg U.lt.le).2.lower dc.le D.bound)
    (fun _ _ => ⟨by simp [G], by simp [G]⟩)
  have rf := PB.source_above rx B R
  have K := G₀.top.2 (reach_trans ((show Reach r₀ c from G₀.top.1).lower rf (Z.le.trans X)) W)
  have fr := rf.trans (Q.mono _ (by simp [G]) _ (by simp [G]) PB.low).le
  have F' : F ⊆ G := fun _ b => by simp [G, b]
  have G' := Q.restrict F'
  exact ⟨f, ⟨G'.mono, fun _ b => P.fix _ (F' b), fun _ h b => P.pin _ h (F' b), G'.bound, G'.keep⟩,
    G', B, Z, R, I, K, fun h => le_antisymm K (T (fun _ b => by simp [G, b]) Q h fr)⟩

theorem edge_input_above : w ≤ y i := by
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
    obtain ⟨f, _, P, _, _, _, Y, Z, _⟩ := edge_rising_above hreg U PB G₀ Hol M D Rows e V s g X m Kroof rx Md G (by
      intro z b
      simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
      rcases b with (rfl | rfl) | b
      exacts [Kroof.lt, qx.trans (X.trans_lt Kroof.lt), (low _ b).trans Kroof.lt])
    have T := P.restrict I
    refine ⟨f, T.mono, fun _ b h => T.fix _ b (h.trans U.limit.1), ?_,
      fun _ b => (P.mono _ (I b) _ cG (low _ b)).trans_le Z, T.keep⟩
    intro j h b
    interval_cases j
    exacts [P.fix q (by simp [G]) U.limit.1, Y, (lt_irrefl c (low _ b)).elim]
  exact quiet_pair_low (inner_quiet hreg U M D) D.first D.second L qx.le h

theorem edge_inactive_above : ¬AnyMotion (o) d (x i) := by
  classical
  intro A
  exact m.ne (inner_hold hreg D (inner_quiet hreg U M D) U.limit.1 e s (U.limit.1.trans_le g) X (by
    intro F L
    let G := insert q (insert (y i) F)
    have yc := e.shape.right _ _ s le_rfl
    obtain ⟨f, _, P, B, _, R, Y, _, H⟩ := edge_rising_above hreg U PB G₀ Hol M D Rows e V s g X m Kroof rx Md G (by
      intro z b
      simp only [G, Finset.mem_insert] at b
      rcases b with rfl | rfl | b
      exacts [U.limit.1.trans ((g.trans_lt m).trans yc), yc, (L _ b).trans_lt Kroof.lt])
    have P' : PosCopy (x n) q G f :=
      ⟨P.mono, fun _ b h => P.fix _ b (h.trans U.limit.1), P.bound, P.keep⟩
    exact ⟨f, P'.restrict (Finset.subset_insert _ _),
      P.fix _ (by simp [G]) U.limit.1, Y, H (ChainActive.before hreg (.inr A) R B.le)⟩))

theorem edge_output_above : x i < w := by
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
    obtain ⟨u, _, E, B', _, S', I, Z'', H'⟩ := edge_rising_above hreg U PB G₀ Hol M D Rows e V s g X m Kroof rx Md
      (G ∪ F) (by
        intro z b
        rcases Finset.mem_union.mp b with b | b
        · simp only [G, Finset.mem_insert, Finset.mem_singleton] at b
          rcases b with rfl | rfl | rfl | rfl
          exacts [dc.trans Kroof.lt, wc.trans Kroof.lt, D.second.lt.trans Kroof.lt, Kroof.lt]
        exact L _ b)
    have P' := E.restrict (show G ⊆ G ∪ F from Finset.subset_union_left)
    have U' := D.first.le_of_lt ((P'.mono _ wG _ kG D.first.lt).trans_le
      (D.second.le_of_lt ((P'.mono _ kG _ cG D.second.lt).trans_le Z'')))
    exact ⟨u, E.restrict Finset.subset_union_right, I, H' (ChainActive.before hreg (.inr Q) (S'.lower
      ((P'.mono _ dG _ wG (D.low.trans D.pinLt)).le.trans U') h) B'.le)⟩
  exact m.ne (inner_hold hreg D (inner_quiet hreg U M D) U.limit.1 e s (U.limit.1.trans_le g) X (by
    intro F L
    obtain ⟨u, P, I, W⟩ := K (insert q (insert (y i) F)) (by
      intro z b
      simp only [Finset.mem_insert] at b
      rcases b with rfl | rfl | b
      exacts [U.limit.1.trans (dc.trans Kroof.lt), e.shape.right _ _ s le_rfl, (L _ b).trans_lt Kroof.lt])
    have Q' := P.restrict (show insert (y i) F ⊆ _ from Finset.subset_insert _ _)
    exact ⟨u, ⟨Q'.mono, fun _ b H => Q'.fix _ b (H.trans U.limit.1), Q'.bound, Q'.keep⟩,
      P.fix _ (by simp) U.limit.1, I, W⟩))

include Orig in
theorem edge_above_from : a < x i := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have L := edge_input_above hreg U PB G₀ Hol M D Rows e V s g X m Kroof rx Md
  have N := edge_inactive_above hreg U PB G₀ Hol M D Rows e V s g X m Kroof rx Md
  by_contra! B
  have h := B.lt_of_ne fun e => N (e.symm ▸ M)
  have H := Kroof.le_of_lt (e.shape.right _ _ s le_rfl)
  obtain ⟨z, Z, P⟩ := Orig _ h
  have A := reach_trans P.reach D.reach
  have Y := P.lt.trans (D.pinLt.trans_le L)
  have R : Reach z (y i) := Reach.lower A Y.le H
  have rz : r₀ ≤ z := PB.source_above D.after.le P.low P.reach
  have Q := Rows z rz P.lt (no_step_of_reach R Y) (P.above hreg M)
  rcases Q e V s Y.le (H.trans D.bound) R Md with G | W
  · exact m.ne (G.2 _ s.le Z.le)
  have E' := H.eq_or_lt.resolve_right fun u => W.step.2 u Kroof.lt
  have A' : AnyMotion (o) d c := E' ▸ W.active
  have QQ := U.quiet_at hreg A'.choose_spec D.bound
  have HH := U.limit.1.trans D.low
  have NN := D.longPin.motion ((botElem_le hreg _).trans_lt HH) D.pinLt
  exact D.pinLt.ne (QQ _ _ _ NN.2 rfl 1 (by decide) HH.le)

include Orig in
theorem edge_inside_from (F : Finset Ω) (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      a < f d ∧ f d < x i ∧ Reach (f d) (x i) ∧ f (y i) = x i ∧
      Reach (f d) (f c) ∧ f c < w ∧ ¬AnyMotion (o) d (f d) := by
  classical
  have B := edge_above_from hreg U PB G₀ Hol M D Rows Orig e V s g X m Kroof rx Md
  have T := edge_output_above hreg U PB G₀ Hol M D Rows e V s g X m Kroof rx Md
  have W := edge_input_above hreg U PB G₀ Hol M D Rows e V s g X m Kroof rx Md
  have ac := reach_le D.reach
  let G := {d, a, w, k, c, y i} ∪ F
  have I : F ⊆ G := Finset.subset_union_right
  have dG : d ∈ G := by simp [G]
  have aG : a ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have cG : c ∈ G := by simp [G]
  obtain ⟨f, P, Q, df, fx, R, Y, _, A⟩ := edge_rising_above hreg U PB G₀ Hol M D Rows e V s g X m Kroof rx Md G (by
    intro z b
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
    rcases b with (rfl | rfl | rfl | rfl | rfl | rfl) | b
    exacts [D.low.trans (ac.trans_lt Kroof.lt), ac.trans_lt Kroof.lt, D.first.lt.trans (D.second.lt.trans Kroof.lt),
      D.second.lt.trans Kroof.lt, Kroof.lt, e.shape.right _ _ s le_rfl, L _ b])
  have N : ¬ChainActive (o) d (f d) := by
    intro H
    have qa := U.limit.1.trans (df.trans (Q.mono _ dG _ aG D.low))
    have J' := (inner_fixed_pair hreg D (inner_quiet hreg U M D) Q aG wG (by simp [G]) cG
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

include Orig in
theorem edge_inner_failure_from :
    ∃ p b l, InnerFailure (o) d a p b (x i) l w := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have B := edge_above_from hreg U PB G₀ Hol M D Rows Orig e V s g X m Kroof rx Md
  have W := edge_output_above hreg U PB G₀ Hol M D Rows e V s g X m Kroof rx Md
  have N := edge_inactive_above hreg U PB G₀ Hol M D Rows e V s g X m Kroof rx Md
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
    D.cap PB.low.le ((D.after.trans_le L).trans pb) (bx.trans X) h)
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
    have wy := D.first.lt.trans (D.second.lt.trans Kroof.lt)
    let G := {d, b, l, r} ∪ T
    have dG : d ∈ G := by simp [G]
    have bG : b ∈ G := by simp [G]
    have rG : r ∈ G := by simp [G]
    obtain ⟨f, _, P, af, fx, Z, _, _, _, Q⟩ := edge_inside_from hreg U PB G₀ Hol M D Rows Orig e V s g X m Kroof rx Md G (by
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



include hreg U J PB G₀ Hol M D Rows Orig in
theorem horizon_marked_at_successor
    (e : E n x y) (V : y n < δ) (Kroof : c ⋖ y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (s : i < n) (rx : r₀ ≤ x i) (X : x i ≤ c) : x i = y i := by
  have g := PB.low.le.trans rx
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  obtain ⟨p, b, l, F⟩ := edge_inner_failure_from hreg U PB G₀ Hol M D Rows Orig e V s g X m Kroof rx Md
  obtain ⟨n', i', x', y', H, L⟩ := InnerFailure.edge_move_from hreg U PB D.after D Rows F
  exact (D.immediate hreg U Rows).no_move hreg U PB J D.bound (.inr F.active) F.parent
    (D.after.le.trans (F.above.trans F.parent.lt.le)) H
    (L.trans_lt (F.below.trans (D.first.lt.trans D.second.lt)))

#print axioms horizon_marked_at_successor
end LogicUnity.CrossRepo.DotJointPinsAccumulationHorizonEdge
