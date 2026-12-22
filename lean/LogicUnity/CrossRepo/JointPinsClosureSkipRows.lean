import LogicUnity.CrossRepo.JointPinsClosureSkipClose

/-!
# MovingWindowFrom, accumulating-limit geometry, and SourceRowsBefore interior extraction

This file lifts the window / frontier / interior-roof machinery past an
arbitrary open-interval protection boundary `ProtectedBelow (o) d r₀ t δ`:
- `MovingWindowFrom` and `pass_without_actual_move_from` operate solely on `[r₀, j)`.
- `ProtectedBelow.at_limit_geometry`: at every nonstep protected boundary `r₀ < t`,
  `ReachParent d r₀` holds and `MovingWindowFrom` + `skip_no_actual_move` yield
  `SourceGeometry (o) d d r₀ t δ l` (`r₀ < l ≤ t`) together with `∀ z > l, ¬Age d r₀ z`.
- `unpassed_path_requires_interior_from`: on any unpassed path, past any
  `ProtectedBelow (o) d r₀ t δ`, there is a first interior obstruction
  `InteriorE d a t δ` with `r₀ < a < t`, `EarlierSourceGeometryFrom (o) d r₀ a t δ`,
  and `RowsFrom (o) d r₀ a t δ`.
- `skip_interior_roof_exact`: the roof-exactness theorem lifted to
  `SourceRowsBefore (o) d a t δ` (supplied automatically by `ProtectedBelow.rows_before`).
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
open DotJointPinsReachLimitNonstepFrontier DotJointPinsReachLimitNonstepOuterMotion
open DotJointPinsReachLimitRowsOnlyOuterMotion

/-! ### MovingWindowFrom past ProtectedBelow -/

structure MovingControlsFrom (z d r₀ p j t κ : Ω) : Prop where
  rows : RowsFrom z d r₀ j t κ
  noMove : ∀ ⦃n i x y⦄, ¬ActualMove z d p j t κ n i x y

structure MovingWindowFrom (z d r₀ p j t κ : Ω) : Prop where
  active : ChainActive z d p
  parent : ReachParent p j
  above : r₀ ≤ j
  bound : j ≤ t
  earlier : EarlierSourceGeometryFrom z d r₀ j t κ
  controls : MovingControlsFrom z d r₀ p j t κ

section Window

variable (D : MovingWindowFrom (botElem hreg) d r₀ p j t κ)
  (U : QuietObstruction q d t δ) (PB : ProtectedBelow (botElem hreg) d r₀ t δ) (Cap : κ ≤ δ)

include hreg D

include U PB Cap in
theorem skip_window_parent_row : SourceRow (o) d p t κ := by
  rcases PB.parent_above D.above D.active D.parent with rfl | rp
  · exact fun {_ _ _ _} E V => SourceRow.base U E (V.trans_le Cap)
  · have Mp := D.active.resolve_left (PB.low.trans_le rp).ne'
    exact D.controls.rows _ rp D.parent.lt (no_step_of_reach D.parent.reach D.parent.lt) Mp

theorem skip_window_fixed_or_escape
    {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (V : y n < κ) (H : j ≤ y n) (N : j < y n ∨ ¬Step j) (s : i < n)
    (b : p ≤ x i) (k : x i < j) (R : Reach p (y i)) (Y : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d) (L₀ : SourceMark d p n x y) :
    x i = y i ∨ SourceEscape (o) d j n x y i := by
  classical
  by_cases Eq : x i = y i
  · exact .inl Eq
  by_cases Escape : SourceEscape (o) d j n x y i
  · exact .inr Escape
  exact (D.controls.noMove ⟨e, V, H, N, s, b, k, (e.shape.le _ s.le).lt_of_ne Eq, R, Y, M, L₀, Escape⟩).elim

theorem skip_window_agree_or_escape
    {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (V : y n < κ) (s : i < n) (R : Reach j (y i)) (Y : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (L : SourceMark d p n x y) (F : ∀ m ≤ n, x m ≤ p → x m = y m) :
    (SourceMark d j n x y ∧ ∀ m ≤ n, x m ≤ j → x m = y m) ∨
    SourceEscape (o) d j n x y i := by
  classical
  by_cases N : SourceEscape (o) d j n x y i
  · exact .inr N
  have b := (reach_le R).trans_lt (e.shape.right _ _ s le_rfl)
  have K (m) (r : m ≤ i) (w : x m < j) : x m = y m := by
    have h := r.trans s.le
    rcases le_or_gt (x m) p with a | a
    · exact F _ h a
    have y' := r.eq_or_lt.elim (fun z => (congrArg y z).le)
      (fun z => (e.shape.right _ _ z s.le).le)
    have Row := skip_window_fixed_or_escape hreg D e V b.le (.inl b) (r.trans_lt s) a.le w
      ((reach_trans D.parent.reach R).lower (a.le.trans (e.shape.le _ h)) y') (y'.trans Y) M L
    refine Row.resolve_right fun X => ?_
    rcases r.eq_or_lt with rfl | rr
    · exact N X
    exact X.step.2 (e.shape.right _ _ rr s.le) (e.shape.right _ _ s le_rfl)
  have Ua := le_of_not_gt fun h => h.not_ge ((reach_le R).trans_eq (K _ le_rfl h).symm)
  have Mk := D.parent.mark e s Ua R L.here
  refine .inl ⟨L.extend hreg D.parent Mk, ?_⟩
  intro m r a
  rcases a.eq_or_lt with e' | a
  · exact marked_finite e Mk r (e'.symm ▸ FiniteLayer.base _)
  exact K _ (le_of_not_gt fun h => a.not_ge (Ua.trans (e.shape.left _ _ h r).le)) a

include U PB Cap in
theorem skip_window_row : SourceRow (o) d j t κ := by
  intro n x y i e V s g v R M
  rcases skip_window_parent_row hreg D U PB Cap e V s (D.parent.lt.le.trans g) v
      (reach_trans D.parent.reach R) M with ⟨L, Q⟩ | X
  · exact skip_window_agree_or_escape hreg D e V s R v M L Q
  obtain ⟨a, h, T, N⟩ := X.unmarked
  exact Or.inr ⟨X.step, X.active, a, h.trans D.parent.lt.le, T, N⟩

include U PB Cap in
theorem skip_window_flat (Jκ : j < κ) (N : ¬Step j) : FlatRoof p j := by
  intro n x y e X H i s g
  have V := H.trans_lt Jκ
  have h := ((e.shape.right _ _ s le_rfl).trans_eq H).le
  have v := h.trans D.bound
  have M : Marked (Response n x y E E) (y n) d d := by
    by_contra W
    have Y := QuietObstruction.exceptional hreg U e (V.trans_le Cap) s (D.active.low.trans g) v W
    exact N ⟨_, H ▸ U.immediate hreg Y.motion⟩
  obtain ⟨L, Q⟩ := (skip_window_parent_row hreg D U PB Cap e V s g v
      (D.parent.reach.lower g h) M).resolve_right fun Y => N ⟨_, H ▸ Y.step⟩
  intro m r
  rcases r.eq_or_lt with rfl | r
  · exact X.trans H.symm
  rcases le_or_gt (x m) p with z | z
  · exact Q _ r.le z
  have w := (e.shape.right _ _ r le_rfl).trans_eq H
  exact (skip_window_fixed_or_escape hreg D e V H.ge (.inr N) r z.le ((e.shape.le _ r.le).trans_lt w)
    (D.parent.reach.lower (z.le.trans (e.shape.le _ r.le)) w.le) (w.le.trans D.bound) M L).resolve_right
    (fun Escape => N ⟨_, H ▸ Escape.step⟩)

include U PB Cap in
theorem skip_window_geometry (Jκ : j < κ) (N : ¬Step j) :
    ∃ l, SourceGeometry (o) d p j t κ l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have L := skip_window_flat hreg D U PB Cap Jκ N
  have W := L.recurrent_of_limit D.parent.lt D.parent.reach N
  have V := U.limit.1.trans_le (D.active.low.trans D.parent.lt.le)
  have Z (z) (R : Reach j z) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 V.le D.bound) R)
  obtain ⟨l, R⟩ := bounded_reach_top Z
  obtain ⟨k, H⟩ := exists_covBy_of_noMaxOrder j
  have b := R.2 ((next_iff H).mpr W)
  have B' := Z _ R.1
  have Y := skip_window_row hreg D U PB Cap
  exact ⟨l, D.parent, N, Y, L, H.lt.trans_le b, R, B'⟩

end Window

theorem skip_window_high (U : QuietObstruction q d t δ) (PB : ProtectedBelow (o) d r₀ t δ)
    (D : MovingWindowFrom (o) d r₀ p j t δ) (R : Reach p t)
    {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (h : t < x n) (v : y n < δ) (s : i < n)
    (g : q < x i) (m : x i < y i) (b : y i ≤ t) : j ≤ x i := by
  have X := D.active.quiet hreg U (reach_le R)
  have H := U.minimal.above_quiet hreg U.base e h v s g m b X R
  have Y := (U.minimal.local_lower hreg U.base e h v s g m b).1
  have W := h.trans_le (e.shape.le _ le_rfl)
  have A := D.active.low.trans H.le
  have L := ((U.limit.reach hreg U.lt.le).2.lower A (m.le.trans b))
  have M := (row_system hreg e s ((botElem_le hreg _).trans_lt U.limit.1) L).interior
    hreg (U.limit.rigid hreg U.lt U.base.bound) Y W
  obtain ⟨P, _⟩ := (skip_window_parent_row hreg D U PB le_rfl e v s (H.trans m).le b
    (R.lower (H.trans m).le b) M).resolve_right (by
      intro X
      have E := b.eq_or_lt.resolve_right fun r => X.step.2 r W
      exact Y.ne E)
  have Z := D.bound.trans_lt W
  refine le_of_not_gt fun K => m.ne ((skip_window_fixed_or_escape hreg D e v Z.le (.inl Z)
    s H.le K (R.lower (H.trans m).le b) b M P).resolve_right ?_)
  intro Escape
  have E := b.eq_or_lt.resolve_right fun r => Escape.step.2 r W
  exact Y.ne E

theorem pass_without_actual_move_from (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (J : LeastObstructionBound δ)
    (D : PathBlock (o) d a t) (A : ReachParent a w) (R : Reach w t) (Rw : r₀ ≤ w)
    (E : EarlierSourceGeometryFrom (o) d r₀ w t δ) (K : MovingControlsFrom (o) d r₀ a w t δ) :
    PathStep (o) q d a w t δ := by
  have M : ChainActive (o) d a := D.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (D.last.moves g))
  have B : MovingWindowFrom (o) d r₀ a w t δ := ⟨M, A, Rw, reach_le R, E, K⟩
  obtain ⟨_, _, _, _, e, h, v, s, g, m, b⟩ := QuietObstruction.high_witness U
  have L := (skip_window_high hreg U PB B D.last.reaches e h v s (U.limit.1.trans g) m b).trans_lt (m.trans_le b)
  have F : ¬AnyMotion (o) d w := fun X => A.lt.not_ge (D.last.greatest _ R X)
  obtain ⟨_, T⟩ := skip_window_geometry hreg B U PB le_rfl ((reach_le R).trans_lt U.base.bound) (no_step_of_reach R L)
  have H := T.flat.quiet hreg A.reach (M.quiet hreg U (reach_le D.last.reaches))
  have Y := T.row.ordinary hreg F (M.low.trans_lt A.lt)
  exact ⟨D, A.lt, A.gap, Y.full hreg U J (M.low.trans_lt A.lt) F L R, H⟩

/-- At any nonstep protected boundary `r₀`, the base `d` is its immediate reach
parent and `r₀` unconditionally enjoys full `SourceGeometry` and no age above its
greatest reach `l`. -/
theorem ProtectedBelow.at_limit_geometry (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (PB : ProtectedBelow (o) d r₀ t δ) (N : ¬Step r₀) :
    ∃ l, SourceGeometry (o) d d r₀ t δ l ∧ ∀ z, l < z → ¬Age d r₀ z := by
  have A := PB.parent_base hreg U
  have E0 : EarlierSourceGeometryFrom (o) d r₀ r₀ t δ := fun _ h g => (h.not_gt g).elim
  have R0 : RowsFrom (o) d r₀ r₀ t δ := fun _ h g => (h.not_gt g).elim
  have W : MovingWindowFrom (o) d r₀ d r₀ t δ :=
    ⟨.inl rfl, A, le_rfl, PB.bound, E0, R0,
      fun {_ _ _ _} H => skip_no_actual_move hreg U PB le_rfl A (.inl rfl) le_rfl PB.bound J E0 R0 H⟩
  obtain ⟨l, G⟩ := skip_window_geometry hreg W U PB le_rfl (PB.bound.trans_lt U.base.bound) N
  refine ⟨l, G, fun z lz AgeH => ?_⟩
  exact skip_parent_child_no_age hreg U (.inl rfl) G (G.bound.trans_lt U.base.bound)
    (PB.rows_before R0 le_rfl le_rfl) (fun _ dv vr => PB.level dv.le vr) lz AgeH

/-! ### SourceRowsBefore frontier and interior-roof extraction -/

theorem skip_compress_from_rows
    (U : QuietObstruction q d t δ) (Pin : PinnedFrom d b j)
    (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (AJ : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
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
  have dj := Pin.low.trans Pin.lt
  let H := insert j (F.filter (· < w))
  have NE := Finset.insert_nonempty j (F.filter (· < w))
  let z := H.max' NE
  have jz : j ≤ z := H.le_max' _ (Finset.mem_insert_self _ _)
  have zw : z < w := (Finset.mem_insert.mp (H.max'_mem NE)).elim
    (fun e => e.trans_lt h) (fun g => (Finset.mem_filter.mp g).2)
  have bjw := Pin.lt.trans h
  have Bact := Pin.above hreg Act
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder b
  have kj : k < j :=
    (le_of_not_gt (K.2 Pin.lt)).lt_of_ne fun a => Q.no_step ⟨_, a ▸ K⟩
  obtain ⟨c, Cc⟩ := exists_covBy_of_noMaxOrder (y i)
  have Rby := reach_trans Pin.reach R
  have Rbw := Rby.lower bjw.le W
  have bRow := AJ Pin.lt Bact Pin.reach
  have SBb : SourceRowsBefore (o) d b t δ :=
    fun _ g A' R' => AJ (g.trans Pin.lt) A' (reach_trans R' Pin.reach)
  obtain ⟨Pack⟩ := (repair_from_reaching_sources hreg U Bact K (kj.le.trans (reach_le R)) Rby B
    ((e.shape.right _ _ s le_rfl).trans V) bRow SBb).standard (c := c) F (fun _ m => (L _ m).trans W)
  have PackW (a) (m : a ∈ Pack.test) : a ≤ w :=
    (Pack.test_range _ m).elim (L _) (fun H => H.trans (kj.trans h).le)
  obtain ⟨r, B0, nz, p, Lr, ETest, EL, EM⟩ := QuietObstruction.earlier_test hreg U e V s
    ((dj.trans h).le.trans W) B Pack.test
  have AncMark : SourceMark d b n x y :=
    ⟨Marks _ Pin, fun a A => Marks _ (pinned_trans hreg A Pin)⟩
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
  obtain ⟨BI, BIL, BIT⟩ := Marks _ Pin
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
  have fbK := (P.mono _ (CA bC) _ (CA zC) (Pin.lt.trans_le jz)).trans fz
  have Pos : PosCopy (x n) (x 0) C f := ⟨fun _ m _ n => P.mono _ (CA m) _ (CA n),
    fun _ m => P.fix _ (CA m), fun _ m => P.bound _ (CA m),
    fun _ _ _ e m => P.keep _ _ _ e (fun _ i => ⟨CA (m _ i).1, CA (m _ i).2⟩)⟩
  have CR (a) (m : a ∈ C) (ad : a < d) : a ≤ r := by
    simp only [C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [botElem_le hreg _, le_rfl, (lt_irrefl _ ad).elim, (Pin.low.not_gt ad).elim,
      ((Pin.low.trans K.lt).not_gt ad).elim, ((dj.trans_le jz).not_gt ad).elim,
      ((dj.trans h).not_gt ad).elim, Lr _ m ad]
  have Norm := normalize_before_later_origin hreg U dj AJ Act Pos oC dC R B
    (fun _ m => (Cw _ m).trans W) (fun _ m => (fW _ m).trans (e.shape.le _ s.le))
    B0 nz p rC CR fr wC h.le fd fK fw
  let f' := restoreThrough d f
  have Fd : f' d = d := if_pos le_rfl
  have same (a) (m : d < a) : f' a = f a := if_neg m.not_ge
  have fb0 := fb.trans_eq (same _ Pin.low).symm
  have fB' := (same _ Pin.low).trans_lt fbK
  have Fbv : Reach (f b) (f w) := Pos.keep _ _ _ Rbw (fun _ _ => ⟨bC, wC⟩)
  have jb' := Fbv.lower fbK.le fw
  have jr' : Reach (f' b) j := (same _ Pin.low).symm ▸ jb'
  have RowB : SourceRow (o) d (f' b) t δ := AJ fB'
    ((ChainActive.before hreg (.inr Act) jr' (Pin.low.le.trans fb0)).resolve_left
      (Pin.low.trans_le fb0).ne') jr'
  have Rise (S : b < f' b) : PinnedFrom d b (f' b) := Pin.trim hreg S jr'
  have fCL (a) (m : a ∈ C) : f' a ≤ y i := by
    unfold f' restoreThrough
    split
    exacts [(Cw _ m).trans W, (fW _ m).trans (e.shape.le _ s.le)]
  have NeedMoves : OriginMoves d b Pack.test f' := by
    intro a m Need
    have da := Need.elim (fun A => A.low) (fun H => H.1.symm ▸ Pin.low)
    have Fa := (fp _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m, Need⟩))).trans_eq (same _ da).symm
    refine ⟨Fa, ?_⟩
    intro L
    rcases Need with A | ⟨rfl, _⟩
    · exact raised_ancestors_inherit_pin hreg A fb0 Rise Norm (TC m) bC L
    exact Rise L
  have ImageRows : RowsAtImages (o) d b t δ Pack.test f' := by
    intro a m Need
    rcases Need with A | ⟨rfl, _⟩
    · have O := (Norm.mono _ (TC m) _ bC A.lt).trans fB'
      have R := reach_trans (Norm.keep _ _ _ A.reach (fun _ _ => ⟨TC m, bC⟩)) jr'
      have L := A.low.trans_le (NeedMoves _ m (.inl A)).1
      exact AJ O ((ChainActive.before hreg (.inr Act) R L.le).resolve_left L.ne') R
    exact RowB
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
    (same _ ((Pin.low.trans K.lt).trans aK))
  exact Ef.trans_lt (az.eq_or_lt.elim (fun e => (congrArg f e).trans_lt fz)
    (fun L => (P.mono _ (CA (FC m)) _ (CA zC) L).trans fz))

theorem skip_all_origin_rise (Pin : PinnedFrom d b j) (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (U : QuietObstruction q d t δ) (AJ : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i) (K : w ⋖ k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (M : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z) :
    Motion b k j w := by
  classical
  have B0 := Pin.lt
  refine ⟨h, unfold_E.mpr ⟨trip_shape B0 h.le K.lt, ?_⟩⟩
  intro F low
  have L (z) (m : z ∈ F) := K.le_of_lt (low _ m)
  obtain ⟨f, P, H, X, A, T⟩ := skip_compress_from_rows hreg U Pin Q Act AJ e V s R B h W Md M Y N L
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

theorem skip_greatest_origin_marker_dichotomy (Pin : PinnedFrom d b j)
    (Max : ∀ a, PinnedFrom d a j → a ≤ b) (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (U : QuietObstruction q d t δ) (AJ : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (A : Marked (Response n x y E E) (y n) d d)
    (M : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a) :
    Marked (Response n x y E E) (y n) j j ∨ y i ⋖ y n ∧ Motion b (y n) j (y i) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have X := (all_origin_floor hreg Q U Act AJ e V s R B A M).1
  have Z : Marked (Response n x y E E) (y n) j (y i) :=
    ⟨{y i}, by simpa using e.shape.right _ _ s le_rfl,
      fun _ _ H G => X.trans_eq (H.pin _ s.le (G (Finset.mem_singleton_self _))).symm⟩
  obtain ⟨w, ⟨l, Y⟩, K⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | j ≤ w ∧ Marked (Response n x y E E) (y n) j w} ⟨y i, reach_le R, Z⟩
  have wY : w ≤ y i := le_of_not_gt (K _ ⟨reach_le R, Z⟩)
  rcases l.eq_or_lt with rfl | h
  · exact .inl Y
  obtain ⟨k, W⟩ := exists_covBy_of_noMaxOrder w
  have N := skip_all_origin_rise hreg Pin Q Act U AJ e V s R B h wY W A M Y (fun _ a g z => K _ ⟨a, z⟩ g)
  rcases (le_of_not_gt (W.2 (wY.trans_lt (e.shape.right _ _ s le_rfl)))).eq_or_lt with r | r
  · subst k
    have L := wY.eq_or_lt.resolve_right fun z => W.2 z (e.shape.right _ _ s le_rfl)
    exact .inr (L ▸ (show w ⋖ y n ∧ Motion b (y n) j w from ⟨W, N⟩))
  exact .inl (DotJointPinsReachLimitRowsOnlyOuterMotion.greatest_origin_interior_mark hreg Pin Max Q Act U AJ e V s h wY B R (M _ Pin) Y N r)

theorem skip_recover_outgoing_from_greatest (Pin : PinnedFrom d b j)
    (Max : ∀ a, PinnedFrom d a j → a ≤ b)
    (Q : ReachCofinal j j) (U : QuietObstruction q d t δ) (Act : AnyMotion (o) d j)
    (AJ : SourceRowsBefore (o) d j t δ)
    (H : Motion b k j w) (K : w ⋖ k) (V : w ≤ t) (R : Reach j w) :
    DirectPin j w k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact H.1.trans K.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q
    interval_cases i
    exacts [H.1.le, le_rfl]
  intro F LF
  let A := insert b (F.filter (· < j))
  have Ne := Finset.insert_nonempty b (F.filter (· < j))
  have L : A.max' Ne < j := (Finset.mem_insert.mp (A.max'_mem Ne)).elim
    (fun e => e.trans_lt Pin.lt) (fun e => (Finset.mem_filter.mp e).2)
  obtain ⟨v, G, B, Rv, NC, Inherit⟩ := compatible_child_cofinal hreg U ((reach_le R).trans V) Act Q _ L
  have bv := (A.le_max' _ (Finset.mem_insert_self _ _)).trans_lt G
  have dv := Pin.low.trans bv
  have Mv := (ChainActive.before hreg (.inr Act) Rv dv.le).resolve_left dv.ne'
  obtain ⟨p, W⟩ := exists_covBy_of_noMaxOrder v
  have pj : p < j := (le_of_not_gt (W.2 B)).lt_of_ne fun e => Q.no_step ⟨_, e ▸ W⟩
  have Rw := reach_trans Rv R
  have kδ := U.room V K
  have BD := QuietObstruction.anchored hreg U Pin.low.le H kδ V
  let C := {d, b, v, p, w} ∪ F
  have CL (a) (m : a ∈ C) : a ≤ w := by
    simp only [C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl) | m
    exacts [(dv.trans (B.trans H.1)).le, (Pin.lt.trans H.1).le, (B.trans H.1).le,
      (pj.trans H.1).le, le_rfl, K.le_of_lt (LF _ m)]
  have SBv : SourceRowsBefore (o) d v t δ :=
    fun _ g A' R' => AJ (g.trans B) A' (reach_trans R' Rv)
  obtain ⟨P⟩ := (repair_from_reaching_sources hreg U Mv W (pj.le.trans H.1.le) Rw V
    (V.trans_lt U.base.bound) (AJ B Mv Rv) SBv).standard (c := k) C CL
  have PL (a) (m : a ∈ P.test) : a ≤ w := (P.test_range _ m).elim (CL _) (fun L =>
    L.trans (pj.trans H.1).le)
  let S := insert v P.guard
  have Mark (a) (m : a ∈ S) : Marked (Response 2 (triple b j k) (triple b w k) E E) k a a := by
    have T : Compatible d a v ∧ AnyMotion (o) d a := (Finset.mem_insert.mp m).elim
      (fun e => e.symm ▸ ⟨Compatible.refl _ _, Mv⟩) (P.guard_sound _)
    have av := T.1.le
    have R' := reach_trans T.1.reach Rw
    obtain ⟨Mk, _⟩ := (AJ (av.trans_lt B) T.2 (reach_trans T.1.reach Rv) H.2 kδ (i := 1) (by decide)
        (reach_le R') V R' BD).resolve_right (by
      rintro ⟨_, _, c, g, PC, N⟩
      have cb := Max _ (PC.trim hreg (g.trans_lt (av.trans_lt B)) ‹Reach j w›)
      exact N ⟨{c}, by intro z m; obtain rfl := Finset.mem_singleton.mp m; change z < k; exact cb.trans_lt ((Pin.lt.trans H.1).trans K.lt),
        fun _ _ T S => by
          have C := S (Finset.mem_singleton_self _)
          exact cb.eq_or_lt.elim (fun e => e.symm ▸ (T.pin 0 (by decide) (e ▸ C)).ge)
            (fun e => (T.fix _ C e).ge)⟩)
    exact Mk.here
  obtain ⟨J, JL, JT⟩ := simultaneous_mark_support S Mark
  let G' := P.test ∪ J
  have PG : P.test ⊆ G' := Finset.subset_union_left
  have CG : C ⊆ G' := P.contains.trans PG
  have FG : F ⊆ G' := (show F ⊆ C from Finset.subset_union_right).trans CG
  obtain ⟨f, Cp⟩ := H.2.respond G' (fun a m => (Finset.mem_union.mp m).elim
    (fun m => (PL _ m).trans_lt K.lt) (JL _))
  have fv := JT _ _ Cp Finset.subset_union_right _ (Finset.mem_insert_self _ _)
  have vp : v ∈ G' := CG (by simp [C])
  have pp : p ∈ G' := CG (by simp [C])
  have wp : w ∈ G' := CG (by simp [C])
  have bp : b ∈ G' := CG (by simp [C])
  have dp : d ∈ G' := CG (by simp [C])
  have Fp : p ≤ f p := le_of_not_gt (W.2 (fv.trans_lt (Cp.mono _ vp _ pp W.lt)))
  have Fw : f w = j := Cp.pin 1 (by decide) wp
  have Fb : f b = b := Cp.pin 0 (by decide) bp
  have Pos : PosCopy k d G' f := ⟨Cp.mono, fun _ m L => Cp.fix _ m (L.trans Pin.low), Cp.bound, Cp.keep⟩
  have OM : OriginMoves d v P.test f := by
    intro a m H
    rcases H with T | ⟨rfl, C⟩
    · have cb := Max _ (Inherit _ T)
      have Fix : f a = a := cb.eq_or_lt.elim (fun e => e.symm ▸ Fb) (Cp.fix _ (PG m))
      exact ⟨Fix.ge, fun E => (E.ne Fix.symm).elim⟩
    exact (NC C).elim
  have RI : RowsAtImages (o) d v t δ P.test f := by
    intro a m H
    rcases H with T | ⟨rfl, C⟩
    · have cb := Max _ (Inherit _ T)
      have Fix : f a = a := cb.eq_or_lt.elim (fun e => e.symm ▸ Fb) (Cp.fix _ (PG m))
      exact Fix.symm ▸ SBv T.lt (T.above hreg Mv) T.reach
    exact (NC C).elim
  let g := restoreThrough p f
  refine ⟨g, fun _ a _ m => restore_order Cp.mono pp Fp _ (FG a) _ (FG m), ?_, ?_, ?_, ?_⟩
  · intro z m zL
    exact if_pos ((A.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨m, zL⟩))).trans (G.le.trans W.le))
  · intro i r m
    interval_cases i
    · exact (show g w = f w from if_neg (pj.trans H.1).not_ge).trans Fw
    exact (lt_irrefl k (LF _ m)).elim
  · intro z m
    unfold g restoreThrough
    split
    · exact LF _ m
    exact Cp.bound _ (FG m)
  intro n x y e m
  exact P.preserve (Pos.restrict PG) (fun _ m => K.le_of_lt (Cp.bound _ (PG m)))
    (Cp.fix _ dp Pin.low) (fun _ m => JT _ _ Cp Finset.subset_union_right _ (Finset.mem_insert_of_mem m))
    OM RI e (fun _ r => ⟨Finset.mem_union_right _ (m _ r).1, Finset.mem_union_right _ (m _ r).2⟩)
    (LF _ (m _ le_rfl).2)

theorem skip_greatest_origin_source_row (Pin : PinnedFrom d b j)
    (Max : ∀ a, PinnedFrom d a j → a ≤ b)
    (Q : ReachCofinal j j) (U : QuietObstruction q d t δ) (Act : AnyMotion (o) d j)
    (AJ : SourceRowsBefore (o) d j t δ) :
    SourceRow (o) d j t δ := by
  classical
  intro n x y i e V s _ B R M
  by_cases Marks : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a
  · rcases skip_greatest_origin_marker_dichotomy hreg Pin Max Q Act U AJ e V s R B M Marks with Mk | ⟨K, H⟩
    · exact .inl ⟨⟨Mk, Marks⟩, row_of_all_origin_mark hreg Q U Act AJ e V s R B M ⟨Mk, Marks⟩⟩
    by_cases Mk : Marked (Response n x y E E) (y n) j j
    · exact .inl ⟨⟨Mk, Marks⟩, row_of_all_origin_mark hreg Q U Act AJ e V s R B M ⟨Mk, Marks⟩⟩
    have P := skip_recover_outgoing_from_greatest hreg Pin Max Q U Act AJ H K B R
    exact .inr ⟨K, P.active hreg Act H.1, j, le_rfl, ⟨Pin.low.trans Pin.lt, H.1, _, P⟩, Mk⟩
  push Not at Marks
  exact .inr (local_escape_from_first_unmarked_origin_from_rows hreg Act AJ e V s R B M Marks)

theorem skip_cofinal_origins_outgoing (Act : AnyMotion (o) d j)
    (C : ∀ a < j, ∃ b, a < b ∧ PinnedFrom d b j)
    (Q : ReachCofinal j j) (U : QuietObstruction q d t δ)
    (AJ : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i) (K : w ⋖ k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z) :
    DirectPin j w k := by
  apply cofinal_motions_supply_outgoing hreg (lt_of_le_of_lt (botElem_le hreg _) Act.choose_spec.1) h K
  intro a L
  obtain ⟨b, G, Pin⟩ := C _ L
  exact ⟨b, G, Pin.lt, skip_all_origin_rise hreg Pin Q Act U AJ e V s R B h W K Md Marks Y N⟩

theorem skip_cofinal_origin_row_or_interior_pin (C : ∀ a < j, ∃ b, a < b ∧ PinnedFrom d b j)
    (Q : ReachCofinal j j) (U : QuietObstruction q d t δ) (Act : AnyMotion (o) d j)
    (AJ : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (B : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d) :
    (SourceMark d j n x y ∧ ∀ m ≤ n, x m ≤ j → x m = y m) ∨
    SourceEscape (o) d j n x y i ∨
    ∃ w k, j < w ∧ w ≤ y i ∧ w ⋖ k ∧ k < y n ∧ DirectPin j w k ∧
      (∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a) ∧
      Marked (Response n x y E E) (y n) j w ∧
      (∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_cases Marks : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a
  · have X := (all_origin_floor hreg Q U Act AJ e V s R B M Marks).1
    have Z : Marked (Response n x y E E) (y n) j (y i) :=
      ⟨{y i}, by simpa using e.shape.right _ _ s le_rfl,
        fun _ _ H G => X.trans_eq (H.pin _ s.le (G (Finset.mem_singleton_self _))).symm⟩
    obtain ⟨w, ⟨l, Y⟩, K⟩ := (@wellFounded_lt Ω _ _).has_min
      {w | j ≤ w ∧ Marked (Response n x y E E) (y n) j w} ⟨y i, reach_le R, Z⟩
    have wY : w ≤ y i := le_of_not_gt (K _ ⟨reach_le R, Z⟩)
    rcases l.eq_or_lt with rfl | h
    · exact .inl ⟨⟨Y, Marks⟩, row_of_all_origin_mark hreg Q U Act AJ e V s R B M ⟨Y, Marks⟩⟩
    obtain ⟨k, W⟩ := exists_covBy_of_noMaxOrder w
    have N (z) (g : j ≤ z) (r : z < w) (T : Marked (Response n x y E E) (y n) j z) := K _ ⟨g, T⟩ r
    have P := skip_cofinal_origins_outgoing hreg Act C Q U AJ e V s R B h wY W M Marks Y N
    rcases (le_of_not_gt (W.2 (wY.trans_lt (e.shape.right _ _ s le_rfl)))).eq_or_lt with r | r
    · subst k
      have L := wY.eq_or_lt.resolve_right fun z => W.2 z (e.shape.right _ _ s le_rfl)
      have Mk := N _ le_rfl h
      subst w
      exact .inr (.inl ⟨W, P.active hreg Act h, j, le_rfl, ⟨Act.choose_spec.1, h, _, P⟩, Mk⟩)
    exact .inr (.inr ⟨w, k, h, wY, W, r, P, Marks, Y, N⟩)
  push Not at Marks
  exact .inr (.inl (local_escape_from_first_unmarked_origin_from_rows hreg Act AJ e V s R B M Marks))

theorem skip_plain_tail_from_geometry (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (Rj : r₀ < j)
    (B : j ≤ t) (M : AnyMotion (o) d j) (Q : ReachCofinal j j)
    (N : ¬IncomingPin d j) (E : EarlierSourceGeometryFrom (o) d r₀ j t δ) :
    GuardTail d j t δ := by
  refine ⟨M.choose_spec.1, B, ?_⟩
  intro z Z
  obtain ⟨v, G, L, R, Plain, NC⟩ := plain_child_cofinal hreg U B M Q N _
    (max_lt Rj Z)
  have rv := (le_max_left _ _).trans_lt G
  have dv := PB.low.trans rv
  obtain ⟨r, H, A⟩ := reach_parent_of_gap hreg
    ((U.limit.reach hreg U.lt.le).2.lower dv.le (L.le.trans B)) dv NC
  have Act := ChainActive.before hreg (.inr M) (reach_trans A.reach R) H
  obtain ⟨_, C⟩ := E _ rv.le L (no_step_of_reach R L) _ Act A
  exact ⟨_, (le_max_right _ _).trans_lt G, L, R, C.row.plain hreg Plain NC⟩

theorem missing_row_has_first_interior_geometry_from (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (B : j ≤ t)
    (Earlier : EarlierSourceGeometryFrom (o) d r₀ j t δ)
    (Bad : ∃ a, r₀ ≤ a ∧ a < j ∧ ¬Step a ∧ AnyMotion (o) d a ∧ ¬SourceRow (o) d a t δ) :
    ∃ a, r₀ < a ∧ a < j ∧ AnyMotion (o) d a ∧ InteriorE d a t δ ∧
      RowsFrom (o) d r₀ a t δ := by
  classical
  obtain ⟨a, ⟨Ra, L, Na, M, F⟩, Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {a | r₀ ≤ a ∧ a < j ∧ ¬Step a ∧ AnyMotion (o) d a ∧ ¬SourceRow (o) d a t δ} Bad
  have Rows : RowsFrom (o) d r₀ a t δ := fun b rb ba N B' =>
    of_not_not fun F' => Min _ ⟨rb, ba.trans L, N, B', F'⟩ ba
  have SB : SourceRowsBefore (o) d a t δ := PB.rows_before Rows Ra le_rfl
  have Early : EarlierSourceGeometryFrom (o) d r₀ a t δ := Earlier.mono L.le
  have AB := L.le.trans B
  by_cases Q : ReachCofinal a a
  · have Ra' : r₀ < a := Ra.lt_of_ne fun e => PB.no_cofinal (e ▸ Q)
    by_cases I : IncomingPin d a
    · obtain ⟨b, Pin⟩ := I
      rcases greatest_or_cofinal_origins hreg Pin with ⟨r, P, H⟩ | Co
      · exact (F (skip_greatest_origin_source_row hreg P H Q U M SB)).elim
      have W : ∃ (n : ℕ) (x y : ℕ → Ω) (i : ℕ) (w k : Ω), E n x y ∧ i < n ∧
          Reach a (y i) ∧ y i ≤ t ∧ y n < δ ∧ a < w ∧ w ≤ y i ∧ w ⋖ k ∧ k < y n ∧
          DirectPin a w k ∧ Reach a k ∧
          Marked (Response n x y E E) (y n) d d ∧
          (∀ r, PinnedFrom d r a → Marked (Response n x y E E) (y n) r r) ∧
          Marked (Response n x y E E) (y n) a w ∧
          (∀ z, a ≤ z → z < w → ¬Marked (Response n x y E E) (y n) a z) := by
        by_contra H
        apply F
        intro n x y i e V s _ B R Md
        rcases skip_cofinal_origin_row_or_interior_pin hreg Co Q U M SB e V s B R Md with E | E | E
        · exact .inl E
        · exact .inr E
        obtain ⟨w, k, G, W, K, Ky, P, Marks, Y, N⟩ := E
        exact (H ⟨n, x, y, i, w, k, e, s, R, B, V, G, W, K, Ky, P,
          quiet_outgoing_roof_reached hreg U Q M AB P G K, Md, Marks, Y, N⟩).elim
      exact ⟨a, Ra', L, M, ⟨Co, Q, W⟩, Rows⟩
    have T := skip_plain_tail_from_geometry hreg U PB Ra' AB M Q I Early
    exact (F (source_row_from_plain_tail hreg U T SB M)).elim
  have da := M.choose_spec.1
  obtain ⟨u, Y, P⟩ := reach_parent_of_gap hreg
    ((U.limit.reach hreg U.lt.le).2.lower da.le AB) da Q
  obtain ⟨l, Child⟩ := Earlier _ Ra L Na _ (ChainActive.before hreg (.inr M) P.reach Y) P
  exact (F Child.row).elim

/-- On any unpassed path, past any `ProtectedBelow (o) d r₀ t δ`, there is a first
interior obstruction `InteriorE d a t δ` strictly above `r₀`. -/
theorem unpassed_path_requires_interior_from (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (PB : ProtectedBelow (o) d r₀ t δ)
    (No : ¬PathSuccess (o) q d t δ) :
    ∃ a, r₀ < a ∧ a < t ∧ AnyMotion (o) d a ∧
      EarlierSourceGeometryFrom (o) d r₀ a t δ ∧
      InteriorE d a t δ ∧ RowsFrom (o) d r₀ a t δ := by
  classical
  obtain ⟨a₀, w, Path, A, R⟩ := PathBlock.of_quiet hreg U
  have Rw : r₀ ≤ w := PB.source_above PB.bound (Path.last.lower.trans_lt A.lt) R
  let bad := {j | r₀ ≤ j ∧ j ≤ w ∧ (j = w ∨ ¬Step j) ∧
    ∃ p, ChainActive (o) d p ∧ ReachParent p j ∧ ¬MovingControlsFrom (o) d r₀ p j t δ}
  have M : ChainActive (o) d a₀ := Path.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (Path.last.moves g))
  have NE : bad.Nonempty := by
    by_cases K : MovingControlsFrom (o) d r₀ a₀ w t δ
    · by_contra F
      have E : EarlierSourceGeometryFrom (o) d r₀ w t δ := by
        intro j Rj H
        induction j using WellFoundedLT.induction with
        | ind j ih =>
          intro Ns p Ch Ap
          have K' : MovingControlsFrom (o) d r₀ p j t δ := of_not_not fun V =>
            F ⟨j, Rj, H.le, .inr Ns, p, Ch, Ap, V⟩
          have E' : EarlierSourceGeometryFrom (o) d r₀ j t δ := fun _ rv y => ih _ y rv (y.trans H)
          have W : MovingWindowFrom (o) d r₀ p j t δ := ⟨Ch, Ap, Rj, H.le.trans (reach_le R), E', K'⟩
          exact skip_window_geometry hreg W U PB le_rfl ((H.le.trans (reach_le R)).trans_lt U.base.bound) Ns
      exact No ⟨a₀, w, pass_without_actual_move_from hreg U PB J Path A R Rw E K⟩
    exact ⟨w, Rw, le_rfl, .inl rfl, a₀, M, A, K⟩
  obtain ⟨j, ⟨Rj, G, W, p, Z, Q, K⟩, T⟩ := (@wellFounded_lt Ω _ _).has_min bad NE
  have E : EarlierSourceGeometryFrom (o) d r₀ j t δ := by
    intro v Rv H
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro N p' F' Ap'
      have K' : MovingControlsFrom (o) d r₀ p' v t δ := of_not_not fun V =>
        T v ⟨Rv, H.le.trans G, .inr N, p', F', Ap', V⟩ H
      have E' : EarlierSourceGeometryFrom (o) d r₀ v t δ := fun _ rz L => ih _ L rz (L.trans H)
      have Y : MovingWindowFrom (o) d r₀ p' v t δ :=
        ⟨F', Ap', Rv, H.le.trans (G.trans (reach_le R)), E', K'⟩
      exact skip_window_geometry hreg Y U PB le_rfl
        ((H.le.trans (G.trans (reach_le R))).trans_lt U.base.bound) N
  have Bj : j ≤ t := G.trans (reach_le R)
  have Bad : ∃ a, r₀ ≤ a ∧ a < j ∧ ¬Step a ∧ AnyMotion (o) d a ∧ ¬SourceRow (o) d a t δ := by
    by_contra NoBad
    have RS : RowsFrom (o) d r₀ j t δ := fun a ra aj N Ma =>
      of_not_not fun F' => NoBad ⟨a, ra, aj, N, Ma, F'⟩
    exact K ⟨RS, fun {_ _ _ _} H => skip_no_actual_move hreg U PB le_rfl Q Z Rj Bj J E RS H⟩
  obtain ⟨a, ra, aj, Ma, Int, Rows⟩ := missing_row_has_first_interior_geometry_from hreg U PB Bj E Bad
  exact ⟨a, ra, aj.trans_le Bj, Ma, E.mono aj.le, Int, Rows⟩

/-! ### SourceRowsBefore roof exactness -/

theorem skip_lowering_cofinal_root_fixes_horizon
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (T : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (AJ : SourceRowsBefore (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (RY : Reach a (y i)) (By : y i ≤ t)
    (L : l < y n) (AW : a ≤ w) (WL : w ≤ l)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (Marks : ∀ z, PinnedFrom d z a → Marked (Response n x y E E) (y n) z z) :
    ∃ A : Finset Ω, (∀ z ∈ A, z < y n) ∧
    ∀ G f, Response n x y E E G f → A ⊆ G → f a < a → f l = l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have da := M.choose_spec.1
  have al := reach_le (show Reach a l from T.1)
  have Room (b) (D : d < b) (B : b ≤ a) (z) (R : Reach b z) :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans D).le (B.trans (al.trans Lt))) R)
  obtain ⟨cut, dc, ca, Tail⟩ := final_top_class hreg T Room da
  obtain ⟨u, cu, ua, Ru, NC, Inherit⟩ := compatible_child_cofinal hreg U (al.trans Lt) M Q _ ca
  have du := dc.trans_lt cu
  have Mu := (ChainActive.before hreg (.inr M) Ru du.le).resolve_left du.ne'
  have UV := Tail _ cu Ru
  have Ul : Reach u l := UV.1
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder u
  have ka : k < a := (le_of_not_gt (K.2 ua)).lt_of_ne fun e => Q.no_step ⟨_, e ▸ K⟩
  obtain ⟨roof, Kr⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨H, HL, HT⟩ := max_level hreg ((botElem_le hreg _).trans_lt du) UV
  have SBu : SourceRowsBefore (o) d u t δ :=
    fun _ g A' R' => AJ (g.trans ua) A' (reach_trans R' Ru)
  obtain ⟨P⟩ := (repair_from_reaching_sources hreg U Mu K (ka.le.trans al) Ul Lt
    (Lt.trans_lt U.base.bound) (AJ ua Mu Ru) SBu).standard (c := roof) H HL
  let S := insert u (P.guard ∪ P.test.filter (NeedsPin d u))
  have Mark (z) (m : z ∈ S) : Marked (Response n x y E E) (y n) z z := by
    have C : Compatible d z u ∧ AnyMotion (o) d z := by
      rcases Finset.mem_insert.mp m with rfl | m
      · exact ⟨Compatible.refl _ _, Mu⟩
      rcases Finset.mem_union.mp m with m | m
      · exact P.guard_sound _ m
      rcases (Finset.mem_filter.mp m).2 with A | ⟨_, E⟩
      · exact ⟨Compatible.origin hreg A, A.above hreg Mu⟩
      exact (NC E).elim
    have za := C.1.le.trans_lt ua
    have Ra := reach_trans C.1.reach Ru
    obtain ⟨Mk, _⟩ := (AJ za C.2 Ra e V s (reach_le (reach_trans Ra RY)) By
        (reach_trans Ra RY) Md).resolve_right (by
      rintro ⟨_, _, b, g, A, N⟩
      exact N (Marks _ (A.trim hreg (g.trans_lt za) RY)))
    exact Mk.here
  obtain ⟨J, JL, JT⟩ := simultaneous_mark_support S Mark
  obtain ⟨D, DL, DT⟩ := Md
  obtain ⟨W, WW, WT⟩ := Wm
  obtain ⟨r, B0, nz, rd, Qr, A, AL, AT⟩ := QuietObstruction.earlier_test hreg U e V s
    (da.le.trans (reach_le RY)) By P.test
  let C' := {o, r, d, u, k, a, w, l} ∪ P.test
  have CL (z) (m : z ∈ C') : z ≤ l := by
    simp only [C', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [botElem_le hreg _, rd.le.trans (da.le.trans al), da.le.trans al, ua.le.trans al,
      ka.le.trans al, al, WL, le_rfl, (P.test_range _ m).elim (HL _) (fun p => p.trans (ka.le.trans al))]
  let A' := C' ∪ (A ∪ (D ∪ (W ∪ J)))
  refine ⟨A', ?_, ?_⟩
  · intro z m
    simp only [A', Finset.mem_union] at m
    rcases m with m | m | m | m | m
    exacts [(CL _ m).trans_lt L, AL _ m, DL _ m, WW _ m, JL _ m]
  intro G f Resp I fa
  have CG : C' ⊆ G := Finset.subset_union_left.trans I
  have PC : P.test ⊆ C' := Finset.subset_union_right
  have Pos : PosCopy (x n) (x 0) C' f := (show PosCopy (x n) (x 0) G f from
    ⟨Resp.mono, Resp.fix, Resp.bound, Resp.keep⟩).restrict CG
  have uC : u ∈ C' := by simp [C']
  have aC : a ∈ C' := by simp [C']
  have lC : l ∈ C' := by simp [C']
  have wC : w ∈ C' := by simp [C']
  have dC : d ∈ C' := by simp [C']
  have kC : k ∈ C' := by simp [C']
  have fu := JT _ _ Resp (fun _ m => I (by simp [A', m])) u (Finset.mem_insert_self _ _)
  have fD := DT _ _ Resp (fun _ m => I (by simp [A', m]))
  have fW := WT _ _ Resp (fun _ m => I (by simp [A', m]))
  have fA := AT _ _ Resp (fun _ m => I (by simp [A', m]))
  have Fw : a ≤ f l := fW.trans (WL.eq_or_lt.elim (fun e => (congrArg f e).le)
    (fun p => (Pos.mono _ wC _ lC p).le))
  have RL : Reach (f a) (f l) := Pos.keep _ _ _ T.1 (fun _ _ => ⟨aC, lC⟩)
  have faOn := RL.lower fa.le Fw
  have Topf := Tail _ (cu.trans_le fu |>.trans (Pos.mono _ uC _ aC ua)) faOn
  have FTop := Topf.2 RL
  have FCL (z) (m : z ∈ C') : f z ≤ l := (CL _ m).eq_or_lt.elim
    (fun p => (congrArg f p).le.trans FTop)
    (fun p => (Pos.mono _ m _ lC p).le.trans FTop)
  have CR (z) (m : z ∈ C') (zd : z < d) : z ≤ r := by
    simp only [C', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [botElem_le hreg _, le_rfl, (lt_irrefl _ zd).elim, du.not_gt zd |>.elim,
      ((du.trans K.lt).not_gt zd).elim, da.not_gt zd |>.elim,
      ((da.trans_le AW).not_gt zd).elim,
      (da.le.trans al).not_gt zd |>.elim, Qr _ m zd]
  have Norm := normalize_before_later_origin hreg U da AJ M Pos (by simp [C']) dC T.1 Lt
    CL FCL B0 nz rd (by simp [C']) CR fA lC al fD
    ((Pos.mono _ dC _ aC da).trans fa) Fw
  let f' := restoreThrough d f
  have Eq (z) (L : d < z) : f' z = f z := if_neg L.not_ge
  have fU := fu.trans_eq (Eq _ du).symm
  have fK := le_of_not_gt (K.2 (fU.trans_lt (Norm.mono _ uC _ kC K.lt)))
  have Gm (z) (m : z ∈ P.guard) : z ≤ f' z :=
    (JT _ _ Resp (fun _ m => I (by simp [A', m])) z
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq (Eq _ (P.guard_sound _ m).2.choose_spec.1).symm
  have Rise (z) (m : z ∈ P.test) (H : PinnedFrom d z u) :
      z ≤ f' z ∧ (z < f' z → PinnedFrom d z (f' z)) ∧ SourceRow (o) d (f' z) t δ := by
    have fZ₀ := (JT _ _ Resp (fun _ m => I (by simp [A', m])) z
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m, .inl H⟩))))
    have fZ := fZ₀.trans_eq (Eq _ H.low).symm
    have fZa : f' z < a := (Eq _ H.low).trans_lt
      ((Pos.mono _ (PC m) _ aC (H.lt.trans ua)).trans fa)
    have fZl : Reach (f' z) (f' l) := Norm.keep _ _ _ (reach_trans H.reach Ul) (fun _ _ => ⟨PC m, lC⟩)
    have fZaR := fZl.lower fZa.le (Fw.trans_eq (Eq _ (da.trans_le al)).symm)
    have DZ := H.low.trans_le fZ
    exact ⟨fZ, fun h => (Inherit _ H).trim hreg h fZaR,
      AJ fZa ((ChainActive.before hreg (.inr M) fZaR DZ.le).resolve_left DZ.ne') fZaR⟩
  have OM : OriginMoves d u P.test f' := by
    intro z m H
    rcases H with H | ⟨_, H⟩
    · exact ⟨(Rise _ m H).1, (Rise _ m H).2.1⟩
    exact (NC H).elim
  have RI : RowsAtImages (o) d u t δ P.test f' := by
    intro z m H
    rcases H with H | ⟨_, H⟩
    · exact (Rise _ m H).2.2
    exact (NC H).elim
  have FL' (z) (m : z ∈ P.test) : f' z ≤ l := by
    unfold f' restoreThrough
    split
    exacts [CL _ (PC m), FCL _ (PC m)]
  let g := restoreThrough k f'
  have Copy : PosCopy (x n) u H g := by
    refine ⟨fun _ m _ p => restore_order Norm.mono kC fK _ (PC (P.contains m)) _ (PC (P.contains p)),
      fun _ _ p => if_pos (p.le.trans K.le), ?_, ?_⟩
    · intro z m
      rcases le_or_gt z k with h | h
      · exact (show g z = z from if_pos h).trans_lt (h.trans_lt (fK.trans_lt (Norm.bound _ kC)))
      exact (show g z = f' z from if_neg h.not_ge).trans_lt (Norm.bound _ (PC (P.contains m)))
    intro n x y e On
    exact P.preserve (Norm.restrict PC) FL' (if_pos le_rfl) Gm OM RI e On ((HL _ (On _ le_rfl).2).trans_lt Kr.lt)
  have Lf := HT _ (fun _ m => m) _ _ _ Copy (fun _ _ L => if_pos (L.trans K.le))
  have kl : k < l := ka.trans_le al
  have gL : g l = f l := (if_neg kl.not_ge : restoreThrough k f' l = f' l).trans (Eq _ (da.trans_le al))
  exact le_antisymm FTop (Lf.trans_eq gL)

theorem skip_compress_through_successor
    (U : QuietObstruction q d t δ) (Pin : PinnedFrom d b j)
    (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (AJ : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i)
    (M : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z)
    (K' : w ⋖ u) (UY : u < y n)
    (Top : IsGreatest {z | Reach j z} l) (LT : l ≤ t) (UL : u ≤ l)
    (JF : j ∈ F) (UF : u ∈ F) (L : ∀ z ∈ F, z ≤ u) :
    ∃ f, PosCopy (x n) b F f ∧ f b = b ∧ j ≤ f w ∧ f w ≤ x i ∧ f u ≤ l ∧
      ∀ z ∈ F, z < w → f z < j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have dj := Pin.low.trans Pin.lt
  let H := insert j (F.filter (· < w))
  have NE := Finset.insert_nonempty j (F.filter (· < w))
  let z := H.max' NE
  have jz : j ≤ z := H.le_max' _ (Finset.mem_insert_self _ _)
  have zw : z < w := (Finset.mem_insert.mp (H.max'_mem NE)).elim
    (fun e => e.trans_lt h) (fun g => (Finset.mem_filter.mp g).2)
  have bjw := Pin.lt.trans h
  have JL : Reach j l := Top.1
  have WL := K'.le.trans UL
  have Test : ∃ H : Finset Ω, (∀ z ∈ H, z < y n) ∧
      ∀ G f, Response n x y E E G f → H ⊆ G → j ∈ G → u ∈ G → f j < j → f u ≤ l := by
    rcases lt_or_ge l (y n) with H' | H'
    · obtain ⟨Z, ZL, ZT⟩ := skip_lowering_cofinal_root_fixes_horizon hreg U Act Q Top LT
        AJ e V s R B H' h.le WL M Y Marks
      refine ⟨insert l Z, fun a m => (Finset.mem_insert.mp m).elim
        (fun e => e.trans_lt H') (ZL _), ?_⟩
      intro G f P I _ uG fj
      have fl := ZT G f P (Finset.subset_insert _ _ |>.trans I) fj
      rcases UL.eq_or_lt with p | p
      · exact ((congrArg f p).trans fl).le
      exact ((P.mono _ uG _ (I (Finset.mem_insert_self _ _)) p).trans_eq fl).le
    exact ⟨∅, by simp, fun _ _ P _ _ uG _ =>
      (P.bound _ uG).le.trans ((e.shape.le _ le_rfl).trans H')⟩
  obtain ⟨Z, ZL, ZT⟩ := Test
  have Bact := Pin.above hreg Act
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder b
  have kj : k < j :=
    (le_of_not_gt (K.2 Pin.lt)).lt_of_ne fun a => Q.no_step ⟨_, a ▸ K⟩
  obtain ⟨c, Cc⟩ := exists_covBy_of_noMaxOrder l
  have Rby := reach_trans Pin.reach R
  have Rbw := Rby.lower bjw.le W
  have bRow := AJ Pin.lt Bact Pin.reach
  have SBb : SourceRowsBefore (o) d b t δ :=
    fun _ g A' R' => AJ (g.trans Pin.lt) A' (reach_trans R' Pin.reach)
  obtain ⟨Pack⟩ := (repair_from_reaching_sources hreg U Bact K (kj.le.trans (reach_le JL))
    (reach_trans Pin.reach JL) LT (LT.trans_lt U.base.bound) bRow SBb).standard
    (c := c) F (fun _ m => (L _ m).trans UL)
  have PackW (a) (m : a ∈ Pack.test) : a ≤ u :=
    (Pack.test_range _ m).elim (L _) (fun H => H.trans ((kj.trans h).trans K'.lt).le)
  obtain ⟨r, B0, nz, p, Lr, ETest, EL, EM⟩ := QuietObstruction.earlier_test hreg U e V s
    ((dj.trans h).le.trans W) B Pack.test
  have AncMark : SourceMark d b n x y :=
    ⟨Marks _ Pin, fun a A => Marks _ (pinned_trans hreg A Pin)⟩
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
  obtain ⟨BI, BIL, BIT⟩ := Marks _ Pin
  obtain ⟨WI, WIL, WIT⟩ := Y
  have X := N z jz zw
  unfold Marked at X
  push Not at X
  let C := {o, r, d, b, k, z, w} ∪ Pack.test
  have Cw (a) (aC : a ∈ C) : a ≤ u := by
    simp only [C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at aC
    rcases aC with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | aC
    exacts [botElem_le hreg _, p.le.trans ((dj.trans h).trans K'.lt).le,
      ((dj.trans h).trans K'.lt).le, (bjw.trans K'.lt).le,
      ((kj.trans h).trans K'.lt).le, (zw.trans K'.lt).le, K'.le, PackW _ aC]
  let All := insert (y i) (C ∪ (ETest ∪ (VI ∪ (DI ∪ (BI ∪ (WI ∪ Z))))))
  have yh := e.shape.right _ _ s le_rfl
  obtain ⟨A, f, P, AI, fz⟩ := X All (by
    intro a m
    simp only [All, Finset.mem_union, Finset.mem_insert] at m
    rcases m with rfl | m | m | m | m | m | m | m
    exacts [yh, (Cw _ m).trans_lt UY, EL _ m, VIL _ m, DIL _ m, BIL _ m, WIL _ m, ZL _ m])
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
  have fW : f w ≤ x i := W.eq_or_lt.elim
    (fun e => (congrArg f e).le.trans fy.le)
    (fun l => (P.mono _ (CA wC) _ (AI (by simp [All])) l).le.trans fy.le)
  have fj : f j < j := jz.eq_or_lt.elim (fun p => (congrArg f p).trans_lt fz)
    (fun p => (P.mono _ (CA (FC JF)) _ (CA zC) p).trans fz)
  have fu := ZT A f P (fun _ m => AI (by simp [All, m])) (CA (FC JF)) (CA (FC UF)) fj
  have fL (z) (m : z ∈ C) : f z ≤ l := (Cw _ m).eq_or_lt.elim
    (fun e => (congrArg f e).le.trans fu)
    (fun p => (P.mono _ (CA m) _ (CA (FC UF)) p).le.trans fu)
  have fK := (P.mono _ (CA dC) _ (CA zC) (dj.trans_le jz)).trans fz
  have fbK := (P.mono _ (CA bC) _ (CA zC) (Pin.lt.trans_le jz)).trans fz
  have Pos : PosCopy (x n) (x 0) C f := ⟨fun _ m _ n => P.mono _ (CA m) _ (CA n),
    fun _ m => P.fix _ (CA m), fun _ m => P.bound _ (CA m),
    fun _ _ _ e m => P.keep _ _ _ e (fun _ i => ⟨CA (m _ i).1, CA (m _ i).2⟩)⟩
  have CR (a) (m : a ∈ C) (ad : a < d) : a ≤ r := by
    simp only [C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [botElem_le hreg _, le_rfl, (lt_irrefl _ ad).elim, (Pin.low.not_gt ad).elim,
      ((Pin.low.trans K.lt).not_gt ad).elim, ((dj.trans_le jz).not_gt ad).elim,
      ((dj.trans h).not_gt ad).elim, Lr _ m ad]
  have Norm := normalize_before_later_origin hreg U dj AJ Act Pos oC dC JL LT
    (fun _ m => (Cw _ m).trans UL) fL B0 nz p rC CR fr wC h.le fd fK fw
  let f' := restoreThrough d f
  have Fd : f' d = d := if_pos le_rfl
  have same (a) (m : d < a) : f' a = f a := if_neg m.not_ge
  have fb0 := fb.trans_eq (same _ Pin.low).symm
  have fB' := (same _ Pin.low).trans_lt fbK
  have Fbv : Reach (f b) (f w) := Pos.keep _ _ _ Rbw (fun _ _ => ⟨bC, wC⟩)
  have jb' := Fbv.lower fbK.le fw
  have jr' : Reach (f' b) j := (same _ Pin.low).symm ▸ jb'
  have RowB : SourceRow (o) d (f' b) t δ := AJ fB'
    ((ChainActive.before hreg (.inr Act) jr' (Pin.low.le.trans fb0)).resolve_left
      (Pin.low.trans_le fb0).ne') jr'
  have Rise (S : b < f' b) : PinnedFrom d b (f' b) := Pin.trim hreg S jr'
  have fCL (a) (m : a ∈ C) : f' a ≤ l := by
    unfold f' restoreThrough
    split
    exacts [(Cw _ m).trans UL, fL _ m]
  have NeedMoves : OriginMoves d b Pack.test f' := by
    intro a m Need
    have da := Need.elim (fun A => A.low) (fun H => H.1.symm ▸ Pin.low)
    have Fa := (fp _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m, Need⟩))).trans_eq (same _ da).symm
    refine ⟨Fa, ?_⟩
    intro L
    rcases Need with A | ⟨rfl, _⟩
    · exact raised_ancestors_inherit_pin hreg A fb0 Rise Norm (TC m) bC L
    exact Rise L
  have ImageRows : RowsAtImages (o) d b t δ Pack.test f' := by
    intro a m Need
    rcases Need with A | ⟨rfl, _⟩
    · have O := (Norm.mono _ (TC m) _ bC A.lt).trans fB'
      have R := reach_trans (Norm.keep _ _ _ A.reach (fun _ _ => ⟨TC m, bC⟩)) jr'
      have L := A.low.trans_le (NeedMoves _ m (.inl A)).1
      exact AJ O ((ChainActive.before hreg (.inr Act) R L.le).resolve_left L.ne') R
    exact RowB
  let g := restoreThrough k f'
  have WB : g w = f w := (show g w = f' w from if_neg (kj.trans h).not_ge).trans (same _ (dj.trans h))
  have GU : g u = f u := (show g u = f' u from if_neg ((kj.trans h).trans K'.lt).not_ge).trans
    (same _ ((dj.trans h).trans K'.lt))
  have Gk := le_of_not_gt (K.2 (fb0.trans_lt (Norm.mono _ bC _ kC K.lt)))
  refine ⟨g, ⟨fun _ m _ p => restore_order Norm.mono kC Gk _ (FC m) _ (FC p),
    fun _ m a => if_pos (a.le.trans K.le), ?_, ?_⟩,
    if_pos K.le, fw.trans_eq WB.symm, WB.le.trans fW, GU.le.trans fu, ?_⟩
  · intro a m
    rcases le_or_gt a k with L | L
    · exact (show g a = a from if_pos L).trans_lt (L.trans_lt (Gk.trans_lt (Norm.bound _ kC)))
    exact (show g a = f' a from if_neg L.not_ge).trans_lt (Norm.bound _ (FC m))
  · intro n x' y' e' T
    exact Pack.preserve (Norm.restrict TC) (fun _ m => fCL _ (TC m)) Fd
      (fun a m => (fp _ (Finset.mem_union_left _ m)).trans_eq (same _ (Pack.guard_sound _ m).2.choose_spec.1).symm)
      NeedMoves ImageRows e' T ((L _ (T _ le_rfl).2).trans_lt (UL.trans_lt Cc.lt))
  intro a m aw
  rcases le_or_gt a k with aK | aK
  · exact (show g a = a from if_pos aK).trans_lt (aK.trans_lt kj)
  have az : a ≤ z := H.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m, aw⟩))
  have Ef : g a = f a := (show g a = f' a from if_neg aK.not_ge).trans
    (same _ ((Pin.low.trans K.lt).trans aK))
  exact Ef.trans_lt (az.eq_or_lt.elim (fun e => (congrArg f e).trans_lt fz)
    (fun L => (P.mono _ (CA (FC m)) _ (CA zC) L).trans fz))

theorem skip_interior_adjacent_copies (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Q : ReachCofinal a a) (Origins : ∀ z < a, ∃ b, z < b ∧ PinnedFrom d b a)
    (AJ : SourceRowsBefore (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Y : y i ≤ t)
    (AW : a < w) (WY : w ≤ y i) (K : w ⋖ k) (KY : k < y n)
    (P : DirectPin a w k) (Ka : Reach a k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (First : ∀ z, a ≤ z → z < w → ¬Marked (Response n x y E E) (y n) a z)
    (G : a ⋖ p) : AdjacentCopies a w k p := by
  classical
  have da := M.choose_spec.1
  have WT := WY.trans Y
  have PW := (le_of_not_gt (G.2 AW)).lt_of_ne fun h =>
    QuietObstruction.safe_succ hreg U M (h ▸ G) WT (P.active hreg M AW)
  have Bound (z) (R' : Reach a z) : z ≤ t :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans da).le
      (AW.le.trans WT)) R')
  obtain ⟨l, Top⟩ := bounded_reach_top Bound
  have LT := Bound _ Top.1
  intro F L
  let H := insert d (F.filter (· < a))
  have NE := Finset.insert_nonempty d (F.filter (· < a))
  have X : H.max' NE < a := (Finset.mem_insert.mp (H.max'_mem NE)).elim
    (fun h => h.trans_lt da) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨b, h, Pin⟩ := Origins _ X
  let T := {d, a, w, k} ∪ F
  have TL (z) (m : z ∈ T) : z ≤ k := by
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl) | m
    exacts [(da.trans AW).le.trans K.le, AW.le.trans K.le, K.le, le_rfl, L _ m]
  have dT : d ∈ T := by simp [T]
  have aT : a ∈ T := by simp [T]
  have wT : w ∈ T := by simp [T]
  have kT : k ∈ T := by simp [T]
  obtain ⟨f, D, _, fw, _, fk, Low⟩ := skip_compress_through_successor hreg U Pin Q M AJ
    e V s R Y AW WY Md Marks Wm First K KY Top LT (Top.2 Ka) aT kT TL
  have fd := D.fix _ dT Pin.low
  have fa := Low _ aT AW
  have df := fd.symm.trans_lt (D.mono _ dT _ aT da)
  have X' := P.map D aT wT kT
  have R' := X'.reach.lower fa.le fw
  have M' := (ChainActive.before hreg (.inr M) R' df.le).resolve_left df.ne'
  have F' := fa.trans_le fw
  have I := source_row_forces_pin_step hreg U X' df.le F' (fk.trans LT) (AJ fa M' R')
  have A : PosCopy (x n) a T f := by
    refine ⟨D.mono, ?_, D.bound, D.keep⟩
    intro z m za
    apply D.fix _ m
    exact lt_of_le_of_lt (H.le_max' _ (by
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with (rfl | rfl | rfl | rfl) | m
      exacts [Finset.mem_insert_self _ _, (lt_irrefl _ za).elim, (AW.not_gt za).elim,
        ((AW.trans K.lt).not_gt za).elim, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m, za⟩)])) h
  obtain ⟨g, J, W, K'⟩ := tighten_last_pair hreg U A wT kT K TL Low
    (X'.active hreg M' F') I (fk.trans LT) (Reach.lower Top.1 (fw.trans I.le) fk) fw G PW
  exact ⟨g, J.restrict Finset.subset_union_right, W, K'⟩

theorem skip_long_pin_no_lower_copy (M : AnyMotion (o) d a)
    (AJ : SourceRowsBefore (o) d a t δ)
    (P : DirectPin a w c) (K : w < k) (H : k < c)
    (D : PosCopy l b F f) (aF : a ∈ F) (wF : w ∈ F) (kF : k ∈ F) (cF : c ∈ F)
    (df : d < f a) (fa : f a < a) (fw : a ≤ f w) (ft : f w ≤ t) (fc : f c < δ) : False := by
  classical
  have X := P.map D aF wF cF
  have R := X.reach.lower fa.le fw
  have A := (ChainActive.before hreg (.inr M) R df.le).resolve_left df.ne'
  have L := fa.trans_le fw
  have Y := X.motion df L
  have Z : Marked (Response 2 (triple d (f a) (f c)) (triple d (f w) (f c)) E E) (f c) d d :=
    ⟨{d}, by simpa using df.trans (L.trans Y.hi),
      fun _ _ T I => (T.pin 0 (by decide) (I (Finset.mem_singleton_self _))).ge⟩
  rcases AJ fa A R Y.2 fc (i := 1) (by decide) L.le ft X.reach Z
    with ⟨_, E'⟩ | Esc
  · exact L.ne (E' 1 (by decide) le_rfl)
  exact Esc.step.2 (D.mono _ wF _ kF K) (D.mono _ kF _ cF H)

theorem skip_interior_roof_exact (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Q : ReachCofinal a a) (Origins : ∀ z < a, ∃ b, z < b ∧ PinnedFrom d b a)
    (AJ : SourceRowsBefore (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Y : y i ≤ t)
    (AW : a < w) (WY : w ≤ y i) (K : w ⋖ k) (KY : k < y n)
    (P : DirectPin a w k) (Ka : Reach a k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (First : ∀ z, a ≤ z → z < w → ¬Marked (Response n x y E E) (y n) a z) :
    k ⋖ y n ∧ DirectPin a w (y n) ∧ Reach a (y n) ∧ y n ≤ t := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, G⟩ := exists_covBy_of_noMaxOrder a
  obtain ⟨c, H⟩ := exists_covBy_of_noMaxOrder k
  have Copies := skip_interior_adjacent_copies hreg U M Q Origins AJ e V s R Y AW WY K KY P Ka Md Marks Wm First G
  obtain ⟨Long, Ra⟩ := Copies.extend AW K H P.reach
  have da := M.choose_spec.1
  have Ct : c ≤ t := U.base.top.2 (reach_trans (Reach.lower U.base.top.1
    (U.limit.1.trans da).le (AW.le.trans (WY.trans Y))) Ra)
  rcases (le_of_not_gt (H.2 KY)).eq_or_lt with rfl | CY
  · exact ⟨H, Long, Ra, Ct⟩
  exfalso
  obtain ⟨B, BL, BT⟩ := Md
  obtain ⟨J, JL, JT⟩ := Wm
  have N := First a le_rfl AW
  unfold Marked at N
  push Not at N
  let T := {d, a, w, k, c, y i} ∪ (B ∪ J)
  obtain ⟨F, f, D, I, fa⟩ := N T (by
    intro z m
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl) | m | m
    exacts [da.trans (AW.trans (K.lt.trans KY)), AW.trans (K.lt.trans KY), K.lt.trans KY,
      KY, CY, e.shape.right _ _ s le_rfl, BL _ m, JL _ m])
  have aF : a ∈ F := I (by simp [T])
  have wF : w ∈ F := I (by simp [T])
  have cF : c ∈ F := I (by simp [T])
  have dF : d ∈ F := I (by simp [T])
  have iF : y i ∈ F := I (by simp [T])
  have df := (BT _ _ D (fun _ m => I (by simp [T, m]))).trans_lt (D.mono _ dF _ aF da)
  have fw := JT _ _ D (fun _ m => I (by simp [T, m]))
  have ft : f w ≤ t := by
    have W : f w ≤ f (y i) := WY.eq_or_lt.elim (fun h => (congrArg f h).le)
      (fun h => (D.mono _ wF _ iF h).le)
    exact (W.trans_eq (D.pin _ s.le iF)).trans ((e.shape.le _ s.le).trans Y)
  have Pos : PosCopy (x n) (x 0) F f := ⟨D.mono, D.fix, D.bound, D.keep⟩
  exact skip_long_pin_no_lower_copy hreg M AJ Long K.lt H.lt Pos aF wF (I (by simp [T])) cF
    df fa fw ft ((D.bound _ cF).trans_le (e.shape.le _ le_rfl) |>.trans V)

#print axioms ProtectedBelow.at_limit_geometry
#print axioms unpassed_path_requires_interior_from
#print axioms skip_interior_roof_exact

end LogicUnity.CrossRepo.JointPinsClosure
