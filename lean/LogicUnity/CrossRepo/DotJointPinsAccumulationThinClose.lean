import LogicUnity.CrossRepo.DotJointPinsAccumulationThinStops

/-! Generalized skip close: no finite active-base tests are required below the cutoff. -/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {n : ℕ} {m s : Ω} {x y z : ℕ → Ω}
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

theorem thin_skip_actual_move_marks
    (PB : ThinProtectedBelow (o) d r₀ t δ) (Rj : r₀ ≤ j) (Cap : κ ≤ δ) (D : ChainActive (o) d p)
    (Rows : RowsFrom (o) d r₀ j t κ)
    (H : ActualMove (o) d p j t κ n i x y) {v : Ω} (V : v ≤ x i)
    (M : AnyMotion (o) d v) (R : Reach v (y i)) : SourceMark d v n x y := by
  have rx : r₀ ≤ x i := PB.later_move Rj Cap D.low H
  have rv : r₀ ≤ v := PB.source_above (rx.trans H.move.le) M.choose_spec.1 R
  have VJ := V.trans_lt H.left
  have S := no_step_of_reach R (V.trans_lt H.move)
  rcases Rows _ rv VJ S M H.row H.bound H.index (reach_le R) H.inside R H.baseMarked with
    ⟨Mk, _⟩ | Esc
  · exact Mk
  obtain ⟨a, L, P, N⟩ := Esc.unmarked
  exact (H.noEscape ⟨Esc.step, Esc.active, a, L.trans VJ.le, P, N⟩).elim

theorem thin_skip_compatible_control_mark
    (PB : ThinProtectedBelow (o) d r₀ t δ) (Rows : RowsFrom (o) d r₀ j t κ)
    (Rp : r₀ ≤ p) (PJ : p < j) (G : Compatible d r p) (Act : AnyMotion (o) d r)
    (e : E n x y) (V : y n < κ) (s : i < n) (R : Reach p (y i)) (Y : y i ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y) :
    Marked (Response n x y E E) (y n) r r := by
  rcases G.le.eq_or_lt with rfl | L
  · exact Mark.here
  have rr : r₀ ≤ r := PB.source_above Rp Act.choose_spec.1 G.reach
  exact control_marked hreg G (Rows _ rr (L.trans PJ) (no_step_of_reach G.reach L) Act)
    e V s Y R Md Mark

/-! ### Lifted LocalHorizon -/

theorem thin_skip_parent_exact_first_class_horizon
    (U : QuietObstruction q d t δ) (PB : ThinProtectedBelow (o) d r₀ t δ) (Jκ : j < κ) (Yroof : j ≤ y n)
    (Rv : r₀ ≤ v) (Pv : p < v) (Vj : v < j) (Bv : b < v)
    (M : AnyMotion (o) d v) (NC : ¬ReachCofinal v v)
    (Top : IsGreatest {z | Reach v z} l) (V : v < l) (Lj : l < j) (Lt : l ≤ t)
    (Room : ∀ z, p < z → z ≤ v → ∀ w, Reach z w → w < j)
    (First : ∀ a, p < a → PinnedFrom d a v → ¬IsGreatest {z | Reach a z} l)
    (Rows : RowsFrom (o) d r₀ j t κ)
    (Root : ∀ z, Compatible d z v → AnyMotion (o) d z → LocalMarker d z n x y)
    (Past : ∀ z ≤ p, PinnedFrom d z v → z ≤ b)
    (CapTest : ParentTest d p n x y (fun f => f d ≤ p ∧ f b ≤ p))
    (Old : ∀ a, p < a → PinnedFrom d a v → ∀ l, IsGreatest {z | Reach a z} l →
      ParentTest d p n x y (fun f => l ≤ f l)) :
    ParentTest d p n x y (fun f => l ≤ f l) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Rvl : Reach v l := Top.1
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder v
  have KL := le_of_not_gt (K.2 V)
  obtain ⟨roof, Kroof⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨F, FL, FT⟩ := max_level hreg ((botElem_le hreg _).trans_lt M.choose_spec.1) Top
  have vRow := Rows _ Rv Vj (no_step_of_reach Rvl V) M
  obtain ⟨Pack, _⟩ := PB.repair hreg U Rv Vj M K KL Rvl Lt (Lj.trans Jκ) vRow Rows
    (c := roof) F FL
  let O := Pack.test.filter (NeedsPin d v)
  have Orig (a) (m : a ∈ O) : PinnedFrom d a v :=
    ((Finset.mem_filter.mp m).2).elim id (fun R => (NC R.2).elim)
  let OH := O.filter (p < ·)
  have ProofTop (a) (m : a ∈ OH) : ∃ l, IsGreatest {z | Reach a z} l :=
    bounded_reach_top (fun w R =>
      (Room a (Finset.mem_filter.mp m).2 (Orig a (Finset.mem_filter.mp m).1).lt.le w R).le)
  let Tl := fun a => if h : a ∈ OH then (ProofTop _ h).choose else l
  have TT (a) (m : a ∈ OH) : IsGreatest {z | Reach a z} (Tl a) := by
    simpa only [Tl, dif_pos m] using (ProofTop _ m).choose_spec
  have Hi (a) (m : a ∈ OH) : l < Tl a := by
    have Pin := Orig _ (Finset.mem_filter.mp m).1
    exact ((TT _ m).2 (reach_trans Pin.reach Rvl)).lt_of_ne (fun E =>
      First _ (Finset.mem_filter.mp m).2 Pin (E.symm ▸ TT _ m))
  have Tj (a) (m : a ∈ OH) : Tl a < j :=
    Room _ (Finset.mem_filter.mp m).2 (Orig _ (Finset.mem_filter.mp m).1).lt.le _ (TT _ m).1
  let Marks := insert v (Pack.guard ∪ O)
  have Mark (a) (m : a ∈ Marks) : ParentTest d p n x y (fun f => a ≤ f a) := by
    rcases Finset.mem_insert.mp m with rfl | m
    · exact ParentTest.of_local (Root _ (Compatible.refl _ _) M)
    rcases Finset.mem_union.mp m with m | m
    · obtain ⟨A, M'⟩ := Pack.guard_sound _ m
      exact ParentTest.of_local (Root _ A M')
    exact ParentTest.of_local (Root _ (Compatible.origin hreg (Orig _ m)) ((Orig _ m).above hreg M))
  obtain ⟨Controls, CL, CT⟩ := (CapTest.and (simultaneous_parent_tests Mark)).and
    (simultaneous_parent_tests (S := OH) (fun a A => Old _ (Finset.mem_filter.mp A).2
      (Orig _ (Finset.mem_filter.mp A).1) _ (TT _ A)))
  let Test := {o, d, v, k, l} ∪ Pack.test
  have TL (z) (m : z ∈ Test) : z ≤ l := by
    simp only [Test, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl) | m
    exacts [botElem_le hreg _, M.choose_spec.1.le.trans V.le, V.le, KL, le_rfl,
      (Pack.test_range _ m).elim (FL _) (fun h => h.trans KL)]
  let G₀ := Test ∪ (Controls ∪ (OH.image Tl ∪ {b}))
  have GJ (z) (m : z ∈ G₀) : z < y n := by
    simp only [G₀, Finset.mem_union, Finset.mem_singleton] at m
    rcases m with m | m | m | rfl
    · exact (TL _ m).trans_lt (Lj.trans_le Yroof)
    · exact CL _ m
    · obtain ⟨a, ma, ea⟩ := Finset.mem_image.mp m
      exact ea ▸ ((Tj _ ma).trans_le Yroof)
    exact (Bv.trans (Vj.trans_le Yroof))
  refine ⟨G₀, GJ, ?_⟩
  intro G f Resp P I Eq
  apply le_of_not_gt
  intro D
  obtain ⟨⟨⟨FD, Fb⟩, Marks'⟩, High⟩ := CT Resp P (fun _ m => I (by simp [G₀, m])) Eq
  have TG : Test ⊆ G := Finset.subset_union_left.trans I
  have TP : Pack.test ⊆ Test := Finset.subset_union_right
  have FG : F ⊆ Test := Pack.contains.trans TP
  have Pos := P.restrict TG
  have lT : l ∈ Test := by simp [Test]
  have vT : v ∈ Test := by simp [Test]
  have dT : d ∈ Test := by simp [Test]
  have kT : k ∈ Test := by simp [Test]
  have FH (z) (m : z ∈ Test) : f z ≤ l := ((TL _ m).eq_or_lt.elim
    (fun e => (congrArg f e).le) (fun e => (Pos.mono _ m _ lT e).le)).trans D.le
  have Fv := Marks' _ (Finset.mem_insert_self _ _)
  have dv := FD.trans_lt Pv
  have RD : Reach (f d) v := (show Reach (f d) (f v) from Pos.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower M.choose_spec.1.le (V.le.trans Lt))
    (fun _ _ => ⟨dT, vT⟩)).lower dv.le Fv
  obtain ⟨g, Norm, Gd, GB, Eq⟩ := local_normalize_bottom_of_anchor_copy hreg U M V.le (Lj.trans Jκ) Lt RD dv
    (PB.rows_before Rows Rv Vj.le) Pos (by simp [Test]) dT TL FH
  have Gv := Fv.trans_eq (Eq _ M.choose_spec.1).symm
  have Gk := le_of_not_gt (K.2 (Gv.trans_lt (Norm.mono _ vT _ kT K.lt)))
  have Guard (a) (m : a ∈ Pack.guard) : a ≤ g a :=
    (Marks' _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq
      (Eq _ (Pack.guard_sound _ m).2.choose_spec.1).symm
  have Origins (a) (m : a ∈ O) :
      a ≤ g a ∧ (a < g a → PinnedFrom d a (g a)) ∧ SourceRow (o) d (g a) t κ := by
    have Pin := Orig _ m
    have aT := TP (Finset.mem_filter.mp m).1
    have A' := Marks' _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ m))
    have E := Eq _ Pin.low
    have Ga := A'.trans_eq E.symm
    have dl := Pin.low.trans_le Ga
    have Rv' : f a < v ∧ Reach (f a) v := by
      by_cases H : p < a
      · have hm : a ∈ OH := Finset.mem_filter.mpr ⟨m, H⟩
        have L' := High _ hm
        have Ra : Reach (f a) (f (Tl a)) := P.keep _ _ _
          (show Reach a (Tl a) from (TT _ hm).1)
          (fun _ _ => ⟨TG aT, I (by simp [G₀, Finset.mem_image_of_mem Tl hm])⟩)
        have Fa : f a < v := by
          apply lt_of_not_ge
          intro H
          exact (Hi _ hm).not_ge (Top.2 (reach_trans (Rvl.lower H (FH _ aT))
            (Ra.lower ((FH _ aT).trans (Hi _ hm).le) L')))
        exact ⟨Fa, Ra.lower Fa.le (V.le.trans ((Hi _ hm).le.trans L'))⟩
      have AB := Past _ (le_of_not_gt H) Pin
      have bG : b ∈ G := I (by simp [G₀])
      have Z := AB.eq_or_lt.elim (fun E => (congrArg f E).le)
        (fun E => (P.mono _ (TG aT) _ bG E).le)
      have Fa := (Z.trans Fb).trans_lt Pv
      have Ra : Reach (f a) (f v) := Pos.keep _ _ _ Pin.reach
        (fun _ _ => ⟨aT, vT⟩)
      exact ⟨Fa, Ra.lower Fa.le Fv⟩
    have Gf := E.trans_lt Rv'.1
    have Rg : Reach (g a) v := E.symm ▸ Rv'.2
    have rga : r₀ ≤ g a := PB.source_above Rv dl Rg
    exact ⟨Ga, fun h => Pin.trim hreg h Rg,
      Rows _ rga (Gf.trans Vj) (no_step_of_reach Rg Gf)
        ((ChainActive.before hreg (.inr M) Rg dl.le).resolve_left dl.ne')⟩
  let f' := restoreThrough k g
  have Z : PosCopy (x n) v F f' := by
    refine ⟨fun _ m _ n h => restore_order Norm.mono kT Gk _ (FG m) _ (FG n) h,
      fun _ _ h => if_pos (h.le.trans K.le), ?_, ?_⟩
    · intro a m
      rcases le_or_gt a k with L | L
      · exact (show f' a = a from if_pos L).trans_lt (L.trans_lt (Gk.trans_lt (Norm.bound _ kT)))
      exact (show f' a = g a from if_neg L.not_ge).trans_lt (Norm.bound _ (FG m))
    intro n x y e On
    exact Pack.preserve (Norm.restrict TP) (fun _ m => GB _ (TP m)) Gd Guard
      (fun a m Need => let T := Origins a (Finset.mem_filter.mpr ⟨m, Need⟩); ⟨T.1, T.2.1⟩)
      (fun a m Need => (Origins a (Finset.mem_filter.mpr ⟨m, Need⟩)).2.2)
      e On ((FL _ (On _ le_rfl).2).trans_lt Kroof.lt)
  rcases KL.eq_or_lt with E | Lk
  · have H := Gk.trans_eq (Eq _ (M.choose_spec.1.trans K.lt)); exact D.not_ge (E ▸ H)
  have MarkLast := FT _ (fun _ m => m) _ _ _ Z (fun _ _ h => if_pos (h.trans K.le))
  have Last : l ≤ f l := MarkLast.trans_eq
    ((show f' l = g l from if_neg Lk.not_ge).trans (Eq _ (M.choose_spec.1.trans V)))
  exact D.not_ge Last

theorem thin_skip_exact_parent_protects_reached_horizons
    (U : QuietObstruction q d t δ) (PB : ThinProtectedBelow (o) d r₀ t δ) (Cap : κ ≤ δ)
    (A : ReachParent p j) (D : ChainActive (o) d p) (Rj : r₀ ≤ j) (B : j ≤ t)
    (Rows : RowsFrom (o) d r₀ j t κ)
    (H : ActualMove (o) d p j t κ n i x y) :
    ∀ v, p < v → v ≤ x i → Reach v (y i) → AnyMotion (o) d v →
      ∀ l, IsGreatest {z | Reach v z} l → ParentTest d p n x y (fun f => l ≤ f l) := by
  classical
  have rx : r₀ ≤ x i := PB.later_move Rj Cap D.low H
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro PV VX R M l Top
    have rv : r₀ ≤ v := PB.source_above (rx.trans H.move.le) M.choose_spec.1 R
    have Vj := VX.trans_lt H.left
    have Vl := (VX.trans_lt H.move).trans_le (Top.2 R)
    obtain ⟨roof, _, CJ, Room⟩ := A.room PV Vj
    have Lj := (Room _ PV le_rfl _ Top.1).trans_lt CJ
    by_cases Shared : ∃ z, p < z ∧ z < v ∧ Compatible d z v ∧ IsGreatest {w | Reach z w} l
    · obtain ⟨z, PZ, ZV, C, T⟩ := Shared
      have Dz := D.low.trans_lt PZ
      have Mz := (ChainActive.before hreg (.inr M) C.reach Dz.le).resolve_left Dz.ne'
      exact ih _ ZV PZ (ZV.le.trans VX) (reach_trans C.reach R) Mz _ T
    have NC : ¬ReachCofinal v v := by
      intro Q
      have Room' (z) (Dz : d < z) (ZV : z ≤ v) (w) (W : Reach z w) :=
        U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans Dz).le
          (ZV.trans (Vj.le.trans B))) W)
      obtain ⟨cut, _, CV, Tail⟩ := final_top_class hreg Top Room' M.choose_spec.1
      obtain ⟨z, L, ZV, Rz, _, Inh⟩ := compatible_child_cofinal hreg U (Vj.le.trans B) M Q _ (max_lt PV CV)
      exact Shared ⟨z, (le_max_left _ _).trans_lt L, ZV, ⟨ZV.le, Rz, Inh⟩,
        Tail _ ((le_max_right _ _).trans_lt L) Rz⟩
    have CapTest : ParentTest d p n x y (fun f => f d ≤ p ∧ f p ≤ p) := by
      let F : Finset Ω := {d, p}
      refine ⟨F, ?_, ?_⟩
      · intro z m
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at m
        rcases m with rfl | rfl
        exacts [(D.low.trans_lt PV).trans (Vj.trans_le H.roof), PV.trans (Vj.trans_le H.roof)]
      intro G f Resp Pos I Eq
      refine ⟨?_, Eq.le⟩
      rcases D.low.eq_or_lt with E | E
      · exact ((congrArg f E).trans Eq).le
      exact ((Pos.mono _ (I (by simp [F])) _ (I (by simp [F])) E).trans_eq Eq).le
    have Root (z) (C : Compatible d z v) (Z : AnyMotion (o) d z) : LocalMarker d z n x y :=
      ordinary_mark_implies_local (thin_skip_actual_move_marks hreg PB Rj Cap D Rows H
        (C.le.trans VX) Z (reach_trans C.reach R)).here
    exact thin_skip_parent_exact_first_class_horizon hreg U PB (H.roof.trans_lt H.bound) H.roof rv PV Vj PV M NC Top Vl Lj (Lj.le.trans B)
      (fun _ P L _ R => (Room _ P L _ R).trans_lt CJ)
      (fun a Pa P T => Shared ⟨a, Pa, P.lt, Compatible.origin hreg P, T⟩)
      Rows Root (fun _ L _ => L) CapTest
      (fun a Pa P L T => ih _ P.lt Pa (P.lt.le.trans VX) (reach_trans P.reach R)
        (P.above hreg M) _ T)

theorem thin_skip_exact_parent_protects_landing_source
    (U : QuietObstruction q d t δ) (PB : ThinProtectedBelow (o) d r₀ t δ) (Cap : κ ≤ δ)
    (A : ReachParent p j) (D : ChainActive (o) d p) (Rj : r₀ ≤ j) (B : j ≤ t)
    (Rows : RowsFrom (o) d r₀ j t κ)
    (H : ActualMove (o) d p j t κ n i x y)
    (PM : p ≤ m) (M : ChainActive (o) d m) (MX : m ≤ x i)
    (XR : x i < r) (Mr : ReachParent m r) (RY : Reach r (y i)) :
    ParentTest d p n x y (fun f => f m = m) := by
  classical
  rcases PM.eq_or_lt with E | PM
  · subst m
    exact ⟨∅, by simp, fun {_ _} _ _ _ Eq => Eq⟩
  have Mm := M.resolve_left (D.low.trans_lt PM).ne'
  have Mj := MX.trans_lt H.left
  have YM := reach_trans Mr.reach RY
  obtain ⟨roof, _, CJ, Room⟩ := A.room PM Mj
  obtain ⟨l, Top⟩ := bounded_reach_top (fun w R => ((Room _ PM le_rfl _ R).trans_lt CJ).le)
  have Lj := (Room _ PM le_rfl _ Top.1).trans_lt CJ
  have Ly := Top.2 YM
  have Mark := (thin_skip_actual_move_marks hreg PB Rj Cap D Rows H MX Mm YM).here
  obtain ⟨F, FL, FT⟩ := (thin_skip_exact_parent_protects_reached_horizons hreg U PB Cap A D Rj B Rows H
    _ PM MX YM Mm _ Top).and (ParentTest.of_local (p := p) (ordinary_mark_implies_local Mark))
  let G := {m, l, y i} ∪ F
  refine ⟨G, ?_, ?_⟩
  · intro z a
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at a
    rcases a with (rfl | rfl | rfl) | a
    exacts [Mj.trans_le H.roof, Lj.trans_le H.roof, H.row.shape.right _ _ H.index le_rfl, FL _ a]
  intro S f Resp Pos I Eq
  have ⟨Hl, Hm⟩ := FT Resp Pos (Finset.subset_union_right.trans I) Eq
  have Xm := (Pos.mono _ (I (by simp [G])) _ (I (by simp [G]))
    (MX.trans_lt H.move)).trans_eq (Resp.pin _ H.index.le (I (by simp [G])))
  have Rl : Reach (f m) (f l) := Pos.keep _ _ _ (show Reach m l from Top.1)
    (fun _ _ => ⟨I (by simp [G]), I (by simp [G])⟩)
  have Rr := Rl.lower (Xm.trans XR).le ((reach_le RY).trans (Ly.trans Hl))
  exact le_antisymm (le_of_not_gt fun g => Mr.gap _ g (Xm.trans XR) Rr) Hm

/-! ### Lifted LocalPrefix -/

theorem thin_skip_exact_active_support_excludes_prefix_crossing
    {m : Ω} (U : QuietObstruction q d t δ) (PB : ThinProtectedBelow (o) d r₀ t δ)
    (Rm : r₀ ≤ m) (M : AnyMotion (o) d m) (Mj : m < j) (K : m ⋖ k)
    (Rows : RowsFrom (o) d r₀ j t κ)
    (H : ActualMove (o) d p j t κ n i x y)
    (MX : m ≤ x i) (MY : Reach m (y i)) (MarkM : SourceMark d m n x y)
    (Support : ExactSupport d m n x y)
    (AK : a ≤ k) (LX : x i ≤ l) (LY : l < y i) :
    ¬PrefixLevel a l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rintro ⟨F, FL, Pin⟩
  have PK : k < x i := by
    apply lt_of_not_ge
    intro X
    have Layer := ((FiniteLayer.base m).next K).lower MX X
    exact H.move.ne (marked_finite H.row MarkM.here H.index.le Layer)
  have KL := PK.trans_le LX
  have PL := K.lt.le.trans KL.le
  have Rl := MY.lower PL LY.le
  have LT := LY.le.trans H.inside
  have Lκ := LY.trans ((H.row.shape.right _ _ H.index le_rfl).trans H.bound)
  have D : ChainActive (o) d m := .inr M
  have PRow := Rows _ Rm Mj (no_step_of_reach MY (MX.trans_lt H.move)) M
  obtain ⟨c, LC⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨Packet⟩ := PB.repair_standard hreg U Rm Mj M K KL.le Rl LT Lκ PRow Rows (c := c) F FL
  let Anc := Packet.test.filter (NeedsPin d m)
  let Marks := insert m (Packet.guard ∪ Anc)
  have Mark (v) (V : v ∈ Marks) : Marked (Response n x y E E) (y n) v v := by
    rcases Finset.mem_insert.mp V with rfl | V
    · exact MarkM.here
    rcases Finset.mem_union.mp V with V | V
    · obtain ⟨Cp, Act⟩ := Packet.guard_sound _ V
      exact thin_skip_compatible_control_mark hreg PB Rows Rm Mj Cp Act H.row H.bound H.index MY H.inside
        H.baseMarked MarkM
    rcases (Finset.mem_filter.mp V).2 with Pin | ⟨rfl, _⟩
    · exact MarkM.prior _ Pin
    · exact MarkM.here
  obtain ⟨W, WL, WT⟩ := simultaneous_mark_support Marks Mark
  let F₀ := {o, d, m, k, l} ∪ Packet.test
  let G := F₀ ∪ ({y i} ∪ W)
  have F₀L (z) (m : z ∈ F₀) : z ≤ l := by
    simp only [F₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl) | m
    exacts [botElem_le hreg _, D.low.trans PL, PL, KL.le, le_rfl,
      (Packet.test_range _ m).elim (FL _) (fun H => H.trans KL.le)]
  have Roof := H.row.shape.right _ _ H.index le_rfl
  obtain ⟨f, R, Pos, Fd, FP⟩ := Support G (by
    intro z m
    simp only [G, Finset.mem_union, Finset.mem_singleton] at m
    rcases m with m | rfl | m
    exacts [(F₀L _ m).trans_lt (LY.trans Roof), Roof, WL _ m])
  have Sub : F₀ ⊆ G := Finset.subset_union_left
  have PackSub : Packet.test ⊆ F₀ := Finset.subset_union_right
  have FSub : F ⊆ F₀ := Packet.contains.trans PackSub
  have d0 : d ∈ F₀ := by simp [F₀]
  have p0 : m ∈ F₀ := by simp [F₀]
  have k0 : k ∈ F₀ := by simp [F₀]
  have l0 : l ∈ F₀ := by simp [F₀]
  have o0 : o ∈ F₀ := by simp [F₀]
  have yG : y i ∈ G := by simp [G]
  have Mk := WT _ _ R (fun _ m => by simp [G, m])
  have Fy := R.pin _ H.index.le yG
  have SmallL := (Pos.mono _ (Sub l0) _ yG LY).trans_eq Fy
  have FL' (z) (m : z ∈ F₀) : f z ≤ l := by
    rcases (F₀L _ m).eq_or_lt with E | E
    · exact E.symm ▸ SmallL.le.trans LX
    exact ((Pos.mono _ (Sub m) _ (Sub l0) E).trans SmallL).le.trans LX
  have FDp := (Pos.mono _ (Sub d0) _ (Sub p0) M.choose_spec.1).trans_eq FP
  have Rd : Reach (f d) m := FP ▸ Pos.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower D.low (MX.trans (H.move.le.trans H.inside)))
    (fun _ _ => ⟨Sub d0, Sub p0⟩)
  obtain ⟨g, Norm, Gde, GB, Eq⟩ : ∃ g, PosCopy (x n) d F₀ g ∧ g d = d ∧
      (∀ z ∈ F₀, g z ≤ l) ∧ (∀ z, d < z → g z = f z) := by
    rcases Fd.eq_or_lt with E | E
    · exact ⟨f, Pos.restrict Sub, E.symm, FL', fun _ _ => rfl⟩
    have M' := (ChainActive.before hreg D Rd E.le).resolve_left E.ne'
    have rfd : r₀ ≤ f d := PB.source_above Rm E Rd
    have FJ := FDp.trans Mj
    have Row := Rows _ rfd FJ (no_step_of_reach Rd FDp) M'
    have Norm := local_normalize_stop_base hreg U Lκ
      ((U.limit.reach hreg U.lt.le).2.lower (D.low.trans PL) LT) LT
      (Pos.restrict Sub) o0 d0 F₀L FL' M' Row
    exact ⟨restoreThrough d f, Norm, if_pos le_rfl, fun z m => by
      unfold restoreThrough
      split
      exacts [F₀L _ m, FL' _ m], fun _ L => if_neg L.not_ge⟩
  have Gp := (Eq _ M.choose_spec.1).trans FP
  have GK := le_of_not_gt (K.2 ((Gp.ge).trans_lt (Norm.mono _ p0 _ k0 K.lt)))
  have Guard (z) (m : z ∈ Packet.guard) : z ≤ g z :=
    (Mk _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq
      (Eq _ (Packet.guard_sound _ m).2.choose_spec.1).symm
  have Images (z) (mem : z ∈ Packet.test) (N : NeedsPin d m z) :
      z ≤ g z ∧ (z < g z → PinnedFrom d z (g z)) ∧ SourceRow (o) d (g z) t κ := by
    rcases N with Pin | ⟨rfl, _⟩
    · have zd := Pin.low
      have E := Eq _ zd
      have Zp := ((Pos.mono _ (Sub (PackSub mem)) _ (Sub p0) Pin.lt).trans_eq FP)
      have PZ := Mk _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem, .inl Pin⟩)))
      have RZ : Reach (f z) m := FP ▸ Pos.keep _ _ _ Pin.reach (fun _ _ => ⟨Sub (PackSub mem), Sub p0⟩)
      have GA := PZ.trans_eq E.symm
      have Rg := E.symm ▸ RZ
      have gp := E.trans_lt Zp
      have rgz : r₀ ≤ g z := PB.source_above Rm (zd.trans_le GA) Rg
      exact ⟨GA, fun h => Pin.trim hreg h Rg,
        Rows _ rgz (gp.trans Mj) (no_step_of_reach Rg gp)
          ((ChainActive.before hreg D Rg (zd.le.trans GA)).resolve_left (zd.trans_le GA).ne')⟩
    exact ⟨Gp.ge, fun L => (L.ne Gp.symm).elim, Gp.symm ▸ PRow⟩
  let g' := restoreThrough k g
  have Z : PosCopy (x n) k F g' := by
    refine ⟨fun _ m _ w h => restore_order Norm.mono k0 GK _ (FSub m) _ (FSub w) h,
      fun _ _ h => if_pos h.le, ?_, ?_⟩
    · intro z m
      rcases le_or_gt z k with L | L
      · exact (show g' z = z from if_pos L).trans_lt (L.trans_lt (GK.trans_lt (Norm.bound _ k0)))
      exact (show g' z = g z from if_neg L.not_ge).trans_lt (Norm.bound _ (FSub m))
    intro n x y e On
    exact Packet.preserve (Norm.restrict PackSub) (fun _ m => GB _ (PackSub m)) Gde Guard
      (fun z m Need => ⟨(Images _ m Need).1, (Images _ m Need).2.1⟩)
      (fun z m Need => (Images _ m Need).2.2) e On ((FL _ (On _ le_rfl).2).trans_lt LC.lt)
  have LL := Pin F (fun _ m => m) _ _ _ Z (fun _ _ L => if_pos (L.trans AK))
  have Lg : g' l = f l := (if_neg KL.not_ge : restoreThrough k g l = g l).trans
    (Eq _ (M.choose_spec.1.trans (K.lt.trans KL)))
  exact LX.not_gt ((LL.trans_eq Lg).trans_lt SmallL)

theorem thin_skip_actual_move_cannot_cross_prefix_through_d
    (U : QuietObstruction q d t δ) (PB : ThinProtectedBelow (o) d r₀ t δ) (Cap : κ ≤ δ)
    (A : ReachParent p j) (D : ChainActive (o) d p) (Rj : r₀ ≤ j) (B : j ≤ t)
    (Earlier : EarlierSourceGeometryFrom (o) d r₀ j t κ)
    (Rows : RowsFrom (o) d r₀ j t κ)
    (H : ActualMove (o) d p j t κ n i x y)
    (DA : a ≤ d) (LX : x i ≤ l) (LY : l < y i) :
    ¬PrefixLevel a l := by
  classical
  rintro ⟨F, FL, Pin⟩
  obtain ⟨T, TL, TT⟩ := thin_skip_geometry_stops hreg U PB (H.roof.trans_lt H.bound) A D Rj B Earlier Rows
    H.parent H.left H.roof H.openRoof
  let F₀ := {o, d, l} ∪ F
  let G := F₀ ∪ ({y i} ∪ T)
  have DL := D.low.trans (H.parent.trans LX)
  have LT := LY.le.trans H.inside
  have Lκ := LY.trans ((H.row.shape.right _ _ H.index le_rfl).trans H.bound)
  have Roof := H.row.shape.right _ _ H.index le_rfl
  have F₀L (z) (m : z ∈ F₀) : z ≤ l := by
    simp only [F₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl) | m
    exacts [botElem_le hreg _, DL, le_rfl, FL _ m]
  obtain ⟨f, R, Pos, Fd⟩ := U.local_respond H.row (H.bound.trans_le Cap) H.index
    (DL.trans LY.le) H.inside H.baseMarked G (by
      intro z m
      simp only [G, Finset.mem_union, Finset.mem_singleton] at m
      rcases m with m | rfl | m
      exacts [(F₀L _ m).trans_lt (LY.trans Roof), Roof, TL _ m])
  have JG : F₀ ⊆ G := Finset.subset_union_left
  have d0 : d ∈ F₀ := by simp [F₀]
  have o0 : o ∈ F₀ := by simp [F₀]
  have l0 : l ∈ F₀ := by simp [F₀]
  have yG : y i ∈ G := by simp [G]
  have FX := R.pin _ H.index.le yG
  have SmallL := (Pos.mono _ (JG l0) _ yG LY).trans_eq FX
  have Bounds (z) (m : z ∈ F₀) : f z ≤ l := by
    rcases (F₀L _ m).eq_or_lt with E | E
    · exact E.symm ▸ SmallL.le.trans LX
    exact ((Pos.mono _ (JG m) _ (JG l0) E).trans SmallL).le.trans LX
  have ReachD := (U.limit.reach hreg U.lt.le).2
  have Rf : Reach (f d) (x i) := FX ▸ Pos.keep _ _ _ (ReachD.lower (DL.trans LY.le) H.inside)
    (fun _ _ => ⟨JG d0, yG⟩)
  have Fp := TT (fun _ m => by simp [G, m]) Pos Rf
  have Rp := Rf.lower Fp H.parent
  have FJ := Fp.trans_lt A.lt
  have Rj' := reach_trans Rp A.reach
  have Normal : PosCopy (x n) d F₀ (restoreThrough d f) := by
    rcases Fd.eq_or_lt with E | E
    · have Q := Pos.restrict JG
      have Eq (z) (m : z ∈ F₀) : f z = restoreThrough d f z := by
        rcases lt_trichotomy z d with LO | rfl | HI
        · exact (Q.fix _ m LO).trans (if_pos LO.le).symm
        · exact E.symm.trans (if_pos le_rfl).symm
        exact (if_neg HI.not_ge).symm
      refine ⟨fun z m w W H => (Eq _ m).symm.trans_lt ((Q.mono _ m _ W H).trans_eq (Eq _ W)),
        fun _ _ H => if_pos H.le, fun z m => (Eq z m).symm.trans_lt (Q.bound _ m), ?_⟩
      intro n x y e On
      exact (Q.keep _ _ _ e On).congr (fun i I => Eq _ (On _ I).1) (fun i I => Eq _ (On _ I).2)
    have M := (ChainActive.before hreg D Rp E.le).resolve_left E.ne'
    have rfd : r₀ ≤ f d := PB.source_above Rj E Rj'
    exact local_normalize_stop_base hreg U Lκ (ReachD.lower DL LT) LT (Pos.restrict JG)
      o0 d0 F₀L Bounds M (Rows _ rfd FJ (no_step_of_reach Rj' FJ) M)
  have LL := Pin _ Finset.subset_union_right _ _ _ Normal
    (fun _ m z => if_pos (z.trans DA))
  have Dl : d < l := D.low.trans_lt (H.parent_strict.trans_le LX)
  have Ll' : l ≤ f l := LL.trans_eq (if_neg Dl.not_ge : restoreThrough d f l = f l)
  exact LX.not_gt (Ll'.trans_lt SmallL)

/-! ### Lifted LocalRise -/

section

variable (U : QuietObstruction q d t δ) (PB : ThinProtectedBelow (botElem hreg) d r₀ t δ) (Cap : κ ≤ δ)
  (A : ReachParent p j) (D : ChainActive (botElem hreg) d p) (Rj : r₀ ≤ j) (B : j ≤ t)
  (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometryFrom (botElem hreg) d r₀ j t κ)
  (Rows : RowsFrom (botElem hreg) d r₀ j t κ)
  (H : ActualMove (botElem hreg) d p j t κ n i x y)

include hreg U PB Cap A D Rj B J Early H in
theorem thin_skip_internal_landing (Y : y i < j) :
    ∃ a, p ≤ a ∧ ChainActive (o) d a ∧ a ≤ x i ∧ ReachParent a (y i) ∧ Step (y i) := by
  classical
  have rx : r₀ ≤ x i := PB.later_move Rj Cap D.low H
  obtain ⟨r, ⟨XR, RY⟩, Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {r | x i < r ∧ Reach r (y i)} ⟨y i, H.move, reach_refl _⟩
  have PX := H.parent.trans_lt XR
  have PR := H.reach.lower PX.le (reach_le RY)
  have N : ¬ReachCofinal r r := by
    intro Q
    obtain ⟨a, Xa, AR, R⟩ := Q _ XR
    exact Min _ ⟨Xa, reach_trans R RY⟩ AR
  obtain ⟨a, Pa, Ar⟩ := reach_parent_of_gap hreg PR PX N
  have Ax := le_of_not_gt (fun X => Min _ ⟨X, reach_trans Ar.reach RY⟩ Ar.lt)
  have M : ChainActive (o) d a := by
    rcases split_actual_input hreg U A D B Pa (Ax.trans_lt H.left) with W | ⟨v, b, Pv, Mv, Vb, Rb, Nb⟩
    · exact W
    have R := reach_trans Rb (reach_trans Ar.reach RY)
    have bX := (reach_le Rb).trans Ax
    have Bj := bX.trans_lt H.left
    have Db := Mv.low.trans_lt Vb.lt
    have rb : r₀ ≤ b := PB.source_above (rx.trans H.move.le) Db R
    obtain ⟨l, G⟩ := Early _ rb Bj (no_step_of_reach R (bX.trans_lt H.move)) _ Mv Vb
    have Lj : l < j := lt_of_not_ge fun W => A.gap _ (Pv.trans_lt Vb.lt) Bj
      ((show Reach b l from G.top.1).lower Bj.le W)
    exact (H.move.ne ((G.row.ordinary hreg Nb Db).local_quiet hreg U J Db Nb G.top
      (Lj.trans_le B) H.row H.bound (H.bound.trans_le Cap) H.index bX (G.top.2 R) (Lj.trans_le H.roof))).elim
  have rj := (reach_le RY).trans_lt Y
  have Sr : Step r := by
    by_contra N
    obtain ⟨_, G⟩ := Early _ (rx.trans XR.le) rj N _ M Ar
    rcases G.row H.row H.bound H.index (reach_le RY) H.inside RY H.baseMarked with ⟨_, E⟩ | Esc
    · exact H.move.ne (E _ H.index.le XR.le)
    obtain ⟨a, L, P, No⟩ := Esc.unmarked
    exact H.noEscape ⟨Esc.step, Esc.active, a, L.trans rj.le, P, No⟩
  have Eq := (reach_le RY).eq_or_lt.resolve_right (fun X => no_step_of_reach RY X Sr)
  exact ⟨a, Pa, M, Ax, Eq ▸ Ar, Eq ▸ Sr⟩

include hreg U PB Cap A D Rj B Rows H in
theorem thin_skip_exact_landing_of_parent (P : ExactSupport d p n x y)
    (pa : p ≤ a) (M : ChainActive (o) d a) (X : a ≤ x i) (R : ReachParent a (y i)) :
    ExactSupport d a n x y := by
  classical
  obtain ⟨W, WL, WT⟩ := thin_skip_exact_parent_protects_landing_source hreg U PB Cap A D Rj B Rows H
    pa M X H.move R (reach_refl _)
  intro F FL
  obtain ⟨f, Q, Z, T, E⟩ := P (W ∪ F) (fun _ h => (Finset.mem_union.mp h).elim (WL _) (FL _))
  have fa := WT Q Z Finset.subset_union_left E
  have I : F ⊆ W ∪ F := Finset.subset_union_right
  have Q' := Z.restrict I
  exact ⟨f, ⟨Q'.mono, fun _ m => Q.fix _ (I m), fun _ v m => Q.pin _ v (I m), Q'.bound, Q'.keep⟩, Q', T, fa⟩

include hreg U PB Cap A D Rj B Early Rows H in
theorem thin_skip_no_exact_landing (M : ChainActive (o) d a) (X : a ≤ x i)
    (R : ReachParent a r) (Y : r ≤ j) (W : x i < r) (L : r ≤ y i)
    (T : Reach a (y i)) (Exact : a ≠ d → ExactSupport d a n x y) : False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have rx : r₀ ≤ x i := PB.later_move Rj Cap D.low H
  have rr : r₀ ≤ r := rx.trans W.le
  obtain ⟨z, Xz, zr, P⟩ := thin_skip_levels_to_child hreg U PB (H.roof.trans_lt H.bound) Early Rows M R rr Y X W
  have zy := zr.trans_le L
  by_cases E : a = d
  · exact thin_skip_actual_move_cannot_cross_prefix_through_d hreg U PB Cap A D Rj B Early Rows H E.le Xz zy P
  have Ma := M.resolve_left E
  have ra : r₀ ≤ a := PB.source_above (rx.trans H.move.le) Ma.choose_spec.1 T
  have Q := thin_skip_actual_move_marks hreg PB Rj Cap D Rows H X Ma T
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder a
  exact thin_skip_exact_active_support_excludes_prefix_crossing hreg U PB ra Ma (X.trans_lt H.left)
    K Rows H X T Q (Exact E) K.le Xz zy P

include hreg U PB Cap A D Rj B J Early Rows H in
theorem thin_skip_no_exact_parent (P : ExactSupport d p n x y) : False := by
  rcases lt_or_ge (y i) j with Y | Y
  · obtain ⟨a, pa, M, X, R, _⟩ := thin_skip_internal_landing hreg U PB Cap A D Rj B J Early H Y
    exact thin_skip_no_exact_landing hreg U PB Cap A D Rj B Early Rows H M X R Y.le H.move le_rfl
      R.reach (fun _ => thin_skip_exact_landing_of_parent hreg U PB Cap A D Rj B Rows H P pa M X R)
  exact thin_skip_no_exact_landing hreg U PB Cap A D Rj B Early Rows H D H.parent A le_rfl H.left Y
    H.reach (fun _ => P)

include hreg U PB Cap A D Rj B J Early Rows H in
theorem thin_skip_parent_forced_rise :
    ∃ W : Finset Ω, (∀ z ∈ W, z < y n) ∧
      ∀ ⦃F f⦄, Response n x y E E F f → PosCopy (x n) d F f → W ⊆ F →
        d ≤ f d ∧ f d ≤ p ∧ p < f p ∧ f p < x i ∧ Reach (f p) (x i) := by
  classical
  have N : ¬ExactSupport d p n x y := thin_skip_no_exact_parent hreg U PB Cap A D Rj B J Early Rows H
  unfold ExactSupport at N
  push Not at N
  obtain ⟨F, FL, Fail⟩ := N
  obtain ⟨S₀, SL, ST⟩ := thin_skip_geometry_stops hreg U PB (H.roof.trans_lt H.bound) A D Rj B Early Rows
    H.parent H.left H.roof H.openRoof
  obtain ⟨X, XL, XT⟩ := H.baseMarked
  obtain ⟨Y, YL, YT⟩ := H.parentMarked.here
  let W := {d, p, y i} ∪ (F ∪ (S₀ ∪ (X ∪ Y)))
  have roof := H.row.shape.right _ _ H.index le_rfl
  have py := H.parent.trans_lt H.move
  have dy := D.low.trans_lt py
  refine ⟨W, ?_, ?_⟩
  · intro z m
    simp only [W, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl) | m | m | m | m
    exacts [dy.trans roof, py.trans roof, roof, FL _ m, SL _ m, XL _ m, YL _ m]
  intro G f R P I
  have dg : d ∈ G := I (by simp [W])
  have pg : p ∈ G := I (by simp [W])
  have yg : y i ∈ G := I (by simp [W])
  have fy := R.pin _ H.index.le yg
  have fd := XT _ _ R (fun _ m => I (by simp [W, m]))
  have fp := YT _ _ R (fun _ m => I (by simp [W, m]))
  have Rd : Reach (f d) (x i) := fy ▸ P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower dy.le H.inside) (fun _ _ => ⟨dg, yg⟩)
  have Rp : Reach (f p) (x i) := fy ▸ P.keep _ _ _ H.reach (fun _ _ => ⟨pg, yg⟩)
  have Stop := ST (fun _ m => I (by simp [W, m])) P Rd
  have Sub : F ⊆ G := fun _ m => I (by simp [W, m])
  have Q := P.restrict Sub
  have Resp : Response n x y E E F f :=
    ⟨Q.mono, fun _ m => R.fix _ (Sub m), fun _ h m => R.pin _ h (Sub m), Q.bound, Q.keep⟩
  exact ⟨fd, Stop, fp.lt_of_ne (fun e => Fail f Resp Q fd e.symm),
    (P.mono _ pg _ yg py).trans_eq fy, Rp⟩

include hreg U PB Cap A D Rj B J Early Rows H in
theorem thin_skip_surviving_parent_active : AnyMotion (o) d p := by
  obtain ⟨F, L, T⟩ := thin_skip_parent_forced_rise hreg U PB Cap A D Rj B J Early Rows H
  obtain ⟨f, R, P, _⟩ := U.local_respond H.row (H.bound.trans_le Cap) H.index
    (D.low.trans (H.parent.trans H.move.le)) H.inside H.baseMarked F L
  obtain ⟨_, v, g, _⟩ := T R P (fun _ m => m)
  exact D.resolve_left (fun e => g.not_ge ((congrArg f e).le.trans v))

include hreg U PB Cap A D Rj B J Early Rows H in
theorem thin_skip_first_pass_exists : ∃ r, FirstPass d p r n x y := by
  classical
  obtain ⟨W, WL, WT⟩ := thin_skip_parent_forced_rise hreg U PB Cap A D Rj B J Early Rows H
  have Pass : CanPass d p p n x y := by
    intro F L
    obtain ⟨f, R, P, FD⟩ := U.local_respond H.row (H.bound.trans_le Cap) H.index
      (D.low.trans (H.parent.trans H.move.le)) H.inside H.baseMarked (W ∪ F)
      (fun _ m => (Finset.mem_union.mp m).elim (WL _) (L _))
    exact ⟨f, restrict_positive_reply R P Finset.subset_union_right, P.restrict Finset.subset_union_right,
      FD, (WT R P Finset.subset_union_left).2.2.1⟩
  let X := {a | OriginOrSelf d p a ∧ CanPass d p a n x y}
  obtain ⟨a, ⟨O, Pa⟩, Min⟩ := (@wellFounded_lt Ω _ _).has_min X ⟨p, .inl rfl, Pass⟩
  refine ⟨a, O, Pa, fun v Pin W => Min _ ⟨.inr ?_, W⟩ Pin.lt⟩
  exact O.elim (fun e => e ▸ Pin) (fun P => pinned_trans hreg Pin P)

include hreg U PB Cap A D Rj B J Early Rows H in
theorem thin_skip_first_pass_reply (L : FirstPass d p r n x y) (F : Finset Ω)
    (FL : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      d ≤ f d ∧ f d ≤ p ∧ p ≤ f p ∧ p < f r ∧ f (y i) = x i ∧
      Reach (f r) (x i) ∧ f r < x i ∧
      (∀ z ∈ F, Compatible d z p → AnyMotion (o) d z → z ≤ f z) ∧
      (∀ z ∈ F, PinnedFrom d z r → f z ≤ p) := by
  classical
  obtain ⟨W, WL, WT⟩ := thin_skip_parent_forced_rise hreg U PB Cap A D Rj B J Early Rows H
  obtain ⟨T, TL, TT⟩ := L.cap F
  let Z := F.filter (fun z => Compatible d z p ∧ AnyMotion (o) d z)
  have Marks (z) (m : z ∈ Z) : Marked (Response n x y E E) (y n) z z := by
    obtain ⟨_, C', M⟩ := Finset.mem_filter.mp m
    exact (thin_skip_actual_move_marks hreg PB Rj Cap D Rows H
      (C'.le.trans H.parent) M (reach_trans C'.reach H.reach)).here
  obtain ⟨V, VL, VT⟩ := simultaneous_mark_support Z Marks
  let G := {r, y i} ∪ (F ∪ (W ∪ (T ∪ V)))
  have Ry := reach_trans (L.compatible hreg).reach H.reach
  have Y := H.row.shape.right _ _ H.index le_rfl
  obtain ⟨f, R, P, FD, Fr⟩ := L.pass G (by
    intro z m
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl) | m | m | m | m
    exacts [(reach_le Ry).trans_lt Y, Y, FL _ m, WL _ m, TL _ m, VL _ m])
  obtain ⟨_, D', p', _⟩ := WT R P (fun _ m => by simp [G, m])
  have I : F ⊆ G := fun _ m => by simp [G, m]
  have rG : r ∈ G := by simp [G]
  have yG : y i ∈ G := by simp [G]
  have fy := R.pin _ H.index.le yG
  exact ⟨f, restrict_positive_reply R P I, P.restrict I, FD, D', p'.le, Fr, fy,
    fy ▸ P.keep _ _ _ Ry (fun _ _ => ⟨rG, yG⟩),
    (P.mono _ rG _ yG (((L.compatible hreg).le.trans H.parent).trans_lt H.move)).trans_eq fy,
    fun z m C' M => VT _ _ R (fun _ h => by simp [G, h]) z (Finset.mem_filter.mpr ⟨m, C', M⟩),
    TT R P FD (fun _ m => by simp [G, m])⟩

/-! ### Lifted LocalPass -/

section Pass

variable (L : FirstPass d p r n x y)
include hreg U PB Cap A D Rj B J Early Rows H L

theorem thin_skip_first_pass_bounded (R : Reach r l) (PL : p < l) (T : l ≤ t)
    (End : PassEndpoint j (x i) (y i) (y n) l)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) (FB : ∀ z ∈ F, z ≤ l) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ f d = d ∧
      p ≤ f p ∧ p < f r ∧ f (y i) = x i ∧ Reach (f r) (x i) ∧ f r < x i ∧
      (∀ z ∈ F, f z < l) ∧
      (∀ z ∈ F, Compatible d z p → AnyMotion (o) d z → z ≤ f z) ∧
      (∀ z ∈ F, PinnedFrom d z r → f z ≤ p) := by
  classical
  have Lκ := (show l ≤ y n from End.elim Eq.le (fun h => h.1.le)).trans_lt H.bound
  have M := thin_skip_surviving_parent_active hreg U PB Cap A D Rj B J Early Rows H
  have Mp := M.choose_spec.1
  have rp : r₀ ≤ p := (PB.parent_above Rj D A).resolve_left Mp.ne'
  have Rr := (L.compatible hreg).le
  have Mr := (L.active hreg M).choose_spec.1
  let G := (insert l F).filter (· < y n)
  let T₀ := {o, d, p, r} ∪ G
  have OD := (botElem_le hreg _).trans_lt U.limit.1
  have PY := H.parent.trans_lt (H.move.trans (H.row.shape.right _ _ H.index le_rfl))
  have W (z) (m : z ∈ T₀) : z < y n ∧ z ≤ l := by
    simp only [T₀, G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at m
    rcases m with (rfl | rfl | rfl | rfl) | ⟨h, g⟩
    exacts [⟨OD.trans (Mp.trans PY), (OD.trans (Mp.trans PL)).le⟩,
      ⟨Mp.trans PY, (Mp.trans PL).le⟩, ⟨PY, PL.le⟩,
      ⟨Rr.trans_lt PY, Rr.trans PL.le⟩, ⟨g, h.elim Eq.le (FB _)⟩]
  have Sub : F ⊆ T₀ := fun z m => Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem m, FL _ m⟩)
  have rT : r ∈ T₀ := by simp [T₀]
  have dT : d ∈ T₀ := by simp [T₀]
  have pT : p ∈ T₀ := by simp [T₀]
  obtain ⟨f, Q, P, FD, DP, Pp, Fr, FY, RX, FX, Marks, Caps⟩ :=
    thin_skip_first_pass_reply hreg U PB Cap A D Rj B J Early Rows H L (insert (y i) T₀) (fun _ m =>
      (Finset.mem_insert.mp m).elim (fun E => E.trans_lt (H.row.shape.right _ _ H.index le_rfl)) (fun m => (W _ m).1))
  have I : T₀ ⊆ insert (y i) T₀ := Finset.subset_insert _ _
  have P' := P.restrict I
  have Q' := restrict_positive_reply Q P I
  have Small (z) (m : z ∈ T₀) : f z < l := by
    rcases End with rfl | ⟨LY, Alt⟩
    · exact (P'.bound _ m).trans_le (H.row.shape.le _ le_rfl)
    have lT : l ∈ T₀ := Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, LY⟩)
    have Low : f l < l := by
      rcases Alt with ⟨X, Y⟩ | J'
      · exact ((P.mono _ (I lT) _ (Finset.mem_insert_self _ _) Y).trans_eq FY).trans_le X
      have R' : Reach (f r) (f l) := P'.keep _ _ _ R (fun _ _ => ⟨rT, lT⟩)
      exact lt_of_not_ge fun C' => A.gap _ Fr (FX.trans H.left)
        (R'.lower (FX.trans H.left).le (J'.trans C'))
    rcases (W _ m).2.eq_or_lt with E | E
    · exact (congrArg f E).trans_lt Low
    exact (P'.mono _ m _ lT E).trans Low
  have Rd : Reach (f d) p :=
    (show Reach (f d) (f p) from P'.keep _ _ _
      ((U.limit.reach hreg U.lt.le).2.lower D.low (A.lt.le.trans B))
      (fun _ _ => ⟨dT, pT⟩)).lower DP Pp
  obtain ⟨g, Pos, Eqd, Eq, Low⟩ :
      ∃ g, PosCopy (x n) d T₀ g ∧ g d = d ∧ (∀ v, d < v → g v = f v) ∧
        ∀ z ∈ T₀, g z < l := by
    rcases FD.eq_or_lt with E | E
    · exact ⟨f, P', E.symm, fun _ _ => rfl, Small⟩
    have Mf := (ChainActive.before hreg D Rd E.le).resolve_left E.ne'
    have rfd : r₀ ≤ f d := PB.source_above rp E Rd
    have fj := DP.trans_lt A.lt
    have Row := Rows _ rfd fj (no_step_of_reach (reach_trans Rd A.reach) fj) Mf
    have G' := local_normalize_stop_base hreg U Lκ
      ((U.limit.reach hreg U.lt.le).2.lower (Mp.trans PL).le T) T P'
      (by simp [T₀]) dT (fun _ m => (W _ m).2) (fun _ m => (Small _ m).le) Mf Row
    exact ⟨restoreThrough d f, G', if_pos le_rfl, fun _ L => if_neg L.not_ge, fun _ m => by
      unfold restoreThrough
      split
      · next h => exact h.trans_lt (Mp.trans PL)
      exact Small _ m⟩
  have Resp : Response n x y E E T₀ g := by
    refine ⟨Pos.mono, ?_, ?_, Pos.bound, Pos.keep⟩
    · intro z m h
      rcases lt_trichotomy z d with h' | rfl | h'
      exacts [Pos.fix _ m h', Eqd, (Eq _ h').trans (Q'.fix _ m h)]
    intro a ha m
    rcases lt_trichotomy (y a) d with h | h | h
    · exact (Pos.fix _ m h).trans ((P'.fix _ m h).symm.trans (Q'.pin _ ha m))
    · exact ((congrArg g h).trans Eqd).trans (h.symm.trans
        (marked_finite H.row H.baseMarked ha
          ((FiniteLayer.base d).lower (by
            have E := Q'.pin _ ha m
            rw [h] at E
            exact FD.trans_eq E) ((H.row.shape.le _ ha).trans_eq h))).symm)
    exact (Eq _ h).trans (Q'.pin _ ha m)
  exact ⟨g, restrict_positive_reply Resp Pos Sub, Pos.restrict Sub, Eqd, Pp.trans_eq (Eq _ Mp).symm,
    Fr.trans_eq (Eq _ Mr).symm, (Eq _ (Mp.trans (H.parent.trans_lt H.move))).trans FY,
    (Eq _ Mr).symm ▸ RX, (Eq _ Mr).trans_lt FX, fun _ m => Low _ (Sub m),
    fun z m W' M' => (Marks z (I (Sub m)) W' M').trans_eq (Eq _ M'.choose_spec.1).symm,
    fun z m Pin => (Eq _ Pin.low).trans_le (Caps z (I (Sub m)) Pin)⟩

theorem thin_skip_first_pass_reply_at_source (C' : Compatible d u r) (Up' : d < u) (N : ¬ReachCofinal u u)
    (K : u ⋖ k) (R : Reach r l) (T : l ≤ t)
    (End : PassEndpoint j (x i) (y i) (y n) l)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) (FB : ∀ z ∈ F, z ≤ l) :
    ∃ g, Response n x y E E F g ∧ PosCopy (x n) k F g ∧
      (∀ z, z ≤ k → g z = z) ∧ (∀ z ∈ F, g z < l) ∧
      (u < r → p < g r ∧ Reach (g r) (x i) ∧ g r < x i) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Lκ := (show l ≤ y n from End.elim Eq.le (fun h => h.1.le)).trans_lt H.bound
  have M := thin_skip_surviving_parent_active hreg U PB Cap A D Rj B J Early Rows H
  have Rp := L.compatible hreg
  have Up := C'.trans Rp
  have dp := M.choose_spec.1
  have rp : r₀ ≤ p := (PB.parent_above Rj D A).resolve_left dp.ne'
  have ru : r₀ ≤ u := PB.source_above rp Up' Up.reach
  have Mu := ChainActive.before hreg (.inr M) Up.reach Up'.le
  have Mu' := Mu.resolve_left Up'.ne'
  have PY := H.parent_strict
  have XL : x i ≤ l := by
    rcases End with rfl | ⟨_, ⟨h, _⟩ | h⟩
    exacts [(H.move.trans (H.row.shape.right _ _ H.index le_rfl)).le, h, H.left.le.trans h]
  have PL := PY.trans_le XL
  have UR := reach_trans C'.reach R
  have Uj := Up.le.trans_lt A.lt
  have KN : k < x i := by
    rcases Up.le.eq_or_lt with e | e
    · have Pk : p ⋖ k := e ▸ K
      exact lt_of_not_ge fun X => H.move.ne (marked_finite H.row H.parentMarked.here
        H.index.le (((FiniteLayer.base p).next Pk).lower H.parent X))
    exact (le_of_not_gt (K.2 e)).trans_lt PY
  have KL := KN.trans_le XL
  have KY := KN.trans (H.move.trans (H.row.shape.right _ _ H.index le_rfl))
  have Ur := Rows _ ru Uj (no_step_of_reach UR (K.lt.trans KL)) Mu'
  obtain ⟨c, W⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨Pack⟩ := PB.repair_standard hreg U ru Uj Mu' K KL.le UR T Lκ Ur Rows (c := c) F FB
  let G := {p, u, k} ∪ Pack.test
  have PG : Pack.test ⊆ G := Finset.subset_union_right
  have I := Pack.contains.trans PG
  have pG : p ∈ G := by simp [G]
  have uG : u ∈ G := by simp [G]
  have kG : k ∈ G := by simp [G]
  have Bound (z) (m : z ∈ G) : z < y n ∧ z ≤ l := by
    have Y := PY.trans (H.move.trans (H.row.shape.right _ _ H.index le_rfl))
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl) | m
    exacts [⟨Y, PL.le⟩, ⟨K.lt.trans KY, K.le.trans KL.le⟩, ⟨KY, KL.le⟩,
      (Pack.test_range _ m).elim (fun h => ⟨FL _ h, FB _ h⟩)
        (fun h => ⟨h.trans_lt KY, h.trans KL.le⟩)]
  obtain ⟨f, Q, P, Eq, Pp, Fr, Fy, Rx, Fx, Small, Marks, Caps⟩ :=
    thin_skip_first_pass_bounded hreg U PB Cap A D Rj B J Early Rows H L R PL T End G
      (fun _ m => (Bound _ m).1) (fun _ m => (Bound _ m).2)
  have Ku := Marks _ uG Up Mu'
  have Kf := le_of_not_gt (K.2 (Ku.trans_lt (P.mono _ uG _ kG K.lt)))
  have Guard (z) (m : z ∈ Pack.guard) : z ≤ f z := by
    obtain ⟨Q', A'⟩ := Pack.guard_sound _ m
    exact Marks z (PG (Pack.guard_mem m)) (Q'.trans Up) A'
  have Images (z) (m : z ∈ Pack.test) (H' : NeedsPin d u z) :
      z ≤ f z ∧ (z < f z → PinnedFrom d z (f z)) ∧ SourceRow (o) d (f z) t κ := by
    have Pin := H'.resolve_right (fun h => N h.2)
    have Pr := C'.inherit _ Pin
    have Pz := Rp.inherit _ Pr
    have Ml := Marks _ (PG m) (Compatible.origin hreg Pz) (Pz.above hreg M)
    have Cap' := Caps _ (PG m) Pr
    have ReachP : Reach (f z) p := (show Reach (f z) (f p) from P.keep _ _ _
      Pz.reach (fun _ _ => ⟨PG m, pG⟩)).lower Cap' Pp
    have Zj := Cap'.trans_lt A.lt
    have rfz : r₀ ≤ f z := PB.source_above rp (Pz.low.trans_le Ml) ReachP
    have Mz := (ChainActive.before hreg D ReachP (Pz.low.le.trans Ml)).resolve_left
      (Pz.low.trans_le Ml).ne'
    exact ⟨Ml, fun h => Pz.trim hreg h ReachP,
      Rows _ rfz Zj (no_step_of_reach (reach_trans ReachP A.reach) Zj) Mz⟩
  let g := restoreThrough k f
  have fix (z) (h : z ≤ k) : g z = z := if_pos h
  have high (z) (h : k < z) : g z = f z := if_neg h.not_ge
  have Z : PosCopy (x n) k F g := by
    refine ⟨fun _ m _ h => restore_order P.mono kG Kf _ (I m) _ (I h),
      fun _ _ h => fix _ h.le, ?_, ?_⟩
    · intro z m
      rcases le_or_gt z k with h | h
      · exact (fix _ h).trans_lt (h.trans_lt (Kf.trans_lt (P.bound _ kG)))
      exact (high _ h).trans_lt (P.bound _ (I m))
    intro n x y e On
    exact Pack.preserve (P.restrict PG) (fun _ m => (Small _ (PG m)).le) Eq Guard
      (fun _ m Need => ⟨(Images _ m Need).1, (Images _ m Need).2.1⟩)
      (fun _ m Need => (Images _ m Need).2.2) e On ((FB _ (On _ le_rfl).2).trans_lt W.lt)
  have Resp : Response n x y E E F g := by
    refine ⟨Z.mono, ?_, ?_, Z.bound, Z.keep⟩
    · intro z m h
      rcases le_or_gt z k with a | a
      exacts [fix _ a, (high _ a).trans (Q.fix _ (I m) h)]
    intro a ha m
    rcases le_or_gt (y a) k with h | h
    · have PRow := Rows _ rp A.lt (no_step_of_reach A.reach A.lt) M
      have Y := (PRow H.row H.bound H.index (reach_le H.reach) H.inside H.reach H.baseMarked).resolve_right
        (fun E => H.noEscape ⟨E.step, E.active, E.unmarked.choose,
          E.unmarked.choose_spec.1.trans A.lt.le, E.unmarked.choose_spec.2⟩)
      apply (fix _ h).trans
      symm
      have X := (H.row.shape.le _ ha).trans h
      rcases Up.le.eq_or_lt with e | e
      · exact source_agrees_through_next (show p ⋖ k from e ▸ K) H.row Y.1 Y.2 _ ha X
      exact Y.2 _ ha (X.trans (le_of_not_gt (K.2 e)))
    exact (high _ h).trans (Q.pin _ ha (I m))
  refine ⟨g, Resp, Z, fix, ?_, ?_⟩
  · intro z m
    rcases le_or_gt z k with h | h
    exacts [(fix _ h).trans_lt (h.trans_lt KL), (high _ h).trans_lt (Small _ (I m))]
  intro ur
  have KR := (le_of_not_gt (K.2 ur)).lt_of_ne fun E =>
    (no_step_of_reach R (Rp.le.trans_lt PL)) ⟨_, E ▸ K⟩
  rw [high _ KR]
  exact ⟨Fr, Rx, Fx⟩

theorem thin_skip_first_pass_no_level (C' : Compatible d u r) (DU : d < u)
    (N : ¬ReachCofinal u u) (R : Reach r l) (T : l ≤ t)
    (LY : l < y n) (End : x i ≤ l ∧ l < y i ∨ j ≤ l) : ¬PrefixLevel u l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rintro ⟨F, FL, Pin⟩
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder u
  let G := insert l F
  have Gbd (z) (m : z ∈ G) : z ≤ l := (Finset.mem_insert.mp m).elim Eq.le (FL _)
  obtain ⟨f, _, P, Fix, Small, _⟩ := thin_skip_first_pass_reply_at_source hreg U PB Cap A D Rj B J Early Rows H L
    C' DU N K R T (.inr ⟨LY, End⟩) G (fun _ m => (Gbd _ m).trans_lt LY) Gbd
  exact (Pin G (Finset.subset_insert _ _) _ _ _ P (fun _ _ h => Fix _ (h.trans K.le))).not_gt
    (Small _ (Finset.mem_insert_self _ _))

theorem thin_skip_first_pass_reaches_roof : Reach r (y n) := by
  have M := thin_skip_surviving_parent_active hreg U PB Cap A D Rj B J Early Rows H
  have Mr := L.active hreg M
  have dr := Mr.choose_spec.1
  have Rp := L.compatible hreg
  have rT := Rp.le.trans (A.lt.le.trans B)
  have Bound (a) (h : d < a) (g : a ≤ r) (w) (T : Reach a w) :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans h).le (g.trans rT)) T)
  obtain ⟨l, Top⟩ := bounded_reach_top (Bound _ dr le_rfl)
  have R : Reach r l := Top.1
  have T := Bound _ dr le_rfl _ R
  have jl := Top.2 (reach_trans Rp.reach A.reach)
  have ry := Rp.le.trans_lt (A.lt.trans_le H.roof)
  rcases le_or_gt (y n) l with h | h
  · exact R.lower ry.le h
  by_cases C' : ReachCofinal r r
  · obtain ⟨b, db, br, Tail⟩ := final_top_class hreg Top Bound dr
    obtain ⟨u, bu, ur, Ru, Nu, I⟩ := compatible_child_cofinal hreg U rT Mr C' b br
    have du := db.trans_lt bu
    exact (thin_skip_first_pass_no_level hreg U PB Cap A D Rj B J Early Rows H L
      ⟨ur.le, Ru, I⟩ du Nu R T h (.inr jl)
      (max_level hreg ((botElem_le hreg _).trans_lt du) (Tail _ bu Ru))).elim
  exact (thin_skip_first_pass_no_level hreg U PB Cap A D Rj B J Early Rows H L
    (Compatible.refl _ _) dr C' R T h (.inr jl)
    (max_level hreg ((botElem_le hreg _).trans_lt dr) Top)).elim

theorem thin_skip_first_pass_low_roof : y n ≤ t := by
  have M := thin_skip_surviving_parent_active hreg U PB Cap A D Rj B J Early Rows H
  have dr := (L.active hreg M).choose_spec.1
  have rt := (L.compatible hreg).le.trans (A.lt.le.trans B)
  exact U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans dr).le rt)
    (thin_skip_first_pass_reaches_roof hreg U PB Cap A D Rj B J Early Rows H L))

theorem thin_skip_first_pass_cofinal (Y : j ≤ y i) : ReachCofinal r r := by
  rcases L.site with E | Pin
  · subst r
    by_contra N
    obtain ⟨z, XZ, Zj, Lev⟩ := thin_skip_levels_to_child hreg U PB (H.roof.trans_lt H.bound)
      Early Rows D A Rj le_rfl H.parent H.left
    have Zy := Zj.trans_le Y
    have M := thin_skip_surviving_parent_active hreg U PB Cap A D Rj B J Early Rows H
    exact thin_skip_first_pass_no_level hreg U PB Cap A D Rj B J Early Rows H L
      (Compatible.refl _ _) M.choose_spec.1 N (A.reach.lower (H.parent.trans XZ) Zj.le)
      (Zj.le.trans B) (Zy.trans (H.row.shape.right _ _ H.index le_rfl)) (.inl ⟨XZ, Zy⟩) Lev
  exact Pin.cofinal

theorem thin_skip_first_pass_strict (Y : j ≤ y i) (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) r F f ∧
      p < f r ∧ Reach (f r) (x i) ∧ f r < x i := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have M := thin_skip_surviving_parent_active hreg U PB Cap A D Rj B J Early Rows H
  have Mr := L.active hreg M
  have dr := Mr.choose_spec.1
  have Q := thin_skip_first_pass_cofinal hreg U PB Cap A D Rj B J Early Rows H L Y
  have R := thin_skip_first_pass_reaches_roof hreg U PB Cap A D Rj B J Early Rows H L
  have T := thin_skip_first_pass_low_roof hreg U PB Cap A D Rj B J Early Rows H L
  let W := insert d (F.filter (· < r))
  have NE : W.Nonempty := Finset.insert_nonempty _ _
  have b : W.max' NE < r := (Finset.mem_insert.mp (W.max'_mem NE)).elim
    (fun E => E.trans_lt dr) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨u, h, ur, Ru, N, I⟩ := compatible_child_cofinal hreg U ((reach_le R).trans T) Mr Q _ b
  have du := (W.le_max' _ (Finset.mem_insert_self _ _)).trans_lt h
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder u
  obtain ⟨f, Resp, Pos, Fix, _, Rise⟩ := thin_skip_first_pass_reply_at_source hreg U PB Cap A D Rj B J Early Rows H L
    ⟨ur.le, Ru, I⟩ du N K R T (.inl rfl) F FL (fun _ m => (FL _ m).le)
  refine ⟨f, Resp, ⟨Pos.mono, ?_, Pos.bound, Pos.keep⟩, Rise ur⟩
  intro z m g
  exact Fix _ (((W.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨m, g⟩))).trans h.le).trans K.le)

theorem thin_skip_first_pass_image (Y : j ≤ y i) : ∃ v, LeastImage p r (x i) v n x y := by
  have W : ImageBound p r (x i) (x i) n x y := by
    intro F FL
    obtain ⟨f, R, P, Fr, Rx, Fx⟩ := thin_skip_first_pass_strict hreg U PB Cap A D Rj B J Early Rows H L Y F FL
    exact ⟨f, R, P, Fr, Rx, Fx, Fx.le⟩
  obtain ⟨v, Q, Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {z | ImageBound p r (x i) z n x y} ⟨_, W⟩
  exact ⟨v, Q, fun _ h W' => Min _ W' h, le_of_not_gt (Min _ W)⟩

theorem thin_skip_first_pass_image_active (V : LeastImage p r (x i) v n x y) :
    AnyMotion (o) d v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Q := V.strict
  have vj := V.below.trans_lt H.left
  rcases split_actual_input hreg U A D B Q.le vj with M | ⟨a, b, pa, Ma, Ab, Rb, Nb⟩
  · exact M.resolve_left (D.low.trans_lt Q).ne'
  have Mr := L.active hreg (thin_skip_surviving_parent_active hreg U PB Cap A D Rj B J Early Rows H)
  have Dr := Mr.choose_spec.1
  have Rp := (L.compatible hreg).le
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder r
  have Kx := le_of_not_gt (K.2 (Rp.trans_lt H.parent_strict))
  have Y := Kx.trans_lt (H.move.trans (H.row.shape.right _ _ H.index le_rfl))
  have T := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (Kx.trans (H.move.le.trans H.inside))
  let F : Finset Ω := {d, r, k}
  obtain ⟨f, _, P, Bf, fv, _, RX⟩ := V.at_source Rb Ab.no_cofinal F (by
    intro z m
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl
    exacts [Dr.trans (K.lt.trans Y), K.lt.trans Y, Y])
  have dF : d ∈ F := by simp [F]
  have T' := T.map P dF (by simp [F]) (by simp [F])
  rw [P.fix _ dF Dr] at T'
  have Db := D.low.trans_lt (pa.trans_lt Ab.lt)
  have Mf : AnyMotion (o) d (f r) := ⟨_, T'.motion ((botElem_le hreg _).trans_lt U.limit.1)
    (Db.trans_le Bf)⟩
  have Z := Rb.lower Bf fv
  exact (Nb ((ChainActive.before hreg (.inr Mf) Z Db.le).resolve_left Db.ne')).elim

theorem thin_skip_first_image_unpinned (V : LeastImage p r (x i) v n x y) : ¬PinnedFrom d r v := by
  classical
  intro Pin
  have Rp := (L.compatible hreg).le
  have Vj := V.below.trans_lt H.left
  obtain ⟨T, TL, TT⟩ := thin_skip_origin_stops hreg U PB (H.roof.trans_lt H.bound) A D Rj B
    H.roof H.openRoof Rows V.strict.le Vj Rp Pin
  let F := {d, r, p} ∪ T
  have Py := A.lt.trans_le H.roof
  obtain ⟨f, _, P, Fr, R, _, fv⟩ := V.bound F (by
    intro z m
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl) | m
    exacts [D.low.trans_lt Py, Rp.trans_lt Py, Py, TL _ m])
  have Q : PosCopy (x n) d F f :=
    ⟨P.mono, fun _ m h => P.fix _ m (h.trans Pin.low), P.bound, P.keep⟩
  have c (z) (m : z ∈ F) (Z : z ≤ p) : z ≤ f z := by
    rcases lt_trichotomy z r with E | E | E
    · exact (P.fix _ m E).ge
    · exact Z.trans (Fr.le.trans_eq (congrArg f E).symm)
    exact Z.trans (Fr.trans (P.mono _ (by simp [F]) _ m E)).le
  have fd := P.fix _ (by simp [F]) Pin.low
  exact Fr.not_ge (TT ⟨Finset.subset_union_right, Q, fd.ge, fd.le.trans D.low,
    c _ (by simp [F]) le_rfl, fun _ m Z _ => c _ (Finset.mem_union_right _ m) Z.le⟩
    (R.lower fv V.below))

theorem thin_skip_first_image_source (V : LeastImage p r (x i) v n x y) :
    ∃ u, p < u ∧ Reach u v ∧ AnyMotion (o) d u ∧ ¬ReachCofinal u u ∧
      ∀ z, PinnedFrom d z u → z < r := by
  have M := thin_skip_first_pass_image_active hreg U PB Cap A D Rj B J Early Rows H L V
  have N := thin_skip_first_image_unpinned hreg U PB Cap A D Rj B J Early Rows H L V
  obtain ⟨u, pu, Q, Mu, NC, Old⟩ := least_compatible_source hreg U D.low V.strict
    (V.below.trans (H.left.le.trans B)) M
  refine ⟨u, pu, Q.reach, Mu, NC, ?_⟩
  intro z P
  have zp := Old _ P
  have Pv := Q.inherit _ P
  rcases lt_trichotomy z r with h | h | h
  · exact h
  · exact (N (h ▸ Pv)).elim
  rcases L.site with E | Pin
  · exact (h.not_ge (zp.trans_eq E.symm)).elim
  have R := Pv.reach.lower zp V.strict.le
  exact (N (pinned_trans hreg (Pin.trim hreg h R) Pv)).elim

theorem thin_skip_no_first_pass_image (V : LeastImage p r (x i) v n x y) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u, pu, Ru, Mu, N, Old⟩ := thin_skip_first_image_source hreg U PB Cap A D Rj B J Early Rows H L V
  have M := thin_skip_surviving_parent_active hreg U PB Cap A D Rj B J Early Rows H
  have rp_above : r₀ ≤ p := (PB.parent_above Rj D A).resolve_left M.choose_spec.1.ne'
  have ru : r₀ ≤ u := rp_above.trans pu.le
  have rp := (L.compatible hreg).le
  have dr := (L.active hreg M).choose_spec.1
  have du := D.low.trans_lt pu
  have Uj := ((reach_le Ru).trans V.below).trans_lt H.left
  have Ux : u < x i := by
    obtain ⟨_, _, _, g, _, h, _⟩ := V.at_source Ru N ∅ (by simp)
    exact g.trans_lt h
  obtain ⟨roof, _, CJ, Room⟩ := A.room pu Uj
  obtain ⟨l, Top⟩ := bounded_reach_top (Room u pu le_rfl)
  have Rl : Reach u l := Top.1
  have Lj := (Room _ pu le_rfl _ Rl).trans_lt CJ
  have T := Lj.le.trans B
  have UL := Ux.trans_le (Top.2 (reach_trans Ru (V.reach hreg)))
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder u
  have KL := le_of_not_gt (K.2 UL)
  obtain ⟨w, W⟩ := exists_covBy_of_noMaxOrder l
  have Wj := le_of_not_gt (W.2 Lj)
  have WY : w < y n := Wj.eq_or_lt.elim
    (fun e => e.trans_lt (H.openRoof.resolve_right (fun h => h ⟨_, e ▸ W⟩)))
    (fun h => h.trans_le H.roof)
  obtain ⟨F, FL, Test⟩ := max_level hreg ((botElem_le hreg _).trans_lt du) Top
  have uRow := Rows _ ru Uj (no_step_of_reach Rl UL) Mu
  obtain ⟨Pack⟩ := PB.repair_standard hreg U ru Uj Mu K KL Rl T (Lj.trans (H.roof.trans_lt H.bound))
    uRow Rows (c := w) F FL
  let G := {d, r, u, k, l, w} ∪ Pack.test
  have PG : Pack.test ⊆ G := Finset.subset_union_right
  have IG := Pack.contains.trans PG
  have rG : r ∈ G := by simp [G]
  have uG : u ∈ G := by simp [G]
  have kG : k ∈ G := by simp [G]
  have lG : l ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have PL (z) (m : z ∈ Pack.test) : z ≤ l :=
    (Pack.test_range _ m).elim (FL _) (fun h => h.trans KL)
  obtain ⟨f, _, P, uf, fv, _, _⟩ := V.at_source Ru N G (by
    intro z m
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [D.low.trans_lt (A.lt.trans_le H.roof), rp.trans_lt (A.lt.trans_le H.roof), Uj.trans_le H.roof,
      KL.trans_lt (W.lt.trans WY), W.lt.trans WY, WY, (PL _ m).trans_lt (W.lt.trans WY)])
  have Rw := (reach_trans (L.compatible hreg).reach A.reach).lower
    (rp.trans (pu.le.trans (UL.le.trans W.le))) Wj
  have R' : Reach (f r) (f w) := P.keep _ _ _ Rw (fun _ _ => ⟨rG, wG⟩)
  have Drop := (P.mono _ lG _ wG W.lt).trans_le (Top.2 (reach_trans (Ru.lower uf fv) R'))
  have Bound (z) (m : z ∈ Pack.test) : f z ≤ l :=
    ((PL _ m).eq_or_lt.elim (fun E => (congrArg f E).le)
      (fun E => (P.mono _ (PG m) _ lG E).le)).trans Drop.le
  have Raised (z) (m : z ∈ G) (h : z ≤ u) : z ≤ f z := by
    rcases lt_trichotomy z r with E | E | E
    · exact (P.fix _ m E).ge
    · exact h.trans (uf.trans_eq (congrArg f E).symm)
    exact h.trans (uf.trans (P.mono _ rG _ m E).le)
  have Ku := Raised _ uG le_rfl
  have Kf := le_of_not_gt (K.2 (Ku.trans_lt (P.mono _ uG _ kG K.lt)))
  have Guard (z) (m : z ∈ Pack.guard) := Raised z (PG (Pack.guard_mem m)) (Pack.guard_sound _ m).1.le
  have Orig (z) (m : z ∈ Pack.test) (H' : NeedsPin d u z) :
      f z = z ∧ SourceRow (o) d (f z) t κ := by
    have Z := H'.resolve_right (fun h => N h.2)
    have E := P.fix _ (PG m) (Old _ Z)
    have rz : r₀ ≤ z := PB.source_above ru Z.low Z.reach
    exact ⟨E, E.symm ▸ Rows _ rz (Z.lt.trans Uj) (no_step_of_reach Z.reach Z.lt) (Z.above hreg Mu)⟩
  have Q : PosCopy (x n) d Pack.test f :=
    ⟨(P.restrict PG).mono, fun _ m h => P.fix _ (PG m) (h.trans dr),
      (P.restrict PG).bound, (P.restrict PG).keep⟩
  let g := restoreThrough k f
  have Copy : PosCopy (x n) k F g := by
    refine ⟨fun _ m _ h => restore_order P.mono kG Kf _ (IG m) _ (IG h),
      fun _ _ h => if_pos h.le, ?_, ?_⟩
    · intro z m
      rcases le_or_gt z k with h | h
      · exact (show g z = z from if_pos h).trans_lt (h.trans_lt (Kf.trans_lt (P.bound _ kG)))
      exact (show g z = f z from if_neg h.not_ge).trans_lt (P.bound _ (IG m))
    intro n x y e On
    exact Pack.preserve Q Bound (P.fix _ (by simp [G]) dr) Guard
      (fun _ m N' => ⟨(Orig _ m N').1.ge, fun h => (h.not_ge (Orig _ m N').1.le).elim⟩)
      (fun _ m N' => (Orig _ m N').2) e On ((FL _ (On _ le_rfl).2).trans_lt W.lt)
  have Rise := Test _ (fun _ m => m) _ _ _ Copy (fun _ _ h => if_pos (h.trans K.le))
  rcases KL.eq_or_lt with E | E
  · exact Drop.not_ge (E ▸ Kf)
  exact Drop.not_ge (Rise.trans_eq (show g l = f l from if_neg E.not_ge))

end Pass

include hreg U PB Cap A D Rj B J Early Rows H in
theorem thin_skip_move_at_crossed_child :
    ∃ a v, p ≤ a ∧ r₀ ≤ v ∧ v ≤ j ∧ v ≤ y i ∧ ChainActive (o) d a ∧ ReachParent a v ∧
      ActualMove (o) d a v t κ n i x y := by
  rcases le_or_gt j (y i) with Y | Y
  · exact ⟨p, j, le_rfl, Rj, le_rfl, Y, D, A, H⟩
  have rx : r₀ ≤ x i := PB.later_move Rj Cap D.low H
  obtain ⟨a, pa, M, X, R, _⟩ := thin_skip_internal_landing hreg U PB Cap A D Rj B J Early H Y
  have Mark : SourceMark d a n x y := by
    rcases M with e | Ma
    · have E := le_antisymm pa (e.le.trans D.low)
      exact E ▸ H.parentMarked
    exact thin_skip_actual_move_marks hreg PB Rj Cap D Rows H X Ma R.reach
  have Top := H.row.shape.right _ _ H.index le_rfl
  refine ⟨a, y i, pa, rx.trans H.move.le, Y.le, le_rfl, M, R, H.row, H.bound, Top.le, .inl Top, H.index, X, H.move,
    H.move, R.reach, H.inside, H.baseMarked, Mark, ?_⟩
  rintro ⟨g, M', b, h, P, N⟩
  exact H.noEscape ⟨g, M', b, h.trans Y.le, P, N⟩

include hreg U PB Cap A D Rj B J Early Rows H in
theorem thin_skip_no_crossed_move (Y : j ≤ y i) : False := by
  obtain ⟨r, L⟩ := thin_skip_first_pass_exists hreg U PB Cap A D Rj B J Early Rows H
  obtain ⟨v, V⟩ := thin_skip_first_pass_image hreg U PB Cap A D Rj B J Early Rows H L Y
  exact thin_skip_no_first_pass_image hreg U PB Cap A D Rj B J Early Rows H L V

include hreg U PB Cap A D Rj B J Early Rows H in
/-- Full no-actual-move theorem lifted past any `ThinProtectedBelow (o) d r₀ t δ`. -/
theorem thin_skip_no_actual_move : False := by
  obtain ⟨a, v, _, Rv, V, Y, M, R, W⟩ := thin_skip_move_at_crossed_child hreg U PB Cap A D Rj B J Early Rows H
  exact thin_skip_no_crossed_move hreg U PB Cap R M Rv (V.trans B) J (Early.mono V) (Rows.mono V) W Y

end

#print axioms thin_skip_actual_move_marks
#print axioms thin_skip_exact_parent_protects_landing_source
#print axioms thin_skip_no_exact_parent
#print axioms thin_skip_first_pass_strict
#print axioms thin_skip_no_actual_move

end LogicUnity.CrossRepo.JointPinsClosure
