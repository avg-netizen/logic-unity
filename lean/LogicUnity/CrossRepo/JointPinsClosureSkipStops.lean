import LogicUnity.CrossRepo.JointPinsClosureSkipBase

/-!
# Lifting LocalLevel, LocalStop, and LocalOriginStop past ProtectedBelow

All three local stop/level theorems lift unchanged to the tail `[r₀, j)` above
an arbitrary open-interval protection boundary `ProtectedBelow (o) d r₀ t δ`:
- `skip_parent_child_no_age` needs only `SourceRowsBefore (o) d a t κ` (which
  also applies directly at an accumulating limit `a = r₀`).
- `skip_no_age_to_child` / `skip_levels_to_child` exclude `a < r₀` via
  `ProtectedBelow.level` (when `p = d`) or `ProtectedBelow.parent_above`.
- `skip_geometry_stops` uses `ProtectedBelow.earlier_stop` for `v < r₀`, so
  the first failed stop satisfies `r₀ ≤ v`, forcing `r₀ ≤ b`, `r₀ ≤ u`,
  `r₀ ≤ f d`, and `r₀ ≤ f' z` via `ProtectedBelow.source_above`.
- `skip_origin_stops` has `d < b ≤ p`, so `ProtectedBelow.parent_above` forces
  `r₀ ≤ p < v`.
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

theorem skip_fix_from_parent (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (G : SourceGeometry (o) d p a t κ l)
    (Lκ : l < κ) (SB : SourceRowsBefore (o) d a t κ)
    (M : AnyMotion (o) d a) (K : a ⋖ k)
    (e : E n x y) (h : k < y n) (yl : y n ≤ l) (s : i < n) (R : Reach a (y i))
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : SourceMark d a n x y) (Eq : ∀ w ≤ n, x w ≤ a → x w = y w)
    (Pin : RootPin p k n x) : FixThrough k n x y := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have KL := h.le.trans yl
  have T := G.bound
  have V := yl.trans_lt Lκ
  have Y := (e.shape.right _ _ s le_rfl).le.trans (yl.trans T)
  have NC := G.parent.no_cofinal
  obtain ⟨w, sw, pw, wk⟩ := Pin
  by_cases P : IncomingPin d a
  · obtain ⟨b, B⟩ := P
    rcases greatest_or_cofinal_origins hreg B with ⟨b, B, Max⟩ | Cof
    · have Sm : ∀ z < κ, RepairPlans (o) d a k l z t κ :=
        fun _ _ => (repair_from_reaching_sources hreg U M K KL G.top.1 T Lκ G.row SB).standard
      have Low : ∀ z < κ, EarlierRepairPlans (o) d a l z t κ := by
        intro z _ v L Av Rv r K' RL
        have Rva : Reach v a := Rv.lower L.le (reach_le G.top.1)
        exact (repair_from_reaching_sources hreg U Av K' RL Rv T Lκ (SB L Av Rva)
          (fun _ g A' R' => SB (g.trans L) A' (reach_trans R' Rva))).standard
      exact local_marked_fix_with_greatest_origin hreg U M G.row NC B Max SB K T Lκ G.top.1 Sm Low
        e h V yl s R Y V Md Marks Eq ⟨w, sw, (origin_before_parent G.parent B).trans pw, wk⟩
    obtain ⟨b, hb, Pb⟩ := Cof _ G.parent.lt
    exact (hb.not_ge (origin_before_parent G.parent Pb)).elim
  have A := (G.row.plain hreg P NC).restrict M.choose_spec.1.le G.top.1
    Lκ T (.inr K) (QuietObstruction.safe_succ hreg U M K (KL.trans T))
  obtain ⟨r', W⟩ := exists_covBy_of_noMaxOrder l
  exact A.fix_below hreg U T r' (fun _ => W.le_of_lt) e h (yl.trans_lt W.lt) s
    (reach_le R) Md ⟨w, sw, D.low.trans pw, wk⟩

theorem skip_marked_parent_restore (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (G : SourceGeometry (o) d p a t κ l)
    (Lκ : l < κ) (SB : SourceRowsBefore (o) d a t κ)
    (M : AnyMotion (o) d a)
    (e : E n x y) (m : On F n x y) (P : PosCopy a p F f)
    (B : b ∈ F) (L : b < a) (Z : b ≤ f b)
    (yl : y n ≤ l) (s : i < n) (R : Reach a (y i))
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : SourceMark d a n x y) (Eq : ∀ w ≤ n, x w ≤ a → x w = y w) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder a
  have V := L.trans ((reach_le R).trans_lt (e.shape.right _ _ s le_rfl))
  have Same := source_agrees_through_next K e Marks Eq
  rcases le_or_gt (y n) k with h | h
  · have Y (w) (v : w ≤ n) : x w = y w := Same _ v ((e.shape.le _ v).trans
      (v.eq_or_lt.elim (fun z => (congrArg y z).le.trans h)
        (fun z => (e.shape.right _ _ z le_rfl).le.trans h)))
    exact (E.refl (image_shape e.shape (restore_order P.mono B Z) m).left).congr
      (fun _ _ => rfl) (fun _ v => congrArg _ (Y _ v))
  apply keep_root_pin hreg e m P B Z V (fun _ v x => Eq _ v (x.trans L.le))
  rintro ⟨w, sw, pw, wb⟩ A H
  obtain ⟨g, Q, J⟩ := skip_fix_from_parent hreg U D G Lκ SB M K e h yl s R Md Marks Eq
    ⟨w, sw, pw, wb.trans (L.le.trans K.le)⟩ A H
  exact ⟨g, Q, fun _ m b' => J _ m (b'.trans (L.le.trans K.le))⟩

theorem skip_parent_restore (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (G : SourceGeometry (o) d p a t κ l)
    (Lκ : l < κ) (SB : SourceRowsBefore (o) d a t κ)
    (P : PosCopy a p F f) (fix : ∀ z ∈ F, z ≤ p → f z = z)
    (B : b ∈ F) (A : a ∈ F) (dF : d ∈ F)
    (pb : p ≤ b) (L : b < a) (Z : b ≤ f b)
    (I : ∀ z ∈ F, z < a → z ≤ b)
    (e : E n x y) (m : On F n x y) (yl : y n ≤ l)
    (Cat : ∀ c, LeastUnmarkedAncestor d a (n, x, y) c → c ∈ F) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  have T := G.bound
  have V := (yl.trans T).trans_lt U.base.bound
  have da := D.low.trans_lt G.parent.lt
  rcases lt_or_ge (y n) a with h | h
  · have Y (w) (v : w ≤ n) : y w < a := v.eq_or_lt.elim
      (fun z => (congrArg y z).trans_lt h) (fun z => (e.shape.right _ _ z le_rfl).trans h)
    exact e.congr
      (fun _ v => (show restoreThrough b f _ = _ from if_pos
        (I _ (m _ v).1 ((e.shape.le _ v).trans_lt (Y _ v)))).symm)
      (fun _ v => (show restoreThrough b f _ = _ from if_pos (I _ (m _ v).2 (Y _ v))).symm)
  by_cases J : ∃ i < n, a ≤ y i
  · obtain ⟨i, s, g⟩ := J
    have Y := (e.shape.right _ _ s le_rfl).le.trans yl
    have R := (show Reach a l from G.top.1).lower g Y
    have W := L.trans_le g
    have Dn := (m n le_rfl).2
    have Di := (m i s.le).2
    by_cases M : AnyMotion (o) d a
    · by_cases Md : Marked (Response n x y E E) (y n) d d
      · rcases local_split_with_least_ancestor_from_rows hreg M G.row SB e (yl.trans_lt Lκ) s R (Y.trans T) Md with
          ⟨Marks, Eq⟩ | ⟨c, H, Cof, _, Pin, X, Least⟩
        · exact skip_marked_parent_restore hreg U D G Lκ SB M e m P B L Z yl s R Md Marks Eq
        have Pc := H.resolve_left (fun r => G.parent.no_cofinal (r ▸ Cof))
        have cF := Cat c Least
        have Cp := origin_before_parent G.parent Pc
        have E := fix c cF Cp
        have A' := Pin.map P cF Di Dn
        have Cy := P.mono _ cF _ Di X.motion.1
        rw [E] at A' Cy
        have Mc := Pc.above hreg M
        have Rc := SB Pc.lt Mc Pc.reach
        have H' := local_source_row_forces_pin_step hreg U A' Mc.choose_spec.1.le Cy
          ((P.bound _ Dn).le.trans (G.longer.le.trans T)) ((P.bound _ Dn).trans (G.longer.trans Lκ)) Rc
        exact X.restore s e m P.mono B Z (Cp.trans pb) W H' A'
      have X := QuietObstruction.exceptional hreg U e V s (da.le.trans g) (Y.trans T) Md
      have Pin := QuietObstruction.direct hreg U X.motion (yl.trans T)
      have A' := Pin.map P dF Di Dn
      have Dy := P.mono _ dF _ Di X.motion.1
      rw [fix _ dF D.low] at A' Dy
      have H' := U.immediate hreg (A'.motion ((botElem_le hreg _).trans_lt U.limit.1) Dy)
      exact X.restore s e m P.mono B Z (D.low.trans pb) W H' A'
    have Ctl := (G.row.ordinary hreg M da).local_control hreg U da M G.top.1 T Lκ
    exact Ctl.lower_high hreg e m P B L Z yl (g.trans_lt (e.shape.right _ _ s le_rfl)) s g
  push Not at J
  exact lower_flat e m P B A pb L Z G.flat G.parent.reach
    ((show Reach a l from G.top.1).lower h yl) h (P.bound _ (m _ le_rfl).2) I J

theorem skip_parent_child_no_age (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (G : SourceGeometry (o) d p a t κ l)
    (Lκ : l < κ) (SB : SourceRowsBefore (o) d a t κ)
    (Levels : ∀ v, p < v → v < a → ∃ b, v ≤ b ∧ b < a ∧ PrefixLevel p b)
    (L : l < r) (H : Age p a r) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder l
  apply K.lt.not_ge
  apply G.top.2
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => G.longer.le.trans K.le⟩, ?_⟩
  intro F low
  obtain ⟨F', Inc, Range, Cat⟩ := finite_ancestor_packet F d a
  let A := insert p (F'.filter (· < a))
  have NE : A.Nonempty := Finset.insert_nonempty _ _
  let z := A.max' NE
  have pz : p ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
  have za : z < a := (Finset.mem_insert.mp (A.max'_mem NE)).elim
    (fun e => e.trans_lt G.parent.lt) (fun w => (Finset.mem_filter.mp w).2)
  have Ex : ∃ b, z ≤ b ∧ b < a ∧ PrefixLevel p b := by
    rcases pz.eq_or_lt with e | h
    · exact ⟨p, e.ge, G.parent.lt, PrefixLevel.base _⟩
    exact Levels _ h za
  obtain ⟨b, zb, ba, W, WL, Pin⟩ := Ex
  have pb := pz.trans zb
  have db := D.low.trans pb
  let T := {d, b, a} ∪ (W ∪ F')
  have B : b ∈ T := by simp [T]
  have J : a ∈ T := by simp [T]
  have dT : d ∈ T := by simp [T]
  have Sub : F' ⊆ T := Finset.subset_union_right.trans Finset.subset_union_right
  have I := Inc.trans Sub
  have TL (v) (m : v ∈ T) : v ≤ l := by
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    have BL := ba.le.trans G.longer.le
    rcases m with (rfl | rfl | rfl) | m | m
    · exact db.trans BL
    · exact BL
    · exact G.longer.le
    · exact (WL _ m).trans BL
    rcases Range _ m with w | rfl | P
    exacts [K.le_of_lt (low _ w), G.longer.le, P.lt.le.trans G.longer.le]
  have Cut (v) (m : v ∈ T) (h : v < a) : v ≤ b := by
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl) | m | m
    exacts [db, le_rfl, (lt_irrefl _ h).elim, WL _ m,
      (A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m, h⟩))).trans zb]
  obtain ⟨f, R⟩ := E.respond H T (fun v m => (TL _ m).trans_lt L)
  have P : PosCopy a p T f := ⟨R.mono, R.fix, R.bound, R.keep⟩
  have fixed (v) (m : v ∈ T) (h : v ≤ p) : f v = v := by
    rcases h.eq_or_lt with rfl | h
    exacts [R.pin 0 (by decide) m, P.fix _ m h]
  have Z := Pin T (Finset.subset_union_left.trans Finset.subset_union_right) _ _ _ P fixed
  refine ⟨restoreThrough b f, fun _ i _ s => restore_order P.mono B Z _ (I i) _ (I s),
    fun _ i h => if_pos (Cut _ (I i) h), fun _ _ i => (lt_irrefl _ (low _ i)).elim, ?_, ?_⟩
  · intro v m
    rcases le_or_gt v b with h | h
    · exact (show restoreThrough b f v = v from if_pos h).trans_lt (h.trans_lt ba)
    exact (show restoreThrough b f v = f v from if_neg h.not_ge).trans_lt (P.bound _ (I m))
  intro n x y e m
  exact skip_parent_restore hreg U D G Lκ SB P fixed B J dT pb ba Z Cut e
    (fun _ r => ⟨I (m _ r).1, I (m _ r).2⟩) (TL _ (I (m _ le_rfl).2))
    (fun _ h => Sub (Cat _ _ _ e m _ h))

theorem skip_no_age_to_child (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (Jκ : j < κ)
    (Early : EarlierSourceGeometryFrom (o) d r₀ j t κ)
    (Rows : RowsFrom (o) d r₀ j t κ)
    (D : ChainActive (o) d p) (A : ReachParent p r) (Rr : r₀ ≤ r) (V : r ≤ j)
    (L : b < r) (H : Age p b r) : False := by
  obtain ⟨a, pa, ab, R, Lev⟩ := first_age hreg H
  have ar := ab.trans_lt L
  have ra : r₀ ≤ a := by
    rcases PB.parent_above Rr D A with rfl | rp
    · refine le_of_not_gt fun ar₀ => ?_
      obtain ⟨c, ac, cr₀, Pc⟩ := PB.level pa.le ar₀
      exact (cr₀.trans_le Rr).not_ge (Pc.blocks R ac)
    exact rp.trans pa.le
  have N : ¬Step a := by
    rintro ⟨z, K⟩
    have P : PrefixLevel p z := by
      rcases (K.le_of_lt pa).eq_or_lt with e | h
      · exact e ▸ PrefixLevel.base _
      obtain ⟨s, zs, sa, Ps⟩ := Lev _ h K.lt
      exact (le_antisymm (K.le_of_lt sa) zs) ▸ Ps
    exact ar.not_ge ((P.next K).blocks R le_rfl)
  have Pa : ReachParent p a := by
    refine ⟨pa, A.reach.lower pa.le ar.le, ?_⟩
    intro c pc ca T
    obtain ⟨s, cs, sa, Ps⟩ := Lev _ pc ca
    have Rd : Age p c r := E.comp (E.param T pc) R
    exact (sa.trans ar).not_ge (Ps.blocks Rd cs)
  have aj := ar.trans_le V
  obtain ⟨l, G⟩ := Early _ ra aj N _ D Pa
  have lr := lt_of_not_ge fun h => A.gap _ pa ar
    ((show Reach a l from G.top.1).lower ar.le h)
  exact skip_parent_child_no_age hreg U D G (lr.trans (V.trans_lt Jκ))
    (PB.rows_before Rows ra aj.le) Lev lr R

theorem skip_levels_to_child (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (Jκ : j < κ)
    (Early : EarlierSourceGeometryFrom (o) d r₀ j t κ)
    (Rows : RowsFrom (o) d r₀ j t κ)
    (D : ChainActive (o) d p) (A : ReachParent p r) (Rr : r₀ ≤ r) (V : r ≤ j)
    (g : p ≤ b) (L : b < r) :
    ∃ z, b ≤ z ∧ z < r ∧ PrefixLevel p z := by
  rcases g.eq_or_lt with rfl | h
  · exact ⟨_, le_rfl, L, PrefixLevel.base _⟩
  exact missing_age hreg h L.le (skip_no_age_to_child hreg U PB Jκ Early Rows D A Rr V L)

theorem skip_first_geometry_stop_failure_is_moving (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (Jκ : j < κ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (Rv : r₀ ≤ v) (pv : p < v) (V : v < j) (B : j ≤ t)
    (C : j ≤ c) (N : j < c ∨ ¬Step j) (E : EarlierSourceGeometryFrom (o) d r₀ j t κ)
    (Fail : ¬ChainStop d p v c) (Earlier : ∀ a < v, p ≤ a → ChainStop d p a c) :
    AnyMotion (o) d v := by
  classical
  by_contra H
  have dv := D.low.trans_lt pv
  have R := A.reach.lower pv.le V.le
  have L := (U.limit.reach hreg U.lt.le).2.lower dv.le (V.le.trans B)
  have nz : o < d := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨u, M⟩ := moving_maximum hreg nz L
  have Y : p ≤ u := D.elim (fun e => e.le.trans M.lower) (M.greatest _ R)
  have X := (reach_le M.reaches).lt_of_ne fun e => H
    (e ▸ M.moves (dv.trans_eq e.symm))
  obtain ⟨b, G, F, T⟩ := first_reaching X
  have AU : ReachParent u b := ⟨G, M.reaches.lower G.le (reach_le T), F⟩
  have Uu : ChainActive (o) d u :=
    M.lower.eq_or_lt.elim (fun r => Or.inl r.symm) (fun r => Or.inr (M.moves r))
  have Nb : ¬AnyMotion (o) d b := fun Q => G.not_ge (M.greatest _ T Q)
  have Vb := (reach_le T).trans_lt V
  have SU := Earlier _ X Y
  by_cases Sb : Step b
  · have Bv := (reach_le T).eq_or_lt.resolve_right fun H => no_step_of_reach T H Sb
    subst v
    exact Fail (SU.step hreg U Uu.low AU Sb V B C N)
  have rb : r₀ ≤ b := PB.source_above Rv (Uu.low.trans_lt AU.lt) T
  obtain ⟨l, Child⟩ := E _ rb Vb Sb _ Uu AU
  have lj : l < j := lt_of_not_ge fun X => A.gap _ (Y.trans_lt AU.lt) Vb
    ((show Reach b l from Child.top.1).lower Vb.le X)
  have Rel := local_source_relative hreg U Child (lj.trans Jκ) Uu.low Nb
  exact Fail (SU.branch hreg U Uu.low AU T Child.top lj B C N
    (.of_relative (Uu.low.trans_lt AU.lt) Child.longer.le Rel))

theorem skip_no_first_geometry_stop
    (U : QuietObstruction q d t δ) (PB : ProtectedBelow (o) d r₀ t δ) (Jκ : j < κ)
    (A : ReachParent p j) (D : ChainActive (o) d p)
    (Rv : r₀ ≤ v) (pv : p < v) (V : v < j) (B : j ≤ t)
    (C : j ≤ c) (N : j < c ∨ ¬Step j)
    (Earlier : EarlierSourceGeometryFrom (o) d r₀ j t κ)
    (Rows : RowsFrom (o) d r₀ j t κ)
    (Fail : ¬ChainStop d p v c) (Stops : ∀ a < v, p ≤ a → ChainStop d p a c)
    (T : IsGreatest {z | Reach v z} l) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have M := skip_first_geometry_stop_failure_is_moving hreg U PB Jκ A D Rv pv V B C N Earlier Fail Stops
  have Q := first_moving_stop_failure_is_cofinal hreg U A pv V B C N M Fail Stops
  obtain ⟨L, _, Lj, Room⟩ := A.room pv V
  have lj := (Room v pv le_rfl l T.1).trans_lt Lj
  have lt : l ≤ t := lj.le.trans B
  have Rvl : Reach v l := T.1
  have vl := reach_le Rvl
  obtain ⟨cut, _, cv, Tail⟩ := final_top_class hreg T
    (fun x g H w R => (Room _ g H _ R).trans Lj.le) pv
  obtain ⟨u, g, uv, Ru, NC, Inherit⟩ := compatible_child_cofinal hreg U (V.le.trans B) M Q
    _ (max_lt cv pv)
  have cu := (le_max_left _ _).trans_lt g
  have pu := (le_max_right _ _).trans_lt g
  have du := D.low.trans_lt pu
  have Mu := (ChainActive.before hreg (.inr M) Ru du.le).resolve_left du.ne'
  have ru : r₀ ≤ u := PB.source_above Rv du Ru
  have uTop := Tail _ cu Ru
  have Ul : Reach u l := uTop.1
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder u
  have kv : k < v := (le_of_not_gt (K.2 uv)).lt_of_ne fun e => Q.no_step ⟨_, e ▸ K⟩
  obtain ⟨roof, Kroof⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨H, HL, HT⟩ := max_level hreg ((botElem_le hreg _).trans_lt du) uTop
  have uRow := Rows _ ru (uv.trans V) (no_step_of_reach Ru uv) Mu
  obtain ⟨Pack⟩ := PB.repair_standard hreg U ru (uv.trans V) Mu K (kv.le.trans vl) Ul lt (lj.trans Jκ)
    uRow Rows (c := roof) H HL
  let Origins := Pack.test.filter (NeedsPin d u)
  have Origin (z) (m : z ∈ Origins) : PinnedFrom d z u :=
    ((Finset.mem_filter.mp m).2).elim id (fun h => (NC h.2).elim)
  have MA (z) (m : z ∈ Origins) : AnyMotion (o) d z := (Origin _ m).above hreg Mu
  let succ (z : Ω) : Ω := (exists_covBy_of_noMaxOrder z).choose
  have SU (z) : z ⋖ succ z := (exists_covBy_of_noMaxOrder z).choose_spec
  have su (z) (m : z ∈ Origins) := le_of_not_gt ((SU z).2 (Origin _ m).lt)
  let Base := {o, d, u, k, l} ∪ (Pack.test ∪ Origins.image succ)
  have BL (z) (m : z ∈ Base) : z ≤ l := by
    simp only [Base, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl) | m | m
    exacts [botElem_le hreg _, du.le.trans (reach_le Ul), reach_le Ul, kv.le.trans vl, le_rfl,
      (Pack.test_range _ m).elim (HL _) (fun w => w.trans (kv.le.trans vl)),
      (Finset.mem_image.mp m).elim (fun z ⟨m, e⟩ => e ▸ (su z m).trans (reach_le Ul))]
  have PL : Pack.test ⊆ Base := fun _ m => by simp [Base, m]
  have LL (z) (m : z ∈ Base) : z < c := (BL _ m).trans_lt (lj.trans_le C)
  obtain ⟨G, s, f, FB, P, PD, fa, R, Top, Ftop⟩ := first_failed_stop_lowers_own_top hreg U A D.low pv V B C N
    Fail Stops T LL uv
  have uB : u ∈ Base := by simp [Base]
  have kB : k ∈ Base := by simp [Base]
  have dB : d ∈ Base := by simp [Base]
  have lB : l ∈ Base := by simp [Base]
  have Pos := P.restrict FB
  have FL (z) (m : z ∈ Base) : f z ≤ l := (BL _ m).eq_or_lt.elim
    (fun e => (congrArg f e).le.trans Ftop.le) (fun e => (Pos.mono _ m _ lB e).le.trans Ftop.le)
  have df := D.low.trans_lt PD
  have Mf := (ChainActive.before hreg (.inr M) R df.le).resolve_left df.ne'
  have rf : r₀ ≤ f d := PB.source_above Rv df R
  have fNC := ((QuietObstruction.direct hreg U (Mu.choose_spec.trim K) (kv.le.trans (vl.trans lt))).map
    Pos dB uB kB).cofinal (Pos.mono _ dB _ uB du)
  have Norm := local_normalize_stop_base hreg U (lj.trans Jκ)
    ((U.limit.reach hreg U.lt.le).2.lower (D.low.trans (pv.le.trans vl)) lt)
    lt Pos (by simp [Base]) dB BL FL Mf (Rows _ rf ((reach_le R).trans_lt V) fNC.no_step Mf)
  let f' := restoreThrough d f
  have Same (z) (L : d < z) : f' z = f z := if_neg L.not_ge
  have Fc : u ≤ f' u := (fa.trans (Pos.mono _ dB _ uB du)).le.trans_eq (Same _ du).symm
  have Guard : ∀ z ∈ Pack.guard, z ≤ f' z := by
    intro z m
    have H := Pack.guard_sound _ m
    rw [Same _ H.2.choose_spec.1]
    exact H.1.le.trans (fa.trans (Pos.mono _ dB _ (PL (Pack.guard_mem m)) H.2.choose_spec.1)).le
  have Propagate (z) (Z : z ∈ Origins) :
      z ≤ f' z ∧ PinnedFrom d z (f' z) := by
    have E := Origin _ Z
    have za := (Finset.mem_filter.mp Z).1
    have zB := PL za
    have ds : d < f z := df.trans (Pos.mono _ dB _ zB E.low)
    have za' := E.lt.trans fa
    have Fz := Pos.mono _ dB _ zB E.low
    have Bz := za'.trans Fz
    have zs : succ z ∈ Base := by simp [Base, Finset.mem_image_of_mem succ Z]
    have Pin := (QuietObstruction.direct hreg U ((MA _ Z).choose_spec.trim (SU z))
      ((su _ Z).trans ((reach_le Ul).trans lt))).map Pos dB zB zs
    have First : PinnedFrom d z (f d) := by
      rcases (reach_le R).eq_or_lt with E' | E'
      · exact E'.symm ▸ Inherit _ E
      exact (Inherit _ E).trim hreg za' R
    have Second : PinnedFrom d (f d) (f z) := ⟨df, Fz, _, Pin⟩
    have Rise := pinned_trans hreg First Second
    exact ⟨Bz.le.trans_eq (Same _ E.low).symm, (Same _ E.low).symm ▸ Rise⟩
  have OM : OriginMoves d u Pack.test f' := by
    intro z m H
    have E := Propagate _ (Finset.mem_filter.mpr ⟨m, H⟩)
    exact ⟨E.1, fun _ => E.2⟩
  have RI : RowsAtImages (o) d u t κ Pack.test f' := by
    intro z m H
    have E := Propagate _ (Finset.mem_filter.mpr ⟨m, H⟩)
    have Fz : f' z ≤ l := by
      rw [Same _ E.2.low]
      exact FL _ (PL m)
    have A := Origin _ (Finset.mem_filter.mpr ⟨m, H⟩)
    have rz : r₀ ≤ z := PB.source_above ru A.low A.reach
    have G := (A.pin.choose_spec.pull (reach_refl _) A.lt K).map Pos (PL m) uB kB
    have C := G.cofinal (Pos.mono _ (PL m) _ uB A.lt)
    exact Rows _ (rz.trans E.1) (Fz.trans_lt lj) ((Same _ A.low).symm ▸ C.no_step)
      (E.2.active hreg (A.above hreg Mu))
  have F'L (z) (m : z ∈ Pack.test) : f' z ≤ l := by
    unfold f' restoreThrough
    split
    exacts [BL _ (PL m), FL _ (PL m)]
  have Fk : k ≤ f' k := le_of_not_gt (K.2 (Fc.trans_lt (Norm.mono _ uB _ kB K.lt)))
  let g' := restoreThrough k f'
  have Copy : PosCopy s u H g' := by
    refine ⟨fun _ m _ r => restore_order Norm.mono kB Fk _ (PL (Pack.contains m)) _ (PL (Pack.contains r)),
      fun _ _ p => if_pos (p.le.trans K.le), ?_, ?_⟩
    · intro z m
      rcases le_or_gt z k with L | L
      · exact (show g' z = z from if_pos L).trans_lt (L.trans_lt (Fk.trans_lt (Norm.bound _ kB)))
      exact (show g' z = f' z from if_neg L.not_ge).trans_lt (Norm.bound _ (PL (Pack.contains m)))
    intro n x y e On
    exact Pack.preserve (Norm.restrict PL) F'L (if_pos le_rfl) Guard OM RI e On ((HL _ (On _ le_rfl).2).trans_lt Kroof.lt)
  have Rl := HT _ (fun _ m => m) _ _ _ Copy (fun _ _ L => if_pos (L.trans K.le))
  have Lk := kv.trans_le vl
  have Eq : g' l = f l := (show g' l = f' l from if_neg Lk.not_ge).trans (Same _ (du.trans (K.lt.trans Lk)))
  exact Ftop.not_ge (Rl.trans_eq Eq)

theorem skip_geometry_stops (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (Jκ : j < κ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (Rj : r₀ ≤ j) (B : j ≤ t)
    (Earlier : EarlierSourceGeometryFrom (o) d r₀ j t κ)
    (Rows : RowsFrom (o) d r₀ j t κ)
    (P : p ≤ v) (V : v < j) (C : j ≤ c) (N : j < c ∨ ¬Step j) :
    ChainStop d p v c := by
  classical
  by_contra Fail
  obtain ⟨v, ⟨pv, V, Fail⟩, Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {v | p ≤ v ∧ v < j ∧ ¬ChainStop d p v c} ⟨v, P, V, Fail⟩
  have pv' := pv.lt_of_ne fun e => Fail (e ▸ ChainStop.base d p c)
  have Rv : r₀ ≤ v := le_of_not_gt fun vr => Fail (PB.earlier_stop Rj D.low pv vr C N)
  have Stops (a) (L : a < v) (H : p ≤ a) : ChainStop d p a c :=
    of_not_not fun F => Min _ ⟨H, L.trans V, F⟩ L
  obtain ⟨L, _, _, Room⟩ := A.room pv' V
  obtain ⟨l, T⟩ := bounded_reach_top (Room v pv' le_rfl)
  exact skip_no_first_geometry_stop hreg U PB Jκ A D Rv pv' V B C N Earlier Rows Fail Stops T

theorem skip_first_origin_stop_impossible (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (Jκ : j < κ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (Rj : r₀ ≤ j) (B : j ≤ t) (C : j ≤ c) (N : j < c ∨ ¬Step j)
    (BP : b ≤ p) (P : PinnedFrom d b r) (RJ : r < j) (PV : p < v) (V : Reach v r)
    (Rows : RowsFrom (o) d r₀ j t κ)
    (Small : ∀ a < b, a ≤ p → PinnedFrom d a r → OriginStop (o) d p a r c)
    (Stops : ∀ a < v, p ≤ a → Reach a r → OriginStop (o) d p b a c)
    (Fail : ¬OriginStop (o) d p b v c) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have rp : r₀ ≤ p := (PB.parent_above Rj D A).resolve_left (P.low.trans_le BP).ne'
  have vj := (reach_le V).trans_lt RJ
  have Pbv := P.trim hreg (BP.trans_lt PV) V
  have Mb := P.start hreg D BP (PV.le.trans (reach_le V))
  have Mv := Pbv.active hreg Mb
  have pR := A.reach.lower PV.le vj.le
  have Q : ReachCofinal v v := by
    by_contra NC
    have No : ¬ReachCofinal v v := NC
    unfold ReachCofinal at NC
    push Not at NC
    obtain ⟨a, H, Last⟩ := NC
    obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder v
    have kj := le_of_not_gt (K.2 vj)
    have kc : k < c := kj.eq_or_lt.elim
      (fun e => e.trans_lt (N.resolve_right fun h => h ⟨_, e ▸ K⟩)) (fun e => e.trans_le C)
    have Dir := Pbv.pin.choose_spec.pull (reach_refl _) Pbv.lt K
    let F : Finset Ω := {b, v, k}
    have LF (z) (m : z ∈ F) : z < c := by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with rfl | rfl | rfl
      exacts [Pbv.lt.trans (K.lt.trans kc), K.lt.trans kc, kc]
    obtain ⟨G, s, f, Copy, _, g, R⟩ := first_origin_stop_failure_above hreg pR PV V Fail Stops LF H
    have E : f b = v := (reach_le R).eq_or_lt.resolve_right (fun L => Last _ g L R)
    have GP := Dir.map Copy.pos (Copy.subset (by simp [F])) (Copy.subset (by simp [F])) (Copy.subset (by simp [F]))
    exact No (E ▸ GP.cofinal (Copy.pos.mono _ (Copy.subset (by simp [F])) _ (Copy.subset (by simp [F])) Pbv.lt))
  obtain ⟨L, _, Lj, Room⟩ := A.room PV vj
  obtain ⟨l, T⟩ := bounded_reach_top (Room v PV le_rfl)
  have lj := (Room v PV le_rfl l T.1).trans_lt Lj
  have lt : l ≤ t := lj.le.trans B
  have Rvl : Reach v l := T.1
  have vl := reach_le Rvl
  obtain ⟨cut, _, cv, Tail⟩ := final_top_class hreg T
    (fun x g H w R => (Room _ g H _ R).trans Lj.le) PV
  obtain ⟨u, g, uv, Ru, NC, Inherit⟩ := compatible_child_cofinal hreg U (vj.le.trans B) Mv Q
    _ (max_lt cv PV)
  have cu := (le_max_left _ _).trans_lt g
  have pu := (le_max_right _ _).trans_lt g
  have bu := BP.trans_lt pu
  have du := P.low.trans bu
  have ru : r₀ ≤ u := rp.trans pu.le
  have Mu := (ChainActive.before hreg (.inr Mv) Ru du.le).resolve_left du.ne'
  have uTop := Tail _ cu Ru
  have Ul : Reach u l := uTop.1
  have PU := A.reach.lower pu.le (uv.le.trans vj.le)
  have Pb := Pbv.trim hreg bu Ru
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder u
  have kv : k < v := (le_of_not_gt (K.2 uv)).lt_of_ne fun e => Q.no_step ⟨_, e ▸ K⟩
  obtain ⟨k₀, K₀⟩ := exists_covBy_of_noMaxOrder p
  have k₀u := le_of_not_gt (K₀.2 pu)
  obtain ⟨roof, Kroof⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨H, HL, HT⟩ := max_level hreg ((botElem_le hreg _).trans_lt du) uTop
  have uRow := Rows _ ru (uv.trans vj) (no_step_of_reach Ru uv) Mu
  obtain ⟨Pack⟩ := PB.repair_standard hreg U ru (uv.trans vj) Mu K (kv.le.trans vl) Ul lt (lj.trans Jκ)
    uRow Rows (c := roof) H HL
  let Roots := Pack.test.filter (NeedsPin d u)
  have Origin (z) (m : z ∈ Roots) : PinnedFrom d z u :=
    ((Finset.mem_filter.mp m).2).elim id (fun h => (NC h.2).elim)
  let Low := Roots.filter (· < b)
  have LowPins (z) (m : z ∈ Low) : PinnedFrom d z r := by
    obtain ⟨Rm, Z⟩ := Finset.mem_filter.mp m
    have HO := Origin _ Rm
    exact pinned_trans hreg (HO.trim hreg Z Pb.reach) P
  have Supplies (z) (m : z ∈ Low) : OriginStop (o) d p z r c :=
    Small _ (Finset.mem_filter.mp m).2 ((Finset.mem_filter.mp m).2.le.trans BP) (LowPins _ m)
  let Tests := fun z => if h : z ∈ Low then (Supplies _ h).choose else ∅
  have TestSpec (z) (m : z ∈ Low) :
      (∀ z' ∈ Tests z, z' < c) ∧
      ∀ ⦃G s f⦄, AnchorCopy s (o) d p (Tests z) G f → Reach (f z) r → f z ≤ p := by
    simpa only [Tests, dif_pos m] using (Supplies _ m).choose_spec
  let succ (z : Ω) : Ω := (exists_covBy_of_noMaxOrder z).choose
  have SU (z) : z ⋖ succ z := (exists_covBy_of_noMaxOrder z).choose_spec
  let Base := {o, d, b, p, k₀, u, k, l} ∪ (Pack.test ∪ Roots.image succ)
  have BL (z) (m : z ∈ Base) : z ≤ l := by
    simp only [Base, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m | m
    exacts [botElem_le hreg _, du.le.trans (reach_le Ul), bu.le.trans (reach_le Ul), pu.le.trans (reach_le Ul),
      k₀u.trans (reach_le Ul), reach_le Ul, kv.le.trans vl, le_rfl,
      (Pack.test_range _ m).elim (HL _) (fun w => w.trans (kv.le.trans vl)),
      (Finset.mem_image.mp m).elim (fun z ⟨m, E⟩ =>
        E ▸ (le_of_not_gt ((SU z).2 (Origin _ m).lt)).trans (reach_le Ul))]
  have PL : Pack.test ⊆ Base := fun _ m => by simp [Base, m]
  let Set' := Base ∪ Low.biUnion Tests
  have LL (z) (m : z ∈ Set') : z < c := by
    rcases Finset.mem_union.mp m with m | m
    · exact (BL _ m).trans_lt (lj.trans_le C)
    obtain ⟨a, h, ma⟩ := Finset.mem_biUnion.mp m
    exact (TestSpec _ h).1 _ ma
  obtain ⟨G, s, f, Copy, Fb, fu, R, Top, Ftop⟩ := first_origin_stop_lowers_top hreg A BP P PV V RJ C N
    Fail Stops T LL uv
  have BG : Base ⊆ G := Finset.subset_union_left.trans Copy.subset
  have BC : Base ⊆ Set' := Finset.subset_union_left
  have dB : d ∈ Base := by simp [Base]
  have bB : b ∈ Base := by simp [Base]
  have pB : p ∈ Base := by simp [Base]
  have k₀B : k₀ ∈ Base := by simp [Base]
  have uB : u ∈ Base := by simp [Base]
  have kB : k ∈ Base := by simp [Base]
  have lB : l ∈ Base := by simp [Base]
  have Pos := Copy.pos.restrict BG
  have FL (z) (m : z ∈ Base) : f z ≤ l := (BL _ m).eq_or_lt.elim
    (fun e => (congrArg f e).le.trans Ftop.le) (fun e => (Pos.mono _ m _ lB e).le.trans Ftop.le)
  have Rd : Reach d b := (U.limit.reach hreg U.lt.le).2.lower P.low.le (BP.trans (PV.le.trans (vj.le.trans B)))
  have Fdv : Reach (f d) v := reach_trans (Pos.keep _ _ _ Rd (fun _ _ => ⟨dB, bB⟩)) R
  have Norm : PosCopy s d Base (restoreThrough d f) := by
    rcases Copy.base_low.eq_or_lt with X | X
    · have E (z) (m : z ∈ Base) : restoreThrough d f z = f z := by
        rcases le_or_gt z d with L | L
        · rcases L.eq_or_lt with e | e
          · subst z
            exact (if_pos le_rfl).trans X
          exact (if_pos e.le).trans (Pos.fix _ m e).symm
        exact if_neg L.not_ge
      exact ⟨fun _ m _ n h => (E _ m).trans_lt ((Pos.mono _ m _ n h).trans_eq (E _ n).symm),
        fun _ _ h => if_pos h.le, fun _ m => (E _ m).trans_lt (Pos.bound _ m),
        fun n x y e On => (Pos.keep _ _ _ e On).congr
          (fun _ r => (E _ (On _ r).1).symm) (fun _ r => (E _ (On _ r).2).symm)⟩
    have fv := Copy.base_high.trans_lt PV
    have Mf := (ChainActive.before hreg (.inr Mv) Fdv X.le).resolve_left X.ne'
    have rfd : r₀ ≤ f d := PB.source_above (rp.trans PV.le) X Fdv
    exact local_normalize_stop_base hreg U (lj.trans Jκ)
      ((U.limit.reach hreg U.lt.le).2.lower (D.low.trans (PV.le.trans vl)) lt)
      lt Pos (by simp [Base]) dB BL FL Mf (Rows _ rfd (fv.trans vj) (no_step_of_reach Fdv fv) Mf)
  let f' := restoreThrough d f
  have Fold (z) (L : d < z) : f' z = f z := if_neg L.not_ge
  have FU : u ≤ f' u := (fu.trans (Pos.mono _ bB _ uB bu)).le.trans_eq (Fold _ du).symm
  have Fk := le_of_not_gt (K.2 (FU.trans_lt (Norm.mono _ uB _ kB K.lt)))
  have MarkLow (z) (m : z ∈ Base) (T : Compatible d z u) (M : AnyMotion (o) d z) (Z : z ≤ p) :
      z ≤ f z := by
    have Comp : Compatible d z p :=
      ⟨Z, T.reach.lower Z pu.le, fun x X => (T.inherit _ X).trim hreg (X.lt.trans_le Z) PU⟩
    exact Copy.origins _ (BC m) Comp M
  have Control (z) (m : z ∈ Pack.guard) : z ≤ f' z := by
    obtain ⟨T, M⟩ := Pack.guard_sound _ m
    have ZB := PL (Pack.guard_mem m)
    rw [Fold _ M.choose_spec.1]
    by_cases L : z ≤ p
    · exact MarkLow _ ZB T M L
    have bz := BP.trans_lt (lt_of_not_ge L)
    exact T.le.trans ((fu.trans (Pos.mono _ bB _ ZB bz)).le)
  have Transport (z) (m : z ∈ Roots) :
      z ≤ f' z ∧ (z < f' z → PinnedFrom d z (f' z)) ∧ SourceRow (o) d (f' z) t κ := by
    have O := Origin _ m
    have ZB := PL (Finset.mem_filter.mp m).1
    have Map := (O.pin.choose_spec.pull (reach_refl _) O.lt K).map Pos ZB uB kB
    have Cof := Map.cofinal (Pos.mono _ ZB _ uB O.lt)
    have Az := O.above hreg Mu
    have fD := D.low.trans_lt Fb
    have FM := (ChainActive.before hreg (.inr Mv) R fD.le).resolve_left fD.ne'
    have T' : z ≤ f z ∧ (z < f z → PinnedFrom d z (f z)) ∧ AnyMotion (o) d (f z) := by
      rcases lt_trichotomy z b with zb | rfl | bz
      · have zL : z ∈ Low := Finset.mem_filter.mpr ⟨m, zb⟩
        have Rzb : Reach z b := O.reach.lower zb.le bu.le
        have FRzb : Reach (f z) (f b) := Pos.keep _ _ _ Rzb (fun _ _ => ⟨ZB, bB⟩)
        have I : Tests z ⊆ Set' := fun _ m =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, zL, m⟩)
        have Fzp := (TestSpec _ zL).2 (Copy.restrict_left I) (reach_trans FRzb (reach_trans R V))
        have zp := zb.trans_le BP
        have Op := O.trim hreg zp PU
        have Kp := (Op.pin.choose_spec.pull (reach_refl _) Op.lt K₀).map Pos ZB pB k₀B
        have Mid := Kp.reach.lower Fzp Copy.anchor
        have fz := Copy.origins _ (BC ZB) (Compatible.origin hreg Op) Az
        exact ⟨fz, fun L => Op.trim hreg L Mid,
          (ChainActive.before hreg D Mid (O.low.trans_le fz).le).resolve_left
            (O.low.trans_le fz).ne'⟩
      · have F := Inherit _ O
        have Rise : PinnedFrom d z (f z) := by
          rcases (reach_le R).eq_or_lt with e | e
          · exact e.symm ▸ F
          exact F.trim hreg (BP.trans_lt Fb) R
        exact ⟨(BP.trans_lt Fb).le, fun _ => Rise, FM⟩
      have Vz := reach_trans O.reach Ru
      have Old := Pbv.trim hreg bz Vz
      have zs : succ z ∈ Base := by simp [Base, Finset.mem_image_of_mem succ m]
      have bF := (Old.pin.choose_spec.pull (reach_refl _) Old.lt (SU z)).map Pos bB ZB zs
      have Hf : f b < f z := Pos.mono _ bB _ ZB bz
      have First : PinnedFrom d z (f b) := by
        rcases (reach_le R).eq_or_lt with e | e
        · exact e.symm ▸ Inherit _ O
        exact (Inherit _ O).trim hreg (O.lt.trans fu) R
      have Second : PinnedFrom d (f b) (f z) := ⟨fD, Hf, _, bF⟩
      exact ⟨(O.lt.trans (fu.trans Hf)).le, fun _ => pinned_trans hreg First Second, Second.active hreg FM⟩
    have L := Fold _ O.low
    have rz : r₀ ≤ z := PB.source_above ru O.low O.reach
    refine ⟨T'.1.trans_eq L.symm, ?_, ?_⟩
    · intro E
      exact L.symm ▸ T'.2.1 (E.trans_eq L)
    have fZ := (FL _ ZB).trans_lt lj
    exact L.symm ▸ Rows _ (rz.trans T'.1) fZ Cof.no_step T'.2.2
  let g := restoreThrough k f'
  have Copy' : PosCopy s u H g := by
    refine ⟨fun _ m _ r => restore_order Norm.mono kB Fk _ (PL (Pack.contains m)) _ (PL (Pack.contains r)),
      fun _ _ e => if_pos (e.le.trans K.le), ?_, ?_⟩
    · intro z m
      rcases le_or_gt z k with L | L
      · exact (show g z = z from if_pos L).trans_lt (L.trans_lt (Fk.trans_lt (Norm.bound _ kB)))
      exact (show g z = f' z from if_neg L.not_ge).trans_lt (Norm.bound _ (PL (Pack.contains m)))
    intro n x y e On
    refine Pack.preserve (Norm.restrict PL) ?_ (if_pos le_rfl) Control ?_ ?_ e On ((HL _ (On _ le_rfl).2).trans_lt Kroof.lt)
    · intro z m
      unfold restoreThrough
      split
      exacts [BL _ (PL m), FL _ (PL m)]
    · intro z m N
      have T := Transport _ (Finset.mem_filter.mpr ⟨m, N⟩)
      exact ⟨T.1, T.2.1⟩
    · intro z m N
      exact (Transport _ (Finset.mem_filter.mpr ⟨m, N⟩)).2.2
  have Lf := HT _ (fun _ m => m) _ _ _ Copy' (fun _ _ L => if_pos (L.trans K.le))
  have Lk := kv.trans_le vl
  have Eq : g l = f l := (show g l = f' l from if_neg Lk.not_ge).trans (Fold _ (du.trans (K.lt.trans Lk)))
  exact Ftop.not_ge (Lf.trans_eq Eq)

theorem skip_origin_stops (U : QuietObstruction q d t δ)
    (PB : ProtectedBelow (o) d r₀ t δ) (Jκ : j < κ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (Rj : r₀ ≤ j) (B : j ≤ t) (C : j ≤ c) (N : j < c ∨ ¬Step j)
    (Rows : RowsFrom (o) d r₀ j t κ)
    (PJ : p ≤ r) (RJ : r < j) (BP : b ≤ p) (P : PinnedFrom d b r) :
    OriginStop (o) d p b r c := by
  classical
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    by_contra F
    obtain ⟨v, ⟨PV, V, Fail⟩, Min⟩ := (@wellFounded_lt Ω _ _).has_min
      {v | p ≤ v ∧ Reach v r ∧ ¬OriginStop (o) d p b v c} ⟨r, PJ, reach_refl _, F⟩
    have G := PV.lt_of_ne (fun e => Fail (e ▸ (origin_stop_at_anchor : OriginStop (o) d p b p c)))
    have Stops (a) (L : a < v) (Pa : p ≤ a) (R : Reach a r) : OriginStop (o) d p b a c :=
      of_not_not fun F => Min _ ⟨Pa, R, F⟩ L
    exact skip_first_origin_stop_impossible hreg U PB Jκ A D Rj B C N BP P RJ G V Rows ih Stops Fail

#print axioms skip_fix_from_parent
#print axioms skip_parent_child_no_age
#print axioms skip_no_age_to_child
#print axioms skip_levels_to_child
#print axioms skip_geometry_stops
#print axioms skip_origin_stops

end LogicUnity.CrossRepo.JointPinsClosure
