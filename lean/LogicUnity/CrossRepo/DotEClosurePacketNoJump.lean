import LogicUnity.CrossRepo.DotEClosurePacketHorizon
import LogicUnity.CrossRepo.GeminiEClosureHorizon

/-!
# Refutation of the Non-Cofinal Jump Branch and Cofinal Horizon Classification for E-CLOSURE

Building on `GeminiEClosureHorizon.gap_at_max_fixed_below`, we eliminate **Branch B**
(the non-cofinal jump-row obstruction at `u_max`) in ZFC and classify moves at the forced
first cofinal horizon `u ∈ (j, l)`:

1. **`skip_parent_child_no_age_le` and `no_age_above_unreached_in_band`**:
   Lifts `skip_fix_from_parent` .. `skip_parent_child_no_age` from `ChainActive (o) d p`
   to arbitrary cuts `d ≤ p`, and proves that for every unreached nonstep `v ∈ [j, u_hi]`
   with parent `p` (`p = r ∨ (j ≤ p ∧ p < v)`), cut `k_p` (`p ≤ k_p`), and nested
   `SourceGeometry (o) d k_p v t δ l_v`, `∀ z > l_v, ¬ Age k_p v z` holds unconditionally.
2. **`blockThrough_of_unreached_parent_child` and `exists_reaching_ancestor_blockThrough`**:
   Combines `¬ Age k_p v b_v` (`l_v ⋖ b_v`) with `RootGuard (o) d p k_p l_v` (`restoreThrough k_p f`)
   to obtain relative blocking `BlockThrough d p v l_v`, and descends along `ReachParent`
   to an ancestor `p*` (`p* = r ∨ (j ≤ p* ∧ p* < v)`) carrying `RowGuard d p* t δ`,
   `Reach p* y_hi`, and `BlockThrough d p* v l_cut` with `v < l_cut < y_hi`.
3. **`no_jump_row_of_fixedBelow_noCofinal` and `fixedBelow_succ_of_noCofinal`**:
   Proves directly that whenever `[j, u]` (`u ≤ l`) carries `FixedBelow` and has no cofinal
   points, **no** marked row below `δ` can move `x i = u` upward, so `FixedBelow d u' δ`
   automatically advances across `u ⋖ u'`. In particular, **Branch B of `gap_at_max_fixed_below`
   is impossible**.
4. **`cofinal_horizon_marked_move` and `gap_forces_first_cofinal_horizon`**:
   Deduces unconditionally from `S_E < C_E` that a first cofinal point `u ∈ (j, l)` exists
   (`ReachCofinal u u`, `∀ z ∈ [j, u), ¬ ReachCofinal z z`, `∀ z ∈ [j, u], FixedBelow d z δ`),
   with greatest reach `l_u ∈ (u, l]`, such that every marked row moving `x i = u` upward
   satisfies `FixThrough d n x y`, `y i ≤ l_u`, `Reach u (y i)`, `y i ⋖ y n`, and
   `Motion d (y n) u (y i)`. Consequently, at `u ⋖ u_succ`, either:
   - **Quiet cofinal horizon:** `FixedBelow d u_succ δ ∧ RowGuard d u t δ`, or
   - **Moving cofinal horizon:** there exist `w_u ∈ (u, l_u]` and `k_u < δ` with `Reach u w_u`,
     `w_u ⋖ k_u`, `Motion d k_u u w_u`, and `(AnyMotion (o) d u → DirectPin u w_u k_u ∧ w_u < l_u)`.
-/

namespace LogicUnity.CrossRepo.DotEClosurePacketNoJump
open DotEClosureSubcapCover DotEClosurePacketGeometry DotEClosurePacketLayer

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsCutPrefixLowering (replacePrefix)
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open LogicUnity.CrossRepo.JointPinsClosureClusterSite
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit (QuietObstruction)
open LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureLimitHorizon
open LogicUnity.CrossRepo.DotEClosurePacketHorizon
open LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryWindow
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlan
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanPinnedFix
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyLeastCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralRestore
  LogicUnity.CrossRepo.DotJointPinsReachLimitMovingWindow
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlainRows
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginOrder
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorCatalog
  LogicUnity.CrossRepo.DotJointPinsReachLimitRestoreOrigin
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanBuild
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighLanding
  LogicUnity.CrossRepo.DotJointPinsReachLimitInputGraphCover
  LogicUnity.CrossRepo.DotJointPinsReachLimitLandingPrefixRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitOutputHorizon
  LogicUnity.CrossRepo.DotJointPinsReachLimitCapParameter
  LogicUnity.CrossRepo.DotJointPinsReachLimitExactLandingAlternative
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighParentCopy
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryOriginCap
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitPivot
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail
  LogicUnity.CrossRepo.DotJointPinsReachLimitStopFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanFixed
  LogicUnity.CrossRepo.DotJointPinsReachLimitLocalOriginCap
  LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyWeakRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitNormalizeStop
  LogicUnity.CrossRepo.DotJointPinsReachLimitIntegratedEFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInterior
  LogicUnity.CrossRepo.DotJointPinsReachLimitCoreReduction
  LogicUnity.CrossRepo.DotJointPinsReachLimitPathTrap
  LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalRankFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyInteriorTop
  LogicUnity.CrossRepo.DotJointPinsReachLimitSingleOrigin
  LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitMark
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginReset
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowInduction
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlain
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlainTail
  LogicUnity.CrossRepo.DotJointPinsReachLimitLeastCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitPacketKeep
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPacketKeep
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyEscape
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanBuild
  LogicUnity.CrossRepo.DotJointPinsReachLimitAllOriginFloor
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBasePlan
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalDirect
  LogicUnity.CrossRepo.DotJointPinsReachLimitOutgoingHorizon
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeneralRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitRows
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginStopGeometry
  LogicUnity.CrossRepo.DotJointPinsReachLimitCapObstruction
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryStopFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitHeight
  LogicUnity.CrossRepo.DotJointPinsReachLimitParentHorizonTest
  LogicUnity.CrossRepo.DotJointPinsReachLimitLocalFixedStamp
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighTopRespond
  LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteHorizonCore

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `PrefixLevel` is upward monotone in its fixed prefix parameter. -/
theorem prefixLevel_mono_left {q₁ q₂ a : Ω} (hq : q₁ ≤ q₂) (H : PrefixLevel q₁ a) :
    PrefixLevel q₂ a := by
  obtain ⟨A, LA, WA⟩ := H
  exact ⟨A, LA, fun F Sub v u f P fix => WA F Sub v u f P fun z hz zq => fix z hz (zq.trans hq)⟩

section ParentCutNoAge

variable {a b c d p q r t w k l v j δ κ : Ω}
variable {m n s i : ℕ} {x y z : ℕ → Ω} {F : Finset Ω} {f : Ω → Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

include hreg in
theorem skip_fix_from_parent_le (U : QuietObstruction q d t δ)
    (dp : d ≤ p) (G : SourceGeometry (o) d p a t κ l)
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
    (reach_le R) Md ⟨w, sw, dp.trans pw, wk⟩

include hreg in
theorem skip_marked_parent_restore_le (U : QuietObstruction q d t δ)
    (dp : d ≤ p) (G : SourceGeometry (o) d p a t κ l)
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
  obtain ⟨g, Q, J⟩ := skip_fix_from_parent_le hreg U dp G Lκ SB M K e h yl s R Md Marks Eq
    ⟨w, sw, pw, wb.trans (L.le.trans K.le)⟩ A H
  exact ⟨g, Q, fun _ m b' => J _ m (b'.trans (L.le.trans K.le))⟩

include hreg in
theorem skip_parent_restore_le (U : QuietObstruction q d t δ)
    (dp : d ≤ p) (G : SourceGeometry (o) d p a t κ l)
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
  have da := dp.trans_lt G.parent.lt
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
        · exact skip_marked_parent_restore_le hreg U dp G Lκ SB M e m P B L Z yl s R Md Marks Eq
        have Pc := H.resolve_left (fun r => G.parent.no_cofinal (r ▸ Cof))
        have cF := Cat c Least
        have Cp := origin_before_parent G.parent Pc
        have E' := fix c cF Cp
        have A' := Pin.map P cF Di Dn
        have Cy := P.mono _ cF _ Di X.motion.1
        rw [E'] at A' Cy
        have Mc := Pc.above hreg M
        have Rc := SB Pc.lt Mc Pc.reach
        have H' := local_source_row_forces_pin_step hreg U A' Mc.choose_spec.1.le Cy
          ((P.bound _ Dn).le.trans (G.longer.le.trans T)) ((P.bound _ Dn).trans (G.longer.trans Lκ)) Rc
        exact X.restore s e m P.mono B Z (Cp.trans pb) W H' A'
      have X := QuietObstruction.exceptional hreg U e V s (da.le.trans g) (Y.trans T) Md
      have Pin := QuietObstruction.direct hreg U X.motion (yl.trans T)
      have A' := Pin.map P dF Di Dn
      have Dy := P.mono _ dF _ Di X.motion.1
      rw [fix _ dF dp] at A' Dy
      have H' := U.immediate hreg (A'.motion ((botElem_le hreg _).trans_lt U.limit.1) Dy)
      exact X.restore s e m P.mono B Z (dp.trans pb) W H' A'
    have Ctl := (G.row.ordinary hreg M da).local_control hreg U da M G.top.1 T Lκ
    exact Ctl.lower_high hreg e m P B L Z yl (g.trans_lt (e.shape.right _ _ s le_rfl)) s g
  push Not at J
  exact lower_flat e m P B A pb L Z G.flat G.parent.reach
    ((show Reach a l from G.top.1).lower h yl) h (P.bound _ (m _ le_rfl).2) I J

include hreg in
theorem skip_parent_child_no_age_le (U : QuietObstruction q d t δ)
    (dp : d ≤ p) (G : SourceGeometry (o) d p a t κ l)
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
  have db := dp.trans pb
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
  exact skip_parent_restore_le hreg U dp G Lκ SB P fixed B J dT pb ba Z Cut e
    (fun _ r => ⟨I (m _ r).1, I (m _ r).2⟩) (TL _ (I (m _ le_rfl).2))
    (fun _ h => Sub (Cat _ _ _ e m _ h))

end ParentCutNoAge

section BandDescentAndNoJump

variable {a b c d p q r t w k l v j δ u u_hi y_hi : Ω}
variable {n i : ℕ} {x y : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

variable (B : PacketFarRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (Xmax : MaxPacketCover hreg d r t δ)

include hreg B U Xmax in
/-- Every `v ∈ [j, u_hi]` (where `u_hi ≤ l` carries `FixedBelow` on `[j, u_hi]` and has no
cofinal points strictly below `u_hi`) satisfies `SourceRowsBefore (o) d v t δ`. -/
theorem sourceRowsBefore_in_band (L : LayerEnd c j) (ul : u_hi ≤ l)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    (noC : ∀ z, j ≤ z → z < u_hi → ¬ReachCofinal z z)
    (jv : j ≤ v) (vu : v ≤ u_hi) :
    SourceRowsBefore (o) d v t δ := by
  intro z zv Mz Rzv
  have rv : r ≤ v := (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jv))).le
  have rz : r ≤ z := B.below.source_above rv Mz.choose_spec.1 Rzv
  rcases rz.eq_or_lt with rfl | rz'
  · exact B.top.row
  rcases le_or_gt z c with zc | cz
  · have S := B.roof.local_seal hreg U B.below.low
    exact ((L.lt.trans_le jv).not_ge (S.test.isolates S.low S.reach rz' zc Rzv)).elim
  rcases lt_or_ge z j with zj | jz
  · have Fz : FiniteLayer c z := (L.all _ zj).resolve_left cz.not_gt
    exact (no_step_of_reach Rzv zv (step_of_finiteLayer_lt Fz cz)).elim
  have Nz : ¬Step z := no_step_of_reach Rzv zv
  have zu : z < u_hi := zv.trans_le vu
  have Rwz : RowGuard d z t δ :=
    rowGuard_of_fixedBelow_noCofinal hreg B U Xmax L ul Hbelow noC z jz zu.le Nz (noC z jz zu)
  have noCz_below : ∀ w', j ≤ w' → w' < z → ¬ReachCofinal w' w' :=
    fun w' jw wz => noC w' jw (wz.trans zu)
  exact sourceRow_of_rowGuard hreg Rwz (no_incomingPin_of_noCofinal_below hreg B U L jz noCz_below)

include hreg B U Xmax in
/-- No `Age p b' v` can hold to any `v ∈ [j, u_hi]` above a parent `p`
(`p = r ∨ (j ≤ p ∧ p < v)`) with `ReachParent p v`. -/
theorem no_age_to_child_in_band (L : LayerEnd c j) (ul : u_hi ≤ l)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    (noC : ∀ z, j ≤ z → z < u_hi → ¬ReachCofinal z z)
    {b' : Ω} (ploc : p = r ∨ (j ≤ p ∧ p < v))
    (jv : j ≤ v) (vu : v ≤ u_hi) (Ppv : ReachParent p v)
    (bv : b' < v) (H : Age p b' v) : False := by
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  obtain ⟨a', pa', a'b, R, Lev⟩ := first_age hreg H
  have a'v : a' < v := a'b.trans_lt bv
  have Na' : ¬Step a' := by
    rintro ⟨z, K⟩
    have P : PrefixLevel p z := by
      rcases (K.le_of_lt pa').eq_or_lt with e | h
      · exact e ▸ PrefixLevel.base _
      obtain ⟨s', zs, sa, Ps⟩ := Lev _ h K.lt
      exact (le_antisymm (K.le_of_lt sa) zs) ▸ Ps
    exact a'v.not_ge ((P.next K).blocks R le_rfl)
  have Pa' : ReachParent p a' := by
    refine ⟨pa', Ppv.reach.lower pa'.le a'v.le, ?_⟩
    intro c' pc' ca' T
    obtain ⟨s', cs, sa, Ps⟩ := Lev _ pc' ca'
    have Rd : Age p c' v := E.comp (E.param T pc') R
    exact (sa.trans a'v).not_ge (Ps.blocks Rd cs)
  rcases lt_or_ge a' j with a'j | ja'
  · rcases ploc with hp_eq | ⟨jp, _⟩
    · subst hp_eq
      obtain ⟨b₀, a'b₀, b₀j, Pb₀⟩ :=
        B.levels hreg L (B.roof.relative_roof hreg U B.below.low) pa' a'j
      exact (b₀j.trans_le jv).not_ge (Pb₀.blocks R a'b₀)
    · exact (a'j.not_ge (jp.trans pa'.le)).elim
  · have a'u : a' < u_hi := a'v.trans_le vu
    have noCa' : ∀ z, j ≤ z → z ≤ a' → ¬ReachCofinal z z :=
      fun z jz za' => noC z jz (za'.trans_lt a'u)
    have Ha' : FixedBelow d a' δ := Hbelow a' ja' a'u.le
    have Ra' : RowGuard d a' t δ :=
      rowGuard_of_fixedBelow_noCofinal hreg B U Xmax L ul Hbelow noC a' ja' a'u.le Na'
        (noC a' ja' a'u)
    have nRa'v : ¬Reach a' v := Ppv.gap a' pa' a'v
    have vl : v ≤ l := vu.trans ul
    obtain ⟨_, l_a, _, _, a'_lt_la, la_lt_v, SGa⟩ :=
      sourceGeometry_of_unreached hreg B U Xmax L ja' (a'v.le.trans vl) Na' noCa' Ha' Ra' a'v vl nRa'v
    have Flat_a' : FlatRoof p a' :=
      flatRoof_of_le (Ha'.flat hreg U ((a'v.le.trans vl).trans B.top.bound) Na') dp
    have SGa' : SourceGeometry (o) d p a' t δ l_a :=
      ⟨Pa', Na', SGa.row, Flat_a', a'_lt_la, SGa.top, SGa.bound⟩
    have SBa' : SourceRowsBefore (o) d a' t δ :=
      sourceRowsBefore_in_band hreg B U Xmax L ul Hbelow noC ja' a'u.le
    exact skip_parent_child_no_age_le hreg U dp SGa' (SGa.bound.trans_lt U.base.bound) SBa'
      Lev la_lt_v R

include hreg B U Xmax in
/-- For any `v ∈ [j, u_hi]` with parent `p` (`p = r ∨ (j ≤ p ∧ p < v)`) and
`SG : SourceGeometry (o) d p v t δ l_v`, no `Age p v z` holds for `z > l_v`. -/
theorem no_age_above_unreached_in_band (L : LayerEnd c j) (ul : u_hi ≤ l)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    (noC : ∀ z, j ≤ z → z < u_hi → ¬ReachCofinal z z)
    {l_v : Ω} (ploc : p = r ∨ (j ≤ p ∧ p < v))
    (jv : j ≤ v) (vu : v ≤ u_hi)
    (SG : SourceGeometry (o) d p v t δ l_v) :
    ∀ z, l_v < z → ¬Age p v z := by
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  have Lev : ∀ s', p < s' → s' < v → ∃ z, s' ≤ z ∧ z < v ∧ PrefixLevel p z :=
    fun s' ps sv => missing_age hreg ps sv.le
      (no_age_to_child_in_band hreg B U Xmax L ul Hbelow noC ploc jv vu SG.parent sv)
  have SBv : SourceRowsBefore (o) d v t δ :=
    sourceRowsBefore_in_band hreg B U Xmax L ul Hbelow noC jv vu
  intro z lv_lt_z Hage
  exact skip_parent_child_no_age_le hreg U dp SG (SG.bound.trans_lt U.base.bound) SBv
    Lev lv_lt_z Hage

include hreg B U Xmax in
/-- Relative parent-to-child blocking `BlockThrough d p v l_v` across an unreached nonstep
`v ∈ [j, u_hi]` carrying `SourceGeometry (o) d p v t δ l_v`. -/
theorem blockThrough_of_unreached_parent_child (L : LayerEnd c j) (ul : u_hi ≤ l)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    (noC : ∀ z, j ≤ z → z < u_hi → ¬ReachCofinal z z)
    {l_v : Ω} (jv : j ≤ v) (vu : v ≤ u_hi) (Nv : ¬Step v)
    (ploc : p = r ∨ (j ≤ p ∧ p < v)) (Rp : RowGuard d p t δ)
    (SG : SourceGeometry (o) d p v t δ l_v) :
    BlockThrough d p v l_v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  have hk_choice : ∃ k_p, (p = k_p ∨ p ⋖ k_p) ∧ k_p < v ∧ ¬AnyMotion (o) d k_p := by
    by_cases Mp : AnyMotion (o) d p
    · obtain ⟨k_p, Kp⟩ := exists_covBy_of_noMaxOrder p
      have kp_lt_v : k_p < v :=
        (le_of_not_gt (Kp.2 SG.parent.lt)).lt_of_ne fun e => Nv ⟨p, e ▸ Kp⟩
      have kp_le_t : k_p ≤ t := (kp_lt_v.trans SG.longer).le.trans SG.bound
      exact ⟨k_p, .inr Kp, kp_lt_v, QuietObstruction.safe_succ hreg U Mp Kp kp_le_t⟩
    · exact ⟨p, .inl rfl, SG.parent.lt, Mp⟩
  obtain ⟨k_p, Lkp, kp_lt_v, Nkp⟩ := hk_choice
  have pk : p ≤ k_p := Lkp.elim le_of_eq CovBy.le
  have dkp : d ≤ k_p := dp.trans pk
  have NoAge : ∀ z, l_v < z → ¬Age p v z :=
    no_age_above_unreached_in_band hreg B U Xmax L ul Hbelow noC ploc jv vu SG
  have R_p_lv : Reach p l_v := reach_trans SG.parent.reach SG.top.1
  have D_p : RootGuard (o) d p k_p l_v :=
    Rp.restrict dp R_p_lv (SG.bound.trans_lt U.base.bound) SG.bound Lkp Nkp
  obtain ⟨b_v, Kbv⟩ := exists_covBy_of_noMaxOrder l_v
  have hNo : ¬Age p v b_v := NoAge b_v Kbv.lt
  have hShape : Shape 1 (cons p (fun _ => v)) (cons p (fun _ => b_v)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ j₁ hij hj
      obtain ⟨rfl, rfl⟩ : i₁ = 0 ∧ j₁ = 1 := by omega
      exact SG.parent.lt
    · intro i₁ j₁ hij hj
      obtain ⟨rfl, rfl⟩ : i₁ = 0 ∧ j₁ = 1 := by omega
      exact SG.parent.lt.trans (SG.longer.trans Kbv.lt)
    · intro i₁ hi
      interval_cases i₁
      exacts [le_rfl, SG.longer.le.trans Kbv.le]
  have hTest : ∃ B_v : Finset Ω, (∀ w' ∈ B_v, w' < b_v) ∧
      ¬∃ g, Response 1 (cons p (fun _ => v)) (cons p (fun _ => b_v)) E E B_v g := by
    by_contra h
    push Not at h
    exact hNo (unfold_E.mpr ⟨hShape, h⟩)
  obtain ⟨B_v, hBlow, hNoResp⟩ := hTest
  have hBle : ∀ w' ∈ B_v, w' ≤ l_v := fun w' hw => Kbv.le_of_lt (hBlow w' hw)
  let G_test : Finset Ω := {o, d, p, k_p, v, l_v} ∪ B_v
  have YG : ∀ z ∈ G_test, z ≤ l_v := by
    intro z hz
    simp only [G_test, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    have kp_le_lv : k_p ≤ l_v := (kp_lt_v.trans SG.longer).le
    rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl) | hz
    exacts [botElem_le hreg _, dkp.trans kp_le_lv, pk.trans kp_le_lv, kp_le_lv,
      SG.longer.le, le_rfl, hBle z hz]
  refine ⟨G_test, YG, ?_⟩
  intro F Sub s' f P fd fp
  by_contra! fv
  have Q : PosCopy s' d G_test f := P.restrict Sub
  have O : o ∈ G_test := by simp [G_test]
  have dG : d ∈ G_test := by simp [G_test]
  have pG : p ∈ G_test := by simp [G_test]
  have kG : k_p ∈ G_test := by simp [G_test]
  have vG : v ∈ G_test := by simp [G_test]
  have lG : l_v ∈ G_test := by simp [G_test]
  have IB : B_v ⊆ G_test := Finset.subset_union_right
  have M_raise : k_p ≤ f k_p := D_p.raise Q.mono pG kG fp
  have fkp_lt_fv : f k_p < f v := Q.mono k_p kG v vG kp_lt_v
  have p_lt_fv : p < f v := pk.trans_lt (M_raise.trans_lt fkp_lt_fv)
  have R_fv_flv : Reach (f v) (f l_v) := Q.keep 0 _ _ SG.top.1 (fun _ _ => ⟨vG, lG⟩)
  have flv : f l_v < v := by
    by_contra! v_le_flv
    exact SG.parent.gap (f v) p_lt_fv fv (R_fv_flv.lower fv.le v_le_flv)
  have N_lt_v : ∀ z ∈ G_test, f z < v := fun z hz =>
    (YG z hz).eq_or_lt.elim (fun e => (congrArg f e).trans_lt flv)
      (fun g => (Q.mono z hz l_v lG g).trans flv)
  have fd_le_kp : f d ≤ k_p := fd.le.trans dkp
  have W : PosCopy s' k_p G_test (restoreThrough k_p f) := by
    refine ⟨restore_order Q.mono kG M_raise, fun _ _ g => if_pos g.le, ?_, ?_⟩
    · intro z hz
      rcases le_or_gt z k_p with g | g
      · exact (show restoreThrough k_p f z = z from if_pos g).trans_lt
          (g.trans_lt (M_raise.trans_lt (Q.bound _ kG)))
      · exact (show restoreThrough k_p f z = f z from if_neg g.not_ge).trans_lt (Q.bound _ hz)
    · intro m' x' y' e' m_on
      have b_mem := (m_on _ le_rfl).2
      exact D_p.keep hreg U SG.bound e' m_on Q O dG pG kG fp fd_le_kp
        (YG _ b_mem) ((N_lt_v _ b_mem).trans SG.longer).le ((YG _ b_mem).trans_lt Kbv.lt)
        (D_p.fix_below hreg U SG.bound b_v (fun _ u' => Kbv.le_of_lt u'))
  refine hNoResp ⟨restoreThrough k_p f,
    fun x₁ hx₁ y₁ hy₁ hxy => W.mono x₁ (IB hx₁) y₁ (IB hy₁) hxy,
    fun x₁ hx₁ hxp => W.fix x₁ (IB hx₁) (hxp.trans_le pk), ?_, ?_,
    fun m' u' v' hE inB => W.keep m' u' v' hE fun j₁ hj₁ => ⟨IB (inB j₁ hj₁).1, IB (inB j₁ hj₁).2⟩⟩
  · intro i₁ hi hyB
    interval_cases i₁
    · exact show restoreThrough k_p f p = p from if_pos pk
    · exact (lt_irrefl b_v (hBlow b_v hyB)).elim
  · intro x₁ hx₁
    change restoreThrough k_p f x₁ < v
    rcases le_or_gt x₁ k_p with g | g
    · exact (show restoreThrough k_p f x₁ = x₁ from if_pos g).trans_lt (g.trans_lt kp_lt_v)
    · exact (show restoreThrough k_p f x₁ = f x₁ from if_neg g.not_ge).trans_lt (N_lt_v x₁ (IB hx₁))

include hreg B U Xmax in
/-- Finite `ReachParent` descent from any nonstep `v ∈ [j, u_hi]` failing to reach `y_hi ∈ (v, l]`
down to an ancestor `p*` (`p* = r ∨ (j ≤ p* ∧ p* < v)`) carrying `RowGuard d p* t δ`,
`Reach p* y_hi`, and `BlockThrough d p* v l_cut` with `v < l_cut < y_hi`. -/
theorem exists_reaching_ancestor_blockThrough (L : LayerEnd c j) (ul : u_hi ≤ l)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    (noC_le : ∀ z, j ≤ z → z ≤ u_hi → ¬ReachCofinal z z) :
    ∀ v, j ≤ v → v ≤ u_hi → ¬Step v → v < y_hi → y_hi ≤ l → ¬Reach v y_hi →
      ∃ p_anc l_cut,
        (p_anc = r ∨ (j ≤ p_anc ∧ p_anc < v)) ∧ ¬Step p_anc ∧
        RowGuard d p_anc t δ ∧ Reach p_anc y_hi ∧
        v < l_cut ∧ l_cut < y_hi ∧ BlockThrough d p_anc v l_cut := by
  have noC : ∀ z, j ≤ z → z < u_hi → ¬ReachCofinal z z :=
    fun z jz zu => noC_le z jz zu.le
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro jv vu Nv vy yl nR
    have noCv : ∀ z, j ≤ z → z ≤ v → ¬ReachCofinal z z :=
      fun z jz zv => noC_le z jz (zv.trans vu)
    have Hv : FixedBelow d v δ := Hbelow v jv vu
    have Rv : RowGuard d v t δ :=
      rowGuard_of_fixedBelow_noCofinal hreg B U Xmax L ul Hbelow noC v jv vu Nv (noC_le v jv vu)
    obtain ⟨p, l_v, ploc, Np, w_lt_lv, lv_lt_y, SG⟩ :=
      sourceGeometry_of_unreached hreg B U Xmax L jv (vu.trans ul) Nv noCv Hv Rv vy yl nR
    have Rp : RowGuard d p t δ := by
      rcases ploc with rfl | ⟨jp, pv⟩
      · exact B.guard hreg
      · exact rowGuard_of_fixedBelow_noCofinal hreg B U Xmax L ul Hbelow noC p jp
          (pv.le.trans vu) Np (noC_le p jp (pv.le.trans vu))
    have T_pv : BlockThrough d p v _ :=
      blockThrough_of_unreached_parent_child hreg B U Xmax L ul Hbelow noC jv vu Nv ploc Rp SG
    by_cases Rpy : Reach p y_hi
    · exact ⟨p, _, ploc, Np, Rp, Rpy, w_lt_lv, lv_lt_y, T_pv⟩
    · rcases ploc with hp_eq | ⟨jp, pv⟩
      · rw [hp_eq] at Rpy
        have ry : r < y_hi :=
          (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jv))).trans vy
        exact (Rpy ((show Reach r l from B.top.top.1).lower ry.le yl)).elim
      · obtain ⟨p_anc, l'_cut, ploc', Np', Rp', Ranc, _, l'y, T_anc⟩ :=
          ih p pv jp (pv.le.trans vu) Np (pv.trans vy) yl Rpy
        have ploc_v : p_anc = r ∨ (j ≤ p_anc ∧ p_anc < v) :=
          ploc'.imp_right fun ⟨j_anc, anc_p⟩ => ⟨j_anc, anc_p.trans pv⟩
        refine ⟨p_anc, max _ l'_cut, ploc_v, Np', Rp', Ranc,
          w_lt_lv.trans_le (le_max_left _ _), max_lt lv_lt_y l'y,
          (T_pv.enlarge (le_max_left _ _)).compose (T_anc.enlarge (le_max_right _ _))⟩

include hreg B U J Xmax in
/-- **Elimination of Non-Cofinal Jump Rows:**
Whenever `u ∈ [j, l]` carries `FixedBelow` on `[j, u]` and has **no** cofinal points on
`[j, u]`, no marked row below `δ` can move `x i = u` upward. -/
theorem no_jump_row_of_fixedBelow_noCofinal (L : LayerEnd c j) (jl : j ≤ l)
    (ju : j ≤ u) (ul : u ≤ l)
    (Hbelow : ∀ z, j ≤ z → z ≤ u → FixedBelow d z δ)
    (noC_le : ∀ z, j ≤ z → z ≤ u → ¬ReachCofinal z z)
    (e : E n x y) (V : y n < δ) (un : u < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (s : i < n) (xiu : x i = u) (m : x i < y i) : False := by
  classical
  obtain ⟨yl, Z, _⟩ := jump_row_properties hreg B U J L jl ju ul noC_le e V un Md s xiu m
  obtain ⟨w_lim, wu, Nw, Fwu⟩ := exists_nonstep_base_of_finiteLayer u
  have jw : j ≤ w_lim := by
    by_contra! wj
    exact layerEnd_not_step hreg L
      (step_of_finiteLayer_lt (finiteLayer_of_le Fwu wj.le ju) wj)
  have noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z :=
    fun z jz zu => noC_le z jz zu.le
  have Rw : RowGuard d w_lim t δ :=
    rowGuard_of_fixedBelow_noCofinal hreg B U Xmax L ul Hbelow noC w_lim jw wu Nw
      (noC_le w_lim jw wu)
  have uy : u < y i := xiu ▸ m
  have wy : w_lim < y i := wu.trans_lt uy
  have nRw : ¬Reach w_lim (y i) := by
    intro Rwy
    have Mw := (Rw e V s wy.le (yl.trans B.top.bound) Rwy Md).1
    exact m.ne (marked_finite e Mw s.le (xiu.symm ▸ Fwu))
  obtain ⟨p_anc, l_cut, ploc, _, Rp, Rpy, _, lcy, T_anc⟩ :=
    exists_reaching_ancestor_blockThrough hreg B U Xmax L ul Hbelow noC_le
      w_lim jw wu Nw wy yl nRw
  have p_le_w : p_anc ≤ w_lim := by
    rcases ploc with rfl | ⟨_, pw⟩
    · exact (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jw))).le
    · exact pw.le
  have Mp : Marked (Response n x y E E) (y n) p_anc p_anc :=
    (Rp e V s (p_le_w.trans wy.le) (yl.trans B.top.bound) Rpy Md).1
  have T_u : BlockThrough d p_anc u (max l_cut u) :=
    (T_anc.enlarge (le_max_left l_cut u)).finite Fwu (le_max_right l_cut u)
  obtain ⟨A, LA, WA⟩ := T_u
  obtain ⟨P, LP, WP⟩ := Mp
  have du : d < u :=
    B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le ju)))
  have dp : d ≤ p_anc := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  have yyn : y i < y n := e.shape.right _ _ s le_rfl
  have max_lt_yn : max l_cut u < y n := (max_lt lcy uy).trans yyn
  let G : Finset Ω := {d, p_anc, u, y i} ∪ (A ∪ P)
  obtain ⟨f, Resp, X⟩ := Z G (by
    intro z hz
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | hz | hz
    exacts [du.trans un, (p_le_w.trans wu).trans_lt un, un, yyn,
      (LA z hz).trans_lt max_lt_yn, LP z hz])
  have fd : f d = d := X d (by simp [G]) le_rfl
  have PC : PosCopy (x n) d G f := ⟨Resp.mono, fun _ hz g => X _ hz g.le, Resp.bound, Resp.keep⟩
  have fp : p_anc ≤ f p_anc := WP _ _ Resp (fun _ hz => by simp [G, hz])
  have fu : u ≤ f u := WA G (fun _ hz => by simp [G, hz]) _ _ PC fd fp
  have yG : y i ∈ G := by simp [G]
  exact fu.not_gt ((Resp.mono _ (by simp [G]) _ yG uy).trans_eq ((Resp.pin _ s.le yG).trans xiu))

include hreg B U J Xmax in
/-- Whenever `u ∈ [j, l]` carries `FixedBelow` on `[j, u]` and has no cofinal points on
`[j, u]`, `FixedBelow d u' δ` advances unconditionally across `u ⋖ u'` (requiring no
`MarkFromRoot` hypothesis). -/
theorem fixedBelow_succ_of_noCofinal (L : LayerEnd c j) (jl : j ≤ l)
    (ju : j ≤ u) (ul : u ≤ l)
    (Hbelow : ∀ z, j ≤ z → z ≤ u → FixedBelow d z δ)
    (noC_le : ∀ z, j ≤ z → z ≤ u → ¬ReachCofinal z z)
    {u' : Ω} (K : u ⋖ u') : FixedBelow d u' δ := by
  intro n i x y e V u'yn Md s dx xu'
  have xle : x i ≤ u := K.le_of_lt xu'
  rcases xle.lt_or_eq with xlt | xiu
  · exact Hbelow u ju le_rfl e V (K.lt.le.trans u'yn) Md s dx xlt
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  exact no_jump_row_of_fixedBelow_noCofinal hreg B U J Xmax L jl ju ul Hbelow noC_le
    e V (K.lt.trans_le u'yn) Md s xiu m

/-! ### Classification of Marked Moves at the Forced First Cofinal Point -/

include hreg B U Xmax in
/-- At the first cofinal point `u ∈ (j, l)` (`ReachCofinal u u`, no cofinal points in `[j, u)`,
and `FixedBelow` on `[j, u]`), `u` has a greatest reach `l_u ∈ (u, l]`, and **every** marked
row below `δ` moving `x i = u` upward satisfies `FixThrough d n x y`, `y i ≤ l_u`,
`Reach u (y i)`, `y i ⋖ y n`, and `Motion d (y n) u (y i)`. -/
theorem cofinal_horizon_marked_move (L : LayerEnd c j)
    (ju : j < u) (ul : u < l)
    (Hbelow : ∀ z, j ≤ z → z ≤ u → FixedBelow d z δ)
    (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z)
    (Cu : ReachCofinal u u) :
    ∃ l_u, u < l_u ∧ l_u ≤ l ∧ IsGreatest {v | Reach u v} l_u ∧
      ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄,
        E n x y → y n < δ → u < y n →
        Marked (Response n x y E E) (y n) d d →
        i < n → x i = u → x i < y i →
          FixThrough d n x y ∧ y i ≤ l_u ∧ Reach u (y i) ∧
          y i ⋖ y n ∧ Motion d (y n) u (y i) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Nu : ¬Step u := not_step_of_reachCofinal Cu
  have ru : r < u := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju))
  have du : d < u := B.below.low.trans ru
  have ut : u ≤ t := ul.le.trans B.top.bound
  have Hu : FixedBelow d u δ := Hbelow u ju.le le_rfl
  have Spine_u : SpineStop d u := spineStop_of_noCofinal_below hreg B U L ju.le noC
  have GT_u : GuardTail d u t δ :=
    guardTail_of_fixedBelow_noCofinal hreg B U Xmax L ju.le ul.le Hbelow Cu noC
  obtain ⟨a_s, l_u, H_s, lu_le_t⟩ := Cu.shared U du ut
  have R_u_lu : Reach u l_u := H_s.closed hreg Cu
  have lu_top : IsGreatest {v | Reach u v} l_u :=
    ⟨R_u_lu, fun _ Ruv => H_s.top.2 (reach_trans H_s.to_limit Ruv)⟩
  obtain ⟨u', Ku⟩ := exists_covBy_of_noMaxOrder u
  have u_lt_lu : u < l_u := Ku.lt.trans_le (lu_top.2 (Hu.further hreg U du ut Nu Ku))
  have R_r_u : Reach r u := (show Reach r l from B.top.top.1).lower ru.le ul.le
  have lu_le_l : l_u ≤ l := B.top.top.2 (reach_trans R_r_u R_u_lu)
  refine ⟨l_u, u_lt_lu, lu_le_l, lu_top, ?_⟩
  intro n i x y e V un Md s xiu m
  have dx : d < x i := xiu ▸ du
  have uy : u < y i := xiu ▸ m
  have Yt : y i ≤ t := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans dx.le) (xiu.symm ▸ ut)
  have yyn : y i < y n := e.shape.right _ _ s le_rfl
  have Z : FixThrough d n x y := by
    by_contra N
    obtain ⟨A_sp, LA_sp, WA_sp⟩ := Spine_u
    let F_sp : Finset Ω := insert (y i) A_sp
    obtain ⟨f, Resp, PC, df, fdx, R_fd_x, fyi⟩ :=
      rising_replies hreg U e V s (dx.trans m) Yt Md N F_sp (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        exacts [yyn, (LA_sp z hz).trans (uy.trans yyn)])
    have yF : y i ∈ F_sp := Finset.mem_insert_self _ _
    have fv_lt_u : ∀ v' ∈ A_sp, f v' < u := fun v' hv' =>
      (PC.mono v' (Finset.mem_insert_of_mem hv') (y i) yF ((LA_sp v' hv').trans uy)).trans_eq
        (fyi.trans xiu)
    exact df.not_ge (WA_sp (Finset.subset_insert _ _) PC fv_lt_u (xiu ▸ fdx) (xiu ▸ R_fd_x))
  have yl : y i ≤ l :=
    (B.level hreg U).blocks (age_motion (Z.relative_motion e s dx m)) (xiu.symm ▸ ul.le)
  have yi_le_lu : y i ≤ l_u := by
    by_contra! lu_lt_yi
    obtain ⟨b, m_lt_b, bu, Rbu, Rb⟩ := GT_u.tail (max a_s j) (max_lt H_s.below ju)
    have a_le_b : a_s ≤ b := (le_max_left a_s j).trans_lt m_lt_b |>.le
    have jb : j < b := (le_max_right a_s j).trans_lt m_lt_b
    have Nb : ¬Step b := no_step_of_reach Rbu bu
    have R'_b : IsGreatest {v | Reach b v} l_u :=
      ⟨H_s.common b (H_s.above.trans_le a_le_b) bu Rbu, fun _ Q => H_s.sub a_le_b bu.le Q⟩
    have nRby : ¬Reach b (y i) := fun Rby => lu_lt_yi.not_ge (R'_b.2 Rby)
    have Hbelow_b : ∀ z, j ≤ z → z ≤ b → FixedBelow d z δ :=
      fun z jz zb => Hbelow z jz (zb.trans bu.le)
    have noC_b : ∀ z, j ≤ z → z ≤ b → ¬ReachCofinal z z :=
      fun z jz zb => noC z jz (zb.trans_lt bu)
    obtain ⟨p_anc, l_cut, ploc, _, Rp, Rpy, _, lcy, T_anc⟩ :=
      exists_reaching_ancestor_blockThrough hreg B U Xmax L (bu.le.trans ul.le) Hbelow_b noC_b
        b jb.le le_rfl Nb (bu.trans uy) yl nRby
    have db : d < b :=
      B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
    have hk_b : ∃ k_b, (b = k_b ∨ b ⋖ k_b) ∧ k_b ≤ l_u ∧ ¬AnyMotion (o) d k_b := by
      by_cases Mb : AnyMotion (o) d b
      · obtain ⟨k_b, Kb⟩ := exists_covBy_of_noMaxOrder b
        have kbu : k_b ≤ u := le_of_not_gt (Kb.2 bu)
        exact ⟨k_b, .inr Kb, kbu.trans u_lt_lu.le,
          QuietObstruction.safe_succ hreg U Mb Kb (kbu.trans ut)⟩
      · exact ⟨b, .inl rfl, (bu.trans u_lt_lu).le, Mb⟩
    obtain ⟨k_b, Lkb, kb_le_lu, Nkb⟩ := hk_b
    have bk : b ≤ k_b := Lkb.elim le_of_eq CovBy.le
    have D_b : RootGuard (o) d b k_b l_u :=
      Rb.restrict db.le R'_b.1 (lu_le_t.trans_lt U.base.bound) lu_le_t Lkb Nkb
    have T_b_lu : BlockThrough d b l_u l_u :=
      (D_b.last_test hreg U lu_le_t kb_le_lu R'_b).block (db.le.trans bk)
    have T_all : BlockThrough d p_anc l_u (max l_u l_cut) :=
      (T_b_lu.enlarge (le_max_left l_u l_cut)).compose (T_anc.enlarge (le_max_right l_u l_cut))
    have p_le_b : p_anc ≤ b := by
      rcases ploc with rfl | ⟨_, pb⟩
      · exact (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb))).le
      · exact pb.le
    have Mp : Marked (Response n x y E E) (y n) p_anc p_anc :=
      (Rp e V s (p_le_b.trans (bu.trans uy).le) Yt Rpy Md).1
    obtain ⟨A, LA, WA⟩ := T_all
    obtain ⟨P, LP, WP⟩ := Mp
    have dp : d ≤ p_anc := by
      rcases ploc with rfl | ⟨jp, _⟩
      · exact B.below.low.le
      · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
    have max_lt_yn : max l_u l_cut < y n := (max_lt lu_lt_yi lcy).trans yyn
    let G : Finset Ω := {d, p_anc, l_u, y i} ∪ (A ∪ P)
    obtain ⟨f, Resp, X⟩ := Z G (by
      intro z hz
      simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with (rfl | rfl | rfl | rfl) | hz | hz
      exacts [du.trans un, (p_le_b.trans bu.le).trans_lt un,
        lu_lt_yi.trans yyn, yyn, (LA z hz).trans_lt max_lt_yn, LP z hz])
    have fd : f d = d := X d (by simp [G]) le_rfl
    have PC : PosCopy (x n) d G f := ⟨Resp.mono, fun _ hz g => X _ hz g.le, Resp.bound, Resp.keep⟩
    have fp : p_anc ≤ f p_anc := WP _ _ Resp (fun _ hz => by simp [G, hz])
    have flu : l_u ≤ f l_u := WA G (fun _ hz => by simp [G, hz]) _ _ PC fd fp
    have yG : y i ∈ G := by simp [G]
    exact (u_lt_lu.le.trans flu).not_gt
      ((Resp.mono _ (by simp [G]) _ yG lu_lt_yi).trans_eq ((Resp.pin _ s.le yG).trans xiu))
  have R_u_yi : Reach u (y i) := R_u_lu.lower uy.le yi_le_lu
  rcases GT_u.dichotomy hreg U Spine_u e V s uy.le Yt R_u_yi Md with Mu | ⟨Kyn, Mot⟩
  · exact (m.ne (marked_finite e Mu s.le (xiu.symm ▸ FiniteLayer.base u))).elim
  · exact ⟨Z, yi_le_lu, R_u_yi, Kyn, Mot⟩

end BandDescentAndNoJump

section UnconditionalGuardTailPin

variable {d q t δ j w k l : Ω} {F : Finset Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

include hreg in
/-- `GuardTail.pin_copy` without requiring `AnyMotion (o) d j`: at any cofinal predecessor
`p < j` with `RowGuard d p t δ`, splitting on `AnyMotion (o) d p` gives a `RootGuard` cut
`u_cut ∈ {p, p⁺}` directly. -/
theorem guardTail_pin_copy_unconditional (U : QuietObstruction q d t δ)
    (D : GuardTail d j t δ) (H : Motion d k j w) (K : w ⋖ k) (V : w ≤ t) (R : Reach j w)
    (L : ∀ z ∈ F, z < k) :
    ∃ f, PosCopy k j F f ∧ f w = j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let A := insert d (F.filter (· < j))
  have m := Finset.insert_nonempty d (F.filter (· < j))
  have l_max : A.max' m < j := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt D.low) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨p, g, b, T, Y'⟩ := D.tail _ l_max
  have h := (A.le_max' _ (Finset.mem_insert_self _ _)).trans_lt g
  have Y := Y'.lower V
  have X := reach_trans T R
  have hu_cut : ∃ u_cut, (p = u_cut ∨ p ⋖ u_cut) ∧ u_cut ≤ j ∧ ¬AnyMotion (o) d u_cut := by
    by_cases Mp : AnyMotion (o) d p
    · obtain ⟨u_cut, Z⟩ := exists_covBy_of_noMaxOrder p
      have s_le : u_cut ≤ j := le_of_not_gt (Z.2 b)
      exact ⟨u_cut, .inr Z, s_le, QuietObstruction.safe_succ hreg U Mp Z (s_le.trans D.bound)⟩
    · exact ⟨p, .inl rfl, b.le, Mp⟩
  obtain ⟨u_cut, Lcut, s_le, Ncut⟩ := hu_cut
  have pu_cut : p ≤ u_cut := Lcut.elim le_of_eq CovBy.le
  have D' : RootGuard (o) d p u_cut w :=
    Y.restrict h.le X (V.trans_lt U.base.bound) le_rfl Lcut Ncut
  have W := U.room V K
  have B := QuietObstruction.anchored hreg U le_rfl H W V
  obtain ⟨E_set, a, I⟩ := (Y H.2 W (i := 1) (by decide) (reach_le X) le_rfl X B).1
  let G := {o, d, p, u_cut, w} ∪ F
  have c_le (z) (q' : z ∈ G) : z ≤ w := by
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at q'
    rcases q' with (rfl | rfl | rfl | rfl | rfl) | q'
    exacts [botElem_le hreg _, (D.low.trans H.1).le, reach_le X, s_le.trans H.1.le, le_rfl,
      K.le_of_lt (L _ q')]
  obtain ⟨f, Q⟩ := H.2.respond (G ∪ E_set) (fun z q' =>
    (Finset.mem_union.mp q').elim (fun r' => (c_le _ r').trans_lt K.lt) (a _))
  have W' : w ∈ G := by simp [G]
  have C' : G ⊆ G ∪ E_set := Finset.subset_union_left
  have fW : f w = j := Q.pin 1 (by decide) (C' W')
  have fD : f d = d := Q.pin 0 (by decide) (C' (show d ∈ G by simp [G]))
  have U' : PosCopy k d (G ∪ E_set) f := ⟨Q.mono, Q.fix, Q.bound, Q.keep⟩
  have fP := I _ _ Q Finset.subset_union_right
  have fV (z) (a' : z ∈ G) : f z ≤ w := K.le_of_lt (Q.bound _ (C' a'))
  have N := D'.reset hreg U V (U'.restrict C') (by simp [G]) (by simp [G])
    (by simp [G]) (by simp [G]) fP (by rw [fD]; exact (RowGuard.base U).lower V) c_le fV
  have N' := N.restrict (show F ⊆ G from fun _ m' => by simp [G, m'])
  refine ⟨_, ⟨N'.mono, ?_, N'.bound, N'.keep⟩,
    (show restoreThrough u_cut f w = f w from if_neg (s_le.trans_lt H.1).not_ge).trans fW⟩
  intro z a' r'
  exact if_pos ((A.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨a', r'⟩))).trans (g.le.trans pu_cut))

include hreg in
/-- `GuardTail.pin` without requiring `AnyMotion (o) d j`. -/
theorem guardTail_pin_unconditional (U : QuietObstruction q d t δ)
    (D : GuardTail d j t δ) (H : Motion d k j w) (K : w ⋖ k) (V : w ≤ t) (R : Reach j w) :
    DirectPin j w k := by
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i r p' q'
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact H.1.trans K.lt
  · intro i r p' q'
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q'
    interval_cases i
    exacts [H.1.le, le_rfl]
  intro F L
  obtain ⟨f, P, Z⟩ := guardTail_pin_copy_unconditional hreg U D H K V R L
  refine ⟨f, P.mono, P.fix, ?_, P.bound, P.keep⟩
  intro i p' a'
  interval_cases i
  exacts [Z, (lt_irrefl k (L _ a')).elim]

include hreg in
/-- `GuardTail.taller` without requiring `AnyMotion (o) d j`. -/
theorem guardTail_taller_unconditional (U : QuietObstruction q d t δ)
    (D : GuardTail d j t δ) (T : DirectPin j w k) (h : j < w)
    (V : IsGreatest {v | Reach j v} l) : w < l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases (V.2 T.reach).eq_or_lt with rfl | z
  · obtain ⟨a_s, l', H_s, B_le⟩ := D.cofinal.shared U D.low D.bound
    have Eq_l : l' = w :=
      ((H_s.top.2 (reach_trans H_s.to_limit V.1)).antisymm (V.2 (H_s.closed hreg D.cofinal))).symm
    subst Eq_l
    obtain ⟨b, G_lt, bw, R_bj, Y⟩ := D.tail _ (max_lt H_s.below D.low)
    have a_le_b : a_s ≤ b := (le_max_left _ _).trans G_lt.le
    have db : d < b := (le_max_right _ _).trans_lt G_lt
    have R'_b : IsGreatest {v | Reach b v} l' :=
      ⟨H_s.common _ (H_s.above.trans_le a_le_b) bw R_bj, fun _ Q => H_s.sub a_le_b bw.le Q⟩
    have hk_cut : ∃ k_cut, (b = k_cut ∨ b ⋖ k_cut) ∧ k_cut ≤ j ∧ ¬AnyMotion (o) d k_cut := by
      by_cases Mb : AnyMotion (o) d b
      · obtain ⟨k_cut, K⟩ := exists_covBy_of_noMaxOrder b
        have W : k_cut ≤ j := le_of_not_gt (K.2 bw)
        exact ⟨k_cut, .inr K, W, QuietObstruction.safe_succ hreg U Mb K (W.trans D.bound)⟩
      · exact ⟨b, .inl rfl, bw.le, Mb⟩
    obtain ⟨k_cut, Lcut, W_le, Ncut⟩ := hk_cut
    have bk_cut : b ≤ k_cut := Lcut.elim le_of_eq CovBy.le
    have D_b : RootGuard (o) d b k_cut l' :=
      Y.restrict db.le R'_b.1 (B_le.trans_lt U.base.bound) B_le Lcut Ncut
    have T_last : BlockThrough d b l' l' :=
      (D_b.last_test hreg U B_le (W_le.trans h.le) R'_b).block (db.le.trans bk_cut)
    obtain ⟨A, LA, WA⟩ := T_last
    let G := {d, b, l'} ∪ A
    have W_lt : l' < k := E.shape T |>.right 0 1 (by decide) le_rfl
    obtain ⟨f, P⟩ := E.respond T G (by
      intro v m
      simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with (rfl | rfl | rfl) | m
      exacts [D.low.trans (h.trans W_lt), bw.trans (h.trans W_lt), W_lt, (LA _ m).trans_lt W_lt])
    have Q : PosCopy k d G f :=
      ⟨P.mono, fun _ m a' => P.fix _ m (a'.trans D.low), P.bound, P.keep⟩
    have fd : f d = d := P.fix _ (by simp [G]) D.low
    have fb : b ≤ f b := (P.fix _ (by simp [G]) bw).ge
    have fl' : l' ≤ f l' := WA G (fun _ m => by simp [G, m]) _ _ Q fd fb
    have fw_eq : f l' = j := P.pin 0 (by decide) (show l' ∈ G by simp [G])
    exact (h.not_ge (fl'.trans fw_eq.le)).elim
  · exact z

end UnconditionalGuardTailPin

/-- **Main Checkpoint Theorem (`gap_forces_first_cofinal_horizon`):**
Refutes Branch B of `GeminiEClosureHorizon.gap_at_max_fixed_below` in ZFC, proving that
`S_E < C_E` unconditionally forces a **first cofinal point** `u ∈ (j, l)` (`ReachCofinal u u`,
no cofinal points in `[j, u)`, `FixedBelow` on `[j, u]`) with greatest reach `l_u ∈ (u, l]`
and the sharp dichotomy at `u ⋖ u_succ`:
- **Quiet cofinal branch:** `FixedBelow d u_succ δ ∧ RowGuard d u t δ`, or
- **Moving cofinal branch:** `∃ w_u k_u, u < w_u ∧ w_u < l_u ∧ Reach u w_u ∧ w_u ⋖ k_u ∧
  k_u < δ ∧ Motion d k_u u w_u ∧ DirectPin u w_u k_u`. -/
theorem gap_forces_first_cofinal_horizon (hreg : OmegaRegular Ω)
    (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ q d t δ r l a w k c j u u_succ l_u,
      δ ≤ (iterCore hreg 1).1 ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (botElem hreg) q d t δ ∧ ¬PathSuccess (botElem hreg) q d t δ ∧
      MaxPacketCover hreg d r t δ ∧ PacketFarRoof hreg d r a w k c l t δ ∧
      LayerEnd c j ∧ j < u ∧ u < l ∧ u ⋖ u_succ ∧ u < l_u ∧ l_u ≤ l ∧
      IsGreatest {v | Reach u v} l_u ∧
      ¬Step u ∧ ReachCofinal u u ∧
      FixedBelow d u δ ∧
      (∀ z, j ≤ z → z ≤ u → FixedBelow d z δ) ∧
      (∀ z, j ≤ z → z < u → ¬ReachCofinal z z) ∧
      FlatRoof d u ∧ PacketCover hreg d u ∧ SpineStop d u ∧
      ¬IncomingPin d u ∧ GuardTail d u t δ ∧
      (AnyMotion (botElem hreg) d u → SourceRow (botElem hreg) d u t δ) ∧
      (∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄,
        E n x y → y n < δ → u < y n →
        Marked (Response n x y E E) (y n) d d →
        i < n → x i = u → x i < y i →
          FixThrough d n x y ∧ y i ≤ l_u ∧ Reach u (y i) ∧
          y i ⋖ y n ∧ Motion d (y n) u (y i)) ∧
      ((FixedBelow d u_succ δ ∧ RowGuard d u t δ) ∨
       (∃ w_u k_u, u < w_u ∧ w_u < l_u ∧ Reach u w_u ∧ w_u ⋖ k_u ∧ k_u < δ ∧
          Motion d k_u u w_u ∧ DirectPin u w_u k_u)) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q, d, t, δ, r, l, a, w, k, c, j, u_min, u,
    S, J, U, P, No, Xmax, B, L, j_lt_umin, umin_le_u, ul,
    Hu, Hbelow, noC, Cov_u, Spine_u, NoPin_u, _, branch⟩ :=
    gap_at_max_fixed_below hreg Gap
  have ju : j < u := j_lt_umin.trans_le umin_le_u
  have jl : j ≤ l := ju.le.trans ul
  rcases branch with ⟨u_lt_l, Nu, Cu, Flat_u, GT_u, SR_u⟩ |
      ⟨noCu, _, n, i, x, y, e, V, uyn, Md, s, xiu, m, _⟩
  · obtain ⟨u_succ, Kus⟩ := exists_covBy_of_noMaxOrder u
    obtain ⟨l_u, u_lt_lu, lu_le_l, lu_top, hmove⟩ :=
      cofinal_horizon_marked_move hreg B U Xmax L ju u_lt_l Hbelow noC Cu
    have dich : (FixedBelow d u_succ δ ∧ RowGuard d u t δ) ∨
        (∃ w_u k_u, u < w_u ∧ w_u < l_u ∧ Reach u w_u ∧ w_u ⋖ k_u ∧ k_u < δ ∧
          Motion d k_u u w_u ∧ DirectPin u w_u k_u) := by
      by_cases hmot : ∃ w_u k_u, u < w_u ∧ w_u ≤ l_u ∧ Reach u w_u ∧ w_u ⋖ k_u ∧
          k_u < δ ∧ Motion d k_u u w_u
      · obtain ⟨w_u, k_u, uw, wlu, Ruw, Kwk, ku_δ, Mot⟩ := hmot
        have Pin := guardTail_pin_unconditional hreg U GT_u Mot Kwk
          ((wlu.trans lu_le_l).trans B.top.bound) Ruw
        have w_lt_lu := guardTail_taller_unconditional hreg U GT_u Pin uw lu_top
        exact .inr ⟨w_u, k_u, uw, w_lt_lu, Ruw, Kwk, ku_δ, Mot, Pin⟩
      · refine .inl ⟨?_, ?_⟩
        · intro n' i' x' y' e' V' us_yn Md' s' dx' x_us
          have xle : x' i' ≤ u := Kus.le_of_lt x_us
          rcases xle.lt_or_eq with xlt | xiu'
          · exact Hu e' V' (Kus.lt.le.trans us_yn) Md' s' dx' xlt
          refine (e'.shape.le _ s'.le).eq_or_lt.resolve_right fun m' => ?_
          obtain ⟨_, yi_lu, Ruy, Kyn, Mot⟩ :=
            hmove e' V' (Kus.lt.trans_le us_yn) Md' s' xiu' m'
          exact hmot ⟨y' i', y' n', xiu' ▸ m', yi_lu, Ruy, Kyn, V', Mot⟩
        · intro n' x' y' i' e' V' s' u_yi yi_t Ruy Md'
          rcases GT_u.dichotomy hreg U Spine_u e' V' s' u_yi yi_t Ruy Md' with Mu | ⟨Kyn, Mot⟩
          · refine ⟨Mu, fun m' hm' x_le => ?_⟩
            rcases x_le.lt_or_eq with xlt | xiu'
            · exact GT_u.before e' V' s' u_yi yi_t Ruy Md' hm' xlt
            · exact marked_finite e' Mu hm' (xiu'.symm ▸ FiniteLayer.base u)
          · exact (hmot ⟨y' i', y' n', Mot.1, lu_top.2 Ruy, Ruy, Kyn, V', Mot⟩).elim
    exact ⟨q, d, t, δ, r, l, a, w, k, c, j, u, u_succ, l_u,
      S, J, U, P, No, Xmax, B, L, ju, u_lt_l, Kus, u_lt_lu, lu_le_l, lu_top,
      Nu, Cu, Hu, Hbelow, noC, Flat_u, Cov_u, Spine_u, NoPin_u, GT_u, SR_u, hmove, dich⟩
  · have noC_le : ∀ z, j ≤ z → z ≤ u → ¬ReachCofinal z z := fun z jz zu =>
      zu.eq_or_lt.elim (fun e' => e' ▸ noCu) (noC z jz)
    exact (no_jump_row_of_fixedBelow_noCofinal hreg B U J Xmax L jl ju.le ul Hbelow noC_le
      e V uyn Md s xiu m).elim

#print axioms prefixLevel_mono_left
#print axioms skip_parent_child_no_age_le
#print axioms blockThrough_of_unreached_parent_child
#print axioms exists_reaching_ancestor_blockThrough
#print axioms no_jump_row_of_fixedBelow_noCofinal
#print axioms fixedBelow_succ_of_noCofinal
#print axioms cofinal_horizon_marked_move
#print axioms guardTail_pin_unconditional
#print axioms guardTail_taller_unconditional
#print axioms gap_forces_first_cofinal_horizon

end LogicUnity.CrossRepo.DotEClosurePacketNoJump
