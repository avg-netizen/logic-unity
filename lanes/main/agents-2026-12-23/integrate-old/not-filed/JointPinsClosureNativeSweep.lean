import LogicUnity.CrossRepo.DotEClosureTerminalSweepNonfinite

/-!
# Native-Sweep Continuation Without `ClosedImmediate` or `ShortPin`

This module advances the `E`-closure transfinite sweep beyond the two walls
isolated in Dot's 23:00 CST handoff (`DotEClosureTerminalSweep{Native,CrossFinite,Nonfinite}`):

1. **`DirectPin.reach_of_covBy`**: pure `JointPins` theorem showing that any immediate-roof
   direct pin `DirectPin s z m` (`s < z`, `z ⋖ m`) unconditionally implies `Reach s m`.
2. **`NativeImmediateBetween` & `NativeCofinalCover`**: native-pin weakening of
   `ImmediateBetween` and `CofinalCover`. Both `ImmediateBetween` and any
   `NativeAnchoredPiece` embed into `NativeImmediateBetween`, while `NativeCofinalCover.exclude`
   and `NativeCofinalCover.active` preserve active-base exclusion and `ActiveLevel` verbatim.
3. **Full lift of the transfinite sweep from `ClosedImmediate` to `NativeAnchoredPiece`
   (`NativeAnchoredPrefix`) — with ZERO `ClosedImmediate` and ZERO `ShortPin`**:
   - `native_covered_base_exclusion` & `strict_subcap_covered_base_exclusion` (observing that
     `b_pin < r < a < p_base` + `Reach d p_base` forces `f b_pin < f p_base ≤ c'` strictly
     below `c'` in every piece `[p', c']`),
   - `native_swept_base_exclusion`, `native_spine_stop`, `native_guard_tail`,
     `native_cofinal_row`, `native_no_long_pin`,
   - `native_union`, `native_extend_gap`, `native_extend_piece`, `native_fixed_at_cut`,
     `first_native_prefix`, `native_guard_if_no_pin`, `native_fixThrough`,
   - `native_uncovered_ancestor`, `native_uncovered_child`, `native_fixed_at_uncovered`,
     `native_sourceRowsBefore`, `native_sourceGeometry`, `native_no_age_to_child`,
     `native_child_block`, `native_descent`, `native_gap`,
   - `native_single_pin`, `native_subhorizon_pin_immediate` (proving unconditionally that
     every strict sub-horizon pin `DirectPin s z h'` with `u ≤ s < z` and `h' < m` satisfies
     `z ⋖ h'`, using `S.fixedAbove` to bound `g h' ≤ c'` before applying `S.nativeImmediate`),
   - `native_horizon_fixThrough` (via `L_pin : Reach a₁ b_pin` + `native_subhorizon_pin_immediate`),
     `native_horizon_spine_stop`, `native_descent_to_horizon`, `native_horizon_anchor`,
     `native_horizon_no_cross`,
   - `native_pin_target_mark`, `native_pivot_finite_fixed`, `native_high_to_top`,
     `native_pin_roof_le_top`, `native_pivot_roof_free`, `native_inside_pocket_high_fixed`,
     `native_high_response`, `native_no_high_pivot_cross`.
4. **`native_high_postpivot_reduces_to_anchor_succ`**: combines `RootGuard.reset`,
   `BlockThrough.level`, `native_high_response`, and `native_pin_target_mark` to reduce any
   high post-pivot marked movement (`m < y n < δ`, `w ≤ x i ≤ m`, `x i < y i`) to a 2-step
   anchor-successor motion `Motion b m_next (x i) (y i)` (`b < u < w ≤ x i < y i < m ⋖ m_next`)
   at `PrefixLevel b m` with `Marked ... m_next w w` and no motion on `(b, w)`.
5. **`protectedThroughAct_outer_of_native_prefix`**: once `NativeAnchoredPrefix d t δ j l_next`
   (`l ⋖ l_next`) reaches the outer horizon `l`, both `NativeCofinalCover (o) d l_next` and
   `ProtectedThroughAct (o) d l t δ` hold unconditionally.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureNativeSweep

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
open LogicUnity.CrossRepo.GeminiEClosureHorizon
open LogicUnity.CrossRepo.JointPinsClosureNoJumpBranch
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin
open LogicUnity.CrossRepo.DotEClosureTerminalGuard
open LogicUnity.CrossRepo.DotEClosureTerminalSweep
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
set_option linter.unusedVariables false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-! ## Section 1: Pure `JointPins` Reach Extension for Immediate-Roof `DirectPin`s -/

/-- Any immediate-roof strict direct pin `DirectPin s z m` (`s < z`, `z ⋖ m`)
unconditionally implies `Reach s m`: `P.respond` maps any finite `F ⊂ [0, m)` into
`[0, s]` (`< z`) while fixing `< s`, and `P.reach : Reach s z` then maps the image
strictly below `s`. -/
theorem DirectPin.reach_of_covBy {s z m : Ω} (P : DirectPin s z m) (sz : s < z) (K : z ⋖ m) :
    Reach s m := by
  classical
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => (sz.trans K.lt).le⟩, ?_⟩
  intro F L
  let B₁ : Finset Ω := insert z F
  have hB₁ : ∀ p ∈ B₁, p < m := fun p hp =>
    (Finset.mem_insert.mp hp).elim (fun e => e ▸ K.lt) (L _)
  obtain ⟨f, Rf⟩ := E.respond P B₁ hB₁
  have zB₁ : z ∈ B₁ := Finset.mem_insert_self z F
  have subF : F ⊆ B₁ := Finset.subset_insert z F
  have fz : f z = s := Rf.pin 0 (by decide) zB₁
  have f_lt_z : ∀ p ∈ F, f p < z := fun p hp => by
    rcases (K.le_of_lt (L p hp)).eq_or_lt with rfl | pz
    · exact fz.trans_lt sz
    · exact ((Rf.mono p (subF hp) z zB₁ pz).trans_eq fz).trans sz
  obtain ⟨g, Rg⟩ := P.reach.respond (F.image f) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact f_lt_z p hp)
  have imF : ∀ p ∈ F, f p ∈ F.image f := fun p hp => Finset.mem_image_of_mem f hp
  refine ⟨g ∘ f,
    fun p hp q hq pq => Rg.mono _ (imF p hp) _ (imF q hq) (Rf.mono p (subF hp) q (subF hq) pq),
    ?_, ?_, fun p hp => Rg.bound _ (imF p hp), ?_⟩
  · intro p hp ps
    have fp : f p = p := Rf.fix p (subF hp) ps
    exact (Rg.fix (f p) (imF p hp) (fp.trans_lt ps)).trans fp
  · intro _ _ hm
    exact (lt_irrefl m (L m hm)).elim
  · intro n' u' v' e' onF
    exact Rg.keep n' _ _
      (Rf.keep n' u' v' e' fun j' hj' => ⟨subF (onF j' hj').1, subF (onF j' hj').2⟩)
      fun j' hj' => ⟨imF _ (onF j' hj').1, imF _ (onF j' hj').2⟩

/-! ## Section 2: `NativeImmediateBetween` and `NativeCofinalCover` -/

/-- Native-pin counterpart of `ImmediateBetween`: only actual `DirectPin`s need be immediate. -/
def NativeImmediateBetween (z₀ d b c : Ω) : Prop :=
  ∀ ⦃s z h : Ω⦄, b ≤ s → AnyMotion z₀ d s → s < z → h < c → DirectPin s z h → z ⋖ h

/-- Pointwise cofinal cover using `NativeImmediateBetween`. -/
def NativeCofinalCover (z₀ d r : Ω) : Prop :=
  ∀ u, d < u → u < r → ReachCofinal u u →
    ∃ b c, b ≤ u ∧ NativeImmediateBetween z₀ d b c ∧ ∀ ⦃y⦄, Reach u y → y ≤ c

theorem ImmediateBetween.toNative {z₀ d b c : Ω} (hreg : OmegaRegular Ω)
    (I : ImmediateBetween (botElem hreg) d b c) :
    NativeImmediateBetween (botElem hreg) d b c :=
  fun _ _ _ bs Ms sz hc P =>
    I bs Ms P.reach (P.motion ((botElem_le hreg d).trans_lt Ms.choose_spec.1) sz) hc

theorem CofinalCover.toNative {d r : Ω} (hreg : OmegaRegular Ω)
    (C : CofinalCover (botElem hreg) d r) :
    NativeCofinalCover (botElem hreg) d r := by
  intro u du ur Lu
  obtain ⟨b, c, bu, I, cl⟩ := C u du ur Lu
  exact ⟨b, c, bu, ImmediateBetween.toNative hreg I, cl⟩

theorem NativeCofinalCover.exclude {d r b j : Ω} (hreg : OmegaRegular Ω)
    (C : NativeCofinalCover (botElem hreg) d r)
    (Pin : PinInterval d b) (bj : b < j) (R : Reach d j) :
    ∃ A : Finset Ω, (∀ u ∈ A, u ≤ j) ∧
      ∀ ⦃F s f⦄, A ⊆ F → PosCopy s d F f → AnyMotion (botElem hreg) d (f d) → r ≤ f d := by
  classical
  obtain ⟨a, p, w, k, da, pb, Q, aw, wk, kb, H, L⟩ := Pin
  let A : Finset Ω := {d, a, p, w, k, b, j}
  refine ⟨A, ?_, ?_⟩
  · intro u hu
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [reach_le R, (reach_le L).trans bj.le, pb.trans bj.le,
      (wk.trans (kb.trans bj)).le, (kb.trans bj).le, bj.le, le_rfl]
  intro F s f S P M
  by_contra! fr
  have df := M.choose_spec.1
  have dF : d ∈ F := S (by simp [A])
  have aF : a ∈ F := S (by simp [A])
  have pF : p ∈ F := S (by simp [A])
  have wF : w ∈ F := S (by simp [A])
  have kF : k ∈ F := S (by simp [A])
  have bF : b ∈ F := S (by simp [A])
  have jF : j ∈ F := S (by simp [A])
  have Lf := (Q.map P dF aF pF).cofinal (P.mono _ dF _ aF da)
  obtain ⟨v, c, vf, I, T⟩ := C _ df fr Lf
  have fj := T (show Reach (f d) (f j) from P.keep 0 _ _ R (fun _ _ => ⟨dF, jF⟩))
  have fa := P.mono _ dF _ aF da
  have Ma := (Q.map P dF aF pF).active hreg M fa
  have H' : DirectPin (f a) (f w) (f b) := H.map P aF wF bF
  have K := I (vf.trans fa.le) Ma (P.mono _ aF _ wF aw) ((P.mono _ bF _ jF bj).trans_le fj) H'
  exact K.2 (P.mono _ wF _ kF wk) (P.mono _ kF _ bF kb)

theorem NativeCofinalCover.active {d r b j : Ω} (hreg : OmegaRegular Ω)
    (C : NativeCofinalCover (botElem hreg) d r)
    (Pin : PinInterval d b) (bj : b < j) (R : Reach d j) (jr : j ≤ r)
    (T : BlockThrough d d j j) : ActiveLevel (botElem hreg) d j := by
  classical
  obtain ⟨A, L, X⟩ := C.exclude hreg Pin bj R
  obtain ⟨G, H, Z⟩ := T
  refine ⟨{d, j} ∪ A ∪ G, ?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hu
    rcases hu with ((rfl | rfl) | m) | m
    exacts [reach_le R, le_rfl, L _ m, H _ m]
  intro F s f S P M
  rcases M with E | M
  · exact Z _ (Finset.subset_union_right.trans S) _ _ P E E.ge
  have ff := X (Finset.subset_union_right.trans (Finset.subset_union_left.trans S)) P M
  obtain ⟨a, _, _, _, da, _, _, aw, wk, kb, _⟩ := Pin
  exact (jr.trans ff).trans
    (P.mono _ (S (by simp)) _ (S (by simp)) (da.trans (aw.trans (wk.trans (kb.trans bj))))).le

/-! ## Section 3: `NativeAnchoredPrefix` — Lifting the Sweep Without `ClosedImmediate` or `ShortPin` -/

/-- Pointwise native coverage. -/
def NativeCovered (d t δ j z : Ω) : Prop :=
  ∃ p c, p ≤ z ∧ z ≤ c ∧ NativeAnchoredPiece d t δ j p c

/-- Transfinite prefix of `NativeAnchoredPiece`s and `GlobalGap` points. -/
def NativeAnchoredPrefix (d t δ j u : Ω) : Prop :=
  ∀ z, j ≤ z → z < u →
    (∃ p c, p ≤ z ∧ z ≤ c ∧ c < u ∧ NativeAnchoredPiece d t δ j p c) ∨ GlobalGap d t δ z

/-- Points below `u` not covered by any absorbed `NativeAnchoredPiece`. -/
def NativeUncovered (d t δ j u z : Ω) : Prop :=
  ¬∃ p c, p ≤ z ∧ z ≤ c ∧ c < u ∧ NativeAnchoredPiece d t δ j p c

section NativeSweep

variable {a b c d p q r t w k l v j δ wv lv u m cap : Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
variable (U : QuietObstruction q d t δ)
variable (L : LayerEnd c j)
variable (Xmax : MaxCofinalCover (botElem hreg) d r t δ)

include hreg B U in
/-- One fixed finite witness excludes `f d` from every `NativeAnchoredPiece` simultaneously,
using only `S.nativeImmediate` (and in fact `f b_pin < f p_base ≤ c'`, strictly below `c'`). -/
theorem native_covered_base_exclusion :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ c) ∧
      ∀ ⦃F s b' f⦄, A ⊆ F → PosCopy s b' F f → ¬NativeCovered d t δ j (f d) := by
  classical
  obtain ⟨p_base, pc, _⟩ := B.roof.base_pin hreg U
  obtain ⟨b_pin, br, a₁, _, w₁, k₁, da₁, _, _, a₁w₁, w₁k₁, k₁b, H_pin, _⟩ := B.pin
  have w₁b : w₁ < b_pin := w₁k₁.trans k₁b
  have a₁b : a₁ < b_pin := a₁w₁.trans w₁b
  have db : d < b_pin := da₁.trans a₁b
  have rc : r < c := B.roof.above.trans B.roof.roof_lt
  have bp : b_pin < p_base := br.trans (B.roof.above.trans (B.roof.roof_lt.trans_le
    (le_of_not_gt fun _ => False.elim (by
      exact (lt_irrefl _) (lt_of_lt_of_le (B.below.low.trans B.roof.above)
        (le_of_lt (B.below.low.trans B.roof.above)))))))
  -- Cleaner direct bound using `Rdb : Reach d b_pin`
  have bt : b_pin ≤ t := br.le.trans (B.top.longer.le.trans B.top.bound)
  have Rdb : Reach d b_pin := (U.limit.reach hreg U.lt.le).2.lower db.le bt
  let A : Finset Ω := {d, a₁, w₁, k₁, b_pin}
  refine ⟨A, ?_, ?_⟩
  · intro z hz
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    exacts [(db.trans (br.trans rc)).le, (a₁b.trans (br.trans rc)).le,
      (w₁b.trans (br.trans rc)).le, (k₁b.trans (br.trans rc)).le, (br.trans rc).le]
  intro F s b' f I P ⟨p', c', pf, fc, C⟩
  have dF : d ∈ F := I (by simp [A])
  have aF : a₁ ∈ F := I (by simp [A])
  have wF : w₁ ∈ F := I (by simp [A])
  have kF : k₁ ∈ F := I (by simp [A])
  have bF : b_pin ∈ F := I (by simp [A])
  have Rf : Reach (f d) (f b_pin) := P.keep 0 _ _ Rdb (fun _ _ => ⟨dF, bF⟩)
  have fb : f b_pin ≤ c' :=
    C.top.2 (reach_trans ((show Reach p' c' from C.top.1).lower pf fc) Rf)
  have fa := P.mono _ dF _ aF da₁
  have fw := P.mono _ aF _ wF a₁w₁
  have Q := H_pin.map P aF wF bF
  have K := C.nativeImmediate (f a₁) (f w₁) (f b_pin) (pf.trans fa.le) fw fb Q
  exact K.2 (P.mono _ wF _ kF w₁k₁) (P.mono _ kF _ bF k₁b)

include hreg B U in
theorem native_swept_base_exclusion :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ c) ∧
      ∀ ⦃F s b' f⦄, A ⊆ F → PosCopy s b' F f →
        (NativeCovered d t δ j (f d) ∨ NoStrictPin (f d)) → False := by
  classical
  obtain ⟨A, Al, HA⟩ := native_covered_base_exclusion (j := j) hreg B U
  obtain ⟨p_base, pc, Q⟩ := B.roof.base_pin hreg U
  have da : d < a := B.below.low.trans B.roof.above
  have rc : r < c := B.roof.above.trans B.roof.roof_lt
  let G : Finset Ω := A ∪ {d, a, p_base}
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact Al _ h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    exacts [(B.below.low.trans rc).le, B.roof.roof_lt.le, pc]
  intro F s b' f I P H
  rcases H with NC | NP
  · exact HA (Finset.subset_union_left.trans I) P NC
  · exact NP _ _ (P.mono _ (I (by simp [G])) _ (I (by simp [G])) da)
      (Q.map P (I (by simp [G])) (I (by simp [G])) (I (by simp [G])))

include hreg B U L in
theorem native_spine_stop (ju : j < u) (H : NativeAnchoredPrefix d t δ j u) :
    SpineStop d u := by
  classical
  obtain ⟨A, Al, HA⟩ := native_swept_base_exclusion (j := j) hreg B U
  obtain ⟨p_base, pc, Q⟩ := B.roof.base_pin hreg U
  have cu : c < u := L.lt.trans ju
  have ru : r < u := B.roof.above.trans (B.roof.roof_lt.trans cu)
  have da : d < a := B.below.low.trans B.roof.above
  let G : Finset Ω := A ∪ {d, a, p_base}
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (Al _ h).trans_lt cu
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    exacts [B.below.low.trans ru, B.roof.roof_lt.trans cu, pc.trans_lt cu]
  intro F s b' f I P _ fd R
  by_contra! df
  have Cof := (Q.map P (I (by simp [G])) (I (by simp [G])) (I (by simp [G]))).cofinal
    (P.mono _ (I (by simp [G])) _ (I (by simp [G])) da)
  have rfd : r < f d := (B.below.source_above ru.le df R).lt_of_ne
    (fun e => B.below.no_cofinal (e.symm ▸ Cof))
  have cfd : c < f d := by
    by_contra! fdc
    have S := B.roof.local_seal hreg U B.below.low
    exact cu.not_ge (S.test.isolates S.low S.reach rfd fdc R)
  have jfd : j ≤ f d := by
    by_contra! fdj
    have Ffd := (L.all _ fdj).resolve_left cfd.not_gt
    exact not_step_of_reachCofinal Cof (step_of_finiteLayer_lt Ffd cfd)
  apply HA (Finset.subset_union_left.trans I) P
  rcases H _ jfd fd with ⟨p', c', pf, fc, _, C⟩ | ⟨NP, _, _⟩
  · exact .inl ⟨p', c', pf, fc, C⟩
  · exact .inr NP

include hreg B L in
theorem native_guard_tail (ju : j < u) (ut : u ≤ t) (H : NativeAnchoredPrefix d t δ j u)
    (C : ReachCofinal u u) : GuardTail d u t δ := by
  have du : d < u := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  refine ⟨du, ut, fun z zu => ?_⟩
  obtain ⟨b', g, bu, R⟩ := C (max j z) (max_lt ju zu)
  have jb := (le_max_left j z).trans_lt g
  have zb := (le_max_right j z).trans_lt g
  rcases H b' jb.le bu with ⟨p', c', pb, bc, cu, S⟩ | ⟨_, G, _⟩
  · have Rpb : Reach p' b' := (show Reach p' c' from S.top.1).lower pb bc
    exact (cu.not_ge (S.top.2 (reach_trans Rpb R))).elim
  · exact ⟨b', zb, bu, R, G (no_step_of_reach R bu)⟩

include hreg B U L in
theorem native_cofinal_row (ju : j < u) (ut : u ≤ t) (H : NativeAnchoredPrefix d t δ j u)
    (C : ReachCofinal u u) {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (V : y n < δ) (s : i < n) (uy : u ≤ y i) (yt : y i ≤ t)
    (R : Reach u (y i)) (M : Marked (Response n x y E E) (y n) d d) :
    (Marked (Response n x y E E) (y n) u u ∧ ∀ m' ≤ n, x m' ≤ u → x m' = y m') ∨
      y i ⋖ y n ∧ u < y i ∧ DirectPin u (y i) (y n) := by
  have D := native_guard_tail hreg B L ju ut H C
  rcases D.dichotomy hreg U (native_spine_stop hreg B U L ju H) e V s uy yt R M with Z | ⟨K, N⟩
  · refine .inl ⟨Z, fun m' hm xm => ?_⟩
    rcases xm.lt_or_eq with l' | l'
    · exact D.before e V s uy yt R M hm l'
    · exact marked_finite e Z hm (l'.symm ▸ FiniteLayer.base u)
  · exact .inr ⟨K, N.1, guardTail_pin_unconditional hreg U D N K yt R⟩

include hreg B U L in
theorem native_no_long_pin (ju : j < u) (ut : u ≤ t) (H : NativeAnchoredPrefix d t δ j u)
    {z h : Ω} (uz : u < z) (zt : z ≤ t) (V : h < δ) (Q : DirectPin u z h) :
    z ⋖ h := by
  have C := Q.cofinal uz
  have du := (native_guard_tail hreg B L ju ut H C).low
  have Mot := Q.motion du uz
  have M := QuietObstruction.anchored hreg U le_rfl Mot V zt
  rcases native_cofinal_row hreg B U L ju ut H C Mot.2 V (i := 1)
    (by decide) uz.le zt Q.reach M with A | ⟨K, _, _⟩
  · exact (uz.ne (A.2 1 (by decide) le_rfl)).elim
  · exact K

theorem native_union
    (H : ∀ z, z < u → ∃ u', z < u' ∧ u' < u ∧ NativeAnchoredPrefix d t δ j u') :
    NativeAnchoredPrefix d t δ j u := by
  intro z jz zu
  obtain ⟨u', z', lt, H'⟩ := H z zu
  rcases H' z jz z' with ⟨p', c', pz, zc, cu, S⟩ | G
  · exact .inl ⟨p', c', pz, zc, cu.trans lt, S⟩
  · exact .inr G

theorem native_extend_gap {u' : Ω} (H : NativeAnchoredPrefix d t δ j u)
    (K : u ⋖ u') (G : GlobalGap d t δ u) : NativeAnchoredPrefix d t δ j u' := by
  intro z jz zu'
  rcases (K.le_of_lt zu').eq_or_lt with rfl | zu
  · exact .inr G
  rcases H z jz zu with ⟨p', c', pz, zc, cu, S⟩ | G'
  · exact .inl ⟨p', c', pz, zc, cu.trans K.lt, S⟩
  · exact .inr G'

theorem native_extend_piece {u' : Ω} (H : NativeAnchoredPrefix d t δ j u)
    (K : m ⋖ u') (S : NativeAnchoredPiece d t δ j u m) : NativeAnchoredPrefix d t δ j u' := by
  intro z jz zu'
  rcases lt_or_ge z u with zu | uz
  · rcases H z jz zu with ⟨p', c', pz, zc, cu, S'⟩ | G
    · exact .inl ⟨p', c', pz, zc, cu.trans_le ((reach_le S.top.1).trans K.le), S'⟩
    · exact .inr G
  · exact .inl ⟨u, m, uz, K.le_of_lt zu', K.lt, S⟩

theorem native_fixed_at_cut (ju : j ≤ u) (Fj : FixedBelow d j δ)
    (H : NativeAnchoredPrefix d t δ j u) : FixedBelow d u δ := by
  intro n i x y e V un M s dx xu
  rcases lt_or_ge (x i) j with xj | jx
  · exact Fj e V (ju.trans un) M s dx xj
  rcases H _ jx xu with ⟨p', c', px, xc, cu, C⟩ | ⟨_, _, G⟩
  · exact C.fixedAbove e V (cu.trans_le un) M s px xc
  · exact G e V M s rfl

theorem AnchoredPiece.toNative (hreg : OmegaRegular Ω) (U : QuietObstruction q d t δ)
    (S : AnchoredPiece d t δ j p c) : NativeAnchoredPiece d t δ j p c := by
  refine ⟨S.low, S.bound, S.top, ?_, S.fixedAbove, S.cofinal, S.anchor⟩
  intro s z h ps sz hc P
  have zh := P.shape.right 0 1 (by decide) le_rfl
  have Mot := P.motion (S.low.trans_le ps) sz
  have V : h < δ := (hc.trans S.bound).trans_lt U.base.bound
  have Md := QuietObstruction.anchored hreg U le_rfl Mot V (zh.le.trans (hc.trans S.bound))
  exact S.immediate Mot.2 hc Md (i := 1) (by decide) ps sz

include hreg B U L Xmax in
theorem first_native_prefix (T : TerminalCofinalPin d j l t δ v wv lv)
    {u' : Ω} (K : lv ⋖ u') : NativeAnchoredPrefix d t δ j u' := by
  have H := first_anchored_prefix hreg B U L Xmax T K
  intro z jz zu'
  rcases H z jz zu' with ⟨p', c', pz, zc, cu, S⟩ | G
  · exact .inl ⟨p', c', pz, zc, cu, S.toNative hreg U⟩
  · exact .inr G

include hreg B U L Xmax in
theorem native_guard_if_no_pin (ju : j < u) (ul : u ≤ l)
    (Fj : FixedBelow d j δ) (H : NativeAnchoredPrefix d t δ j u)
    (Nu : ¬Step u) (NP : NoStrictPin u) : RowGuard d u t δ := by
  have ut := ul.trans B.top.bound
  by_cases C : ReachCofinal u u
  · intro n x y i e V s uy yt R M
    rcases native_cofinal_row hreg B U L ju ut H C e V s uy yt R M with A | ⟨_, uy', Q⟩
    · exact A
    · exact (NP _ _ uy' Q).elim
  · obtain ⟨p', loc, Np, P⟩ := reachParent_in_band hreg B U Xmax L ju.le ul C
    have dp : d ≤ p' := by
      rcases loc with rfl | ⟨jp, _⟩
      · exact B.below.low.le
      · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
    have Rp : RowGuard d p' t δ := by
      rcases loc with rfl | ⟨jp, pu⟩
      · exact B.guard hreg
      rcases H p' jp pu with ⟨a', m', ap, pm, mu, S⟩ | ⟨_, G, _⟩
      · have Rap : Reach a' p' := (show Reach a' m' from S.top.1).lower ap pm
        exact (mu.not_ge (S.top.2 (reach_trans Rap P.reach))).elim
      · exact G Np
    exact (native_fixed_at_cut ju.le Fj H).row P Rp dp

include hreg B U L in
theorem native_fixThrough (ju : j < u) (ul : u ≤ l)
    (H : NativeAnchoredPrefix d t δ j u) {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (V : y n < δ) (s : i < n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (xi : x i = u) (move : x i < y i) : y i ≤ l ∧ FixThrough d n x y := by
  classical
  have du : d < u := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  have dx : d < x i := xi.symm ▸ du
  have uy : u < y i := xi ▸ move
  have yn := e.shape.right _ _ s le_rfl
  have Yt : y i ≤ t := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans dx.le)
    (xi.le.trans (ul.trans B.top.bound))
  have Z : FixThrough d n x y := by
    by_contra N
    obtain ⟨A, Al, HA⟩ := native_spine_stop hreg B U L ju H
    let G : Finset Ω := {d, y i} ∪ A
    obtain ⟨f, _, PC, df, _, R, fy⟩ := rising_replies hreg U e V s (dx.trans move) Yt Md N G (by
      intro z hz
      simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with (rfl | rfl) | hz
      exacts [du.trans (uy.trans yn), yn, (Al _ hz).trans (uy.trans yn)])
    have dG : d ∈ G := by simp [G]
    have yG : y i ∈ G := by simp [G]
    have fd : f d < u := (PC.mono _ dG _ yG (du.trans uy)).trans_eq (fy.trans xi)
    have low (z : Ω) (hz : z ∈ A) : f z < u :=
      (PC.mono _ (by simp [G, hz]) _ yG ((Al _ hz).trans uy)).trans_eq (fy.trans xi)
    exact df.not_ge (HA (by intro z hz; simp [G, hz]) PC low fd (xi ▸ R))
  exact ⟨(B.level hreg U).blocks (age_motion (Z.relative_motion e s dx move)) (xi.le.trans ul), Z⟩

theorem native_uncovered_ancestor {s z : Ω} (sz : s ≤ z) (R : Reach s z)
    (N : NativeUncovered d t δ j u z) : NativeUncovered d t δ j u s := by
  rintro ⟨p', c', ps, sc, cu, S⟩
  have Rps : Reach p' s := (show Reach p' c' from S.top.1).lower ps sc
  exact N ⟨p', c', ps.trans sz, S.top.2 (reach_trans Rps R), cu, S⟩

theorem native_uncovered_child {p' s z : Ω} (A : ReachParent p' s) (sz : s < z)
    (R : Reach p' z) (N : NativeUncovered d t δ j u z) : NativeUncovered d t δ j u s := by
  rintro ⟨a', c', as, sc, cu, S⟩
  have cz : c' < z := lt_of_not_ge fun zc => N ⟨a', c', as.trans sz.le, zc, cu, S⟩
  have pa : p' < a' := lt_of_not_ge fun ap =>
    cz.not_ge (S.top.2 (reach_trans ((show Reach a' c' from S.top.1).lower ap
      (A.lt.le.trans sc)) R))
  rcases as.eq_or_lt with rfl | as
  · exact A.no_cofinal S.cofinal
  · exact A.gap a' pa as ((show Reach a' c' from S.top.1).lower as.le sc)

theorem native_fixed_at_uncovered {s : Ω} (js : j ≤ s) (su : s ≤ u)
    (Fj : FixedBelow d j δ) (H : NativeAnchoredPrefix d t δ j u)
    (N : NativeUncovered d t δ j u s) : FixedBelow d s δ := by
  intro n i x y e V sn M iN dx xs
  rcases lt_or_ge (x i) j with xj | jx
  · exact Fj e V (js.trans sn) M iN dx xj
  rcases H _ jx (xs.trans_le su) with ⟨p', c', px, xc, cu, C⟩ | ⟨_, _, G⟩
  · have cs : c' < s := lt_of_not_ge fun sc => N ⟨p', c', px.trans xs.le, sc, cu, C⟩
    exact C.fixedAbove e V (cs.trans_le sn) M iN px xc
  · exact G e V M iN rfl

include hreg B U L Xmax in
theorem native_sourceRowsBefore {s : Ω} (js : j ≤ s) (su : s ≤ u) (ul : u ≤ l)
    (Fj : FixedBelow d j δ) (H : NativeAnchoredPrefix d t δ j u)
    (N : NativeUncovered d t δ j u s) : SourceRowsBefore (o) d s t δ := by
  intro a' as Ma R
  have rs : r ≤ s := (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le js))).le
  have ra' : r ≤ a' := B.below.source_above rs Ma.choose_spec.1 R
  rcases ra'.eq_or_lt with rfl | ra'
  · exact B.top.row
  rcases le_or_gt a' c with ac | ca
  · have S := B.roof.local_seal hreg U B.below.low
    exact ((L.lt.trans_le js).not_ge (S.test.isolates S.low S.reach ra' ac R)).elim
  rcases lt_or_ge a' j with aj | ja
  · have Fa := (L.all _ aj).resolve_left ca.not_gt
    exact (no_step_of_reach R as (step_of_finiteLayer_lt Fa ca)).elim
  have Na := no_step_of_reach R as
  have NU := native_uncovered_ancestor as.le R N
  rcases H a' ja (as.trans_le su) with P | ⟨_, G, _⟩
  · exact (NU P).elim
  have F := native_fixed_at_uncovered ja (as.le.trans su) Fj H NU
  exact sourceRow_of_rowGuard hreg (G Na)
    (no_incomingPin_of_fixedBelow_at hreg B U L ja (as.le.trans (su.trans ul)) F)

include hreg B U L Xmax in
theorem native_sourceGeometry {s p' : Ω} (js : j ≤ s) (ju : j < u) (su : s ≤ u) (ul : u ≤ l)
    (Fj : FixedBelow d j δ) (H : NativeAnchoredPrefix d t δ j u)
    (N : NativeUncovered d t δ j u s) (P : ReachParent p' s) (dp : d ≤ p') (Ns : ¬Step s) :
    ∃ m', SourceGeometry (o) d p' s t δ m' := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have sl := su.trans ul
  have st := sl.trans B.top.bound
  have F := native_fixed_at_uncovered js su Fj H N
  have Rg : RowGuard d s t δ := by
    rcases su.eq_or_lt with rfl | su
    · exact native_guard_if_no_pin hreg B U L Xmax ju ul Fj H Ns
        (fun z _ sz Q => P.no_cofinal (Q.cofinal sz))
    rcases H s js su with C | ⟨_, G, _⟩
    · exact (N C).elim
    · exact G Ns
  have SR := sourceRow_of_rowGuard hreg Rg (no_incomingPin_of_fixedBelow_at hreg B U L js sl F)
  have Flat := F.flat hreg U st Ns
  have rs : r ≤ s := (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le js))).le
  have Rrs : Reach r s := (show Reach r l from B.top.top.1).lower rs sl
  obtain ⟨m', Hm⟩ := bounded_reach_top (j := s) (l := l) (fun _ R => B.top.top.2 (reach_trans Rrs R))
  obtain ⟨s', K⟩ := exists_covBy_of_noMaxOrder s
  have Rss' := F.further hreg U (dp.trans_lt P.lt) st Ns K
  exact ⟨m', ⟨P, Ns, SR, flatRoof_of_le Flat dp, K.lt.trans_le (Hm.2 Rss'), Hm,
    (B.top.top.2 (reach_trans Rrs Hm.1)).trans B.top.bound⟩⟩

include hreg B U L Xmax in
theorem native_no_age_to_child (ju : j < u) (ul : u ≤ l)
    (Fj : FixedBelow d j δ) (H₀ : NativeAnchoredPrefix d t δ j u)
    {b' : Ω} (ploc : p = r ∨ (j ≤ p ∧ p < v))
    (jv : j ≤ v) (vu : v ≤ u) (N : NativeUncovered d t δ j u v)
    (Ppv : ReachParent p v) (bv : b' < v) (H : Age p b' v) : False := by
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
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
  · have a'u : a' ≤ u := a'v.le.trans vu
    have NU : NativeUncovered d t δ j u a' := native_uncovered_child Pa' a'v Ppv.reach N
    obtain ⟨m', SG⟩ := native_sourceGeometry hreg B U L Xmax ja' ju a'u ul Fj H₀ NU Pa' dp Na'
    have mv : m' < v := lt_of_not_ge fun vm => Ppv.gap _ pa' a'v
      ((show Reach a' m' from SG.top.1).lower a'v.le vm)
    have SB : SourceRowsBefore (o) d a' t δ :=
      native_sourceRowsBefore hreg B U L Xmax ja' a'u ul Fj H₀ NU
    exact skip_parent_child_no_age_le hreg U dp SG (SG.bound.trans_lt U.base.bound) SB Lev mv R

include hreg B U L Xmax in
theorem native_child_block (ju : j < u) (ul : u ≤ l)
    (Fj : FixedBelow d j δ) (H₀ : NativeAnchoredPrefix d t δ j u)
    {l_v : Ω} (jv : j ≤ v) (vu : v ≤ u) (Nv : ¬Step v)
    (N : NativeUncovered d t δ j u v) (ploc : p = r ∨ (j ≤ p ∧ p < v))
    (Rp : RowGuard d p t δ) (SG : SourceGeometry (o) d p v t δ l_v) :
    BlockThrough d p v l_v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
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
  have Lev : ∀ s', p < s' → s' < v → ∃ z, s' ≤ z ∧ z < v ∧ PrefixLevel p z :=
    fun s' ps sv => missing_age hreg ps sv.le
      (native_no_age_to_child hreg B U L Xmax ju ul Fj H₀ ploc jv vu N SG.parent sv)
  have SBv : SourceRowsBefore (o) d v t δ :=
    native_sourceRowsBefore hreg B U L Xmax jv vu ul Fj H₀ N
  have NoAge : ∀ z, l_v < z → ¬Age p v z := fun z lv_z Hage =>
    skip_parent_child_no_age_le hreg U dp SG (SG.bound.trans_lt U.base.bound) SBv Lev lv_z Hage
  have R_p_lv : Reach p l_v := reach_trans SG.parent.reach SG.top.1
  have D_p : RootGuard (o) d p k_p l_v :=
    Rp.restrict dp R_p_lv (SG.bound.trans_lt U.base.bound) SG.bound Lkp Nkp
  obtain ⟨b_v, Kbv⟩ := exists_covBy_of_noMaxOrder l_v
  have hNo : ¬Age p v b_v := NoAge b_v Kbv.lt
  have hShape : Shape 1 (cons p (fun _ => v)) (cons p (fun _ => b_v)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ j₁ _ _
      obtain ⟨rfl, rfl⟩ : i₁ = 0 ∧ j₁ = 1 := by omega
      exact SG.parent.lt
    · intro i₁ j₁ _ _
      obtain ⟨rfl, rfl⟩ : i₁ = 0 ∧ j₁ = 1 := by omega
      exact SG.parent.lt.trans (SG.longer.trans Kbv.lt)
    · intro i₁ _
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
  · intro i₁ _ hyB
    interval_cases i₁
    · exact show restoreThrough k_p f p = p from if_pos pk
    · exact (lt_irrefl b_v (hBlow b_v hyB)).elim
  · intro x₁ hx₁
    change restoreThrough k_p f x₁ < v
    rcases le_or_gt x₁ k_p with g | g
    · exact (show restoreThrough k_p f x₁ = x₁ from if_pos g).trans_lt (g.trans_lt kp_lt_v)
    · exact (show restoreThrough k_p f x₁ = f x₁ from if_neg g.not_ge).trans_lt (N_lt_v x₁ (IB hx₁))

include hreg B U L Xmax in
theorem native_descent_to_horizon (ju : j < u) (ul : u ≤ l)
    (Fj : FixedBelow d j δ) (H : NativeAnchoredPrefix d t δ j u)
    {endpt y_hi : Ω} (ue : u ≤ endpt) (ey : endpt < y_hi) (yl : y_hi ≤ l) :
    ∀ s, j ≤ s → s ≤ u → ¬Step s → ¬Reach s y_hi →
      ∀ w₀, FiniteLayer w₀ endpt → Reach s w₀ →
        ∀ z_blk l_tail, endpt ≤ z_blk → z_blk < y_hi → l_tail < y_hi →
          BlockThrough d s z_blk l_tail →
      ∃ p_anc z_fin l_cut, (p_anc = r ∨ (j ≤ p_anc ∧ p_anc ≤ u)) ∧
        RowGuard d p_anc t δ ∧ Reach p_anc y_hi ∧
        endpt ≤ z_fin ∧ z_fin < y_hi ∧ l_cut < y_hi ∧ BlockThrough d p_anc z_fin l_cut := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have uy : u < y_hi := ue.trans_lt ey
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    intro js su Ns nRy w₀ Fw₀u Rsw₀ z_blk l_tail uz_blk zblk_y ltail_y T_tail
    by_cases HS : NativeUncovered d t δ j u s
    · by_cases Cs : ReachCofinal s s
      · have js' : j < s := js.lt_of_ne fun eq => layerEnd_not_cofinal L (eq.symm ▸ Cs)
        have ds : d < s := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans js')))
        have st : s ≤ t := su.trans (ul.trans B.top.bound)
        obtain ⟨a_s, m', H_s, mt⟩ := Cs.shared U ds st
        have Rsm := H_s.closed hreg Cs
        have Top : IsGreatest {z | Reach s z} m' :=
          ⟨Rsm, fun _ R => H_s.top.2 (reach_trans H_s.to_limit R)⟩
        have my : m' < y_hi := lt_of_not_ge fun ym => nRy (Rsm.lower (su.trans_lt uy).le ym)
        have wm : w₀ ≤ m' := Top.2 Rsw₀
        obtain ⟨b', g, bs, Rbs⟩ := Cs (max a_s j) (max_lt H_s.below js')
        have jb := (le_max_right a_s j).trans_lt g
        have ab := ((le_max_left a_s j).trans_lt g).le
        have Nb := no_step_of_reach Rbs bs
        have R'_b : IsGreatest {z | Reach b' z} m' :=
          ⟨H_s.common b' (H_s.above.trans_le ab) bs Rbs, fun _ R => H_s.sub ab bs.le R⟩
        have nRby : ¬Reach b' y_hi := fun R => my.not_ge (R'_b.2 R)
        have Ub := native_uncovered_ancestor bs.le Rbs HS
        have Rb : RowGuard d b' t δ := by
          rcases H b' jb.le (bs.trans_le su) with C | ⟨_, G, _⟩
          · exact (Ub C).elim
          · exact G Nb
        have db : d < b' := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
        have hk : ∃ k_b, (b' = k_b ∨ b' ⋖ k_b) ∧ k_b ≤ m' ∧ ¬AnyMotion (o) d k_b := by
          by_cases Mb : AnyMotion (o) d b'
          · obtain ⟨k_b, Kb⟩ := exists_covBy_of_noMaxOrder b'
            have kbs := le_of_not_gt (Kb.2 bs)
            exact ⟨k_b, .inr Kb, kbs.trans (reach_le Rsm), QuietObstruction.safe_succ hreg U Mb Kb
              (kbs.trans st)⟩
          · exact ⟨b', .inl rfl, bs.le.trans (reach_le Rsm), Mb⟩
        obtain ⟨k_b, Lkb, kbm, Nkb⟩ := hk
        have bk : b' ≤ k_b := Lkb.elim le_of_eq CovBy.le
        have D_b : RootGuard (o) d b' k_b m' :=
          Rb.restrict db.le R'_b.1 (mt.trans_lt U.base.bound) mt Lkb Nkb
        have Tb := (D_b.last_test hreg U mt kbm R'_b).block (db.le.trans bk)
        rcases le_or_gt endpt m' with um | mu
        · exact ih b' bs jb.le (bs.le.trans su) Nb nRby w₀ Fw₀u (reach_trans Rbs Rsw₀)
            m' m' um my my Tb
        · have Fmu := finiteLayer_from_mid Fw₀u wm mu.le
          have Tb' : BlockThrough d b' endpt endpt := (Tb.enlarge Fmu.le).finite Fmu le_rfl
          exact ih b' bs jb.le (bs.le.trans su) Nb nRby w₀ Fw₀u (reach_trans Rbs Rsw₀)
            endpt endpt le_rfl ey ey Tb'
      · obtain ⟨p', loc, Np, P⟩ := reachParent_in_band hreg B U Xmax L js (su.trans ul) Cs
        have dp : d ≤ p' := by
          rcases loc with rfl | ⟨jp, _⟩
          · exact B.below.low.le
          · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
        obtain ⟨m', SG⟩ := native_sourceGeometry hreg B U L Xmax js ju su ul Fj H HS P dp Ns
        have my : m' < y_hi := lt_of_not_ge fun ym => nRy
          ((show Reach s m' from SG.top.1).lower (su.trans_lt uy).le ym)
        have Rp : RowGuard d p' t δ := by
          rcases loc with rfl | ⟨jp, ps⟩
          · exact B.guard hreg
          have Up := native_uncovered_ancestor ps.le P.reach HS
          rcases H p' jp (ps.trans_le su) with C | ⟨_, G, _⟩
          · exact (Up C).elim
          · exact G Np
        have T_p := native_child_block hreg B U L Xmax ju ul Fj H js su Ns HS loc Rp SG
        have T_new : BlockThrough d p' z_blk (max l_tail m') :=
          (T_tail.enlarge (le_max_left l_tail m')).compose (T_p.enlarge (le_max_right l_tail m'))
        by_cases Rpy : Reach p' y_hi
        · exact ⟨p', z_blk, max l_tail m', loc.imp_right fun ⟨jp, ps⟩ => ⟨jp, ps.le.trans su⟩,
            Rp, Rpy, uz_blk, zblk_y, max_lt ltail_y my, T_new⟩
        · rcases loc with rfl | ⟨jp, ps⟩
          · have ry : p' < y_hi :=
              (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le js))).trans (su.trans_lt uy)
            exact (Rpy ((show Reach p' l from B.top.top.1).lower ry.le yl)).elim
          · exact ih p' ps jp (ps.le.trans su) Np Rpy w₀ Fw₀u (reach_trans P.reach Rsw₀)
              z_blk (max l_tail m') uz_blk zblk_y (max_lt ltail_y my) T_new
    · unfold NativeUncovered at HS
      push Not at HS
      obtain ⟨p', c', ps, sc, cu, S⟩ := HS
      have Rps := (show Reach p' c' from S.top.1).lower ps sc
      have wc : w₀ ≤ c' := S.top.2 (reach_trans Rps Rsw₀)
      have Fcu := finiteLayer_from_mid Fw₀u wc (cu.le.trans ue)
      obtain ⟨b', jb, bp, Rbc, Tb⟩ := S.anchor
      have Nb := no_step_of_reach Rbc (bp.trans_le (ps.trans sc))
      have Tb' : BlockThrough d b' endpt endpt := (Tb.enlarge Fcu.le).finite Fcu le_rfl
      by_cases Rby : Reach b' y_hi
      · have Bu : b' < u := bp.trans_le (ps.trans su)
        have Ub : NativeUncovered d t δ j u b' := by
          rintro ⟨a', m', ab, bm, mu, S'⟩
          exact (mu.trans uy).not_ge (S'.top.2 (reach_trans
            ((show Reach a' m' from S'.top.1).lower ab bm) Rby))
        have Rb : RowGuard d b' t δ := by
          rcases H b' jb Bu with C | ⟨_, G, _⟩
          · exact (Ub C).elim
          · exact G Nb
        exact ⟨b', endpt, endpt, .inr ⟨jb, Bu.le⟩, Rb, Rby, le_rfl, ey, ey, Tb'⟩
      · exact ih b' (bp.trans_le ps) jb (bp.le.trans (ps.trans su)) Nb Rby
          c' Fcu Rbc endpt endpt le_rfl ey ey Tb'

include hreg B U L Xmax in
/-- Every pin-free point `u` is a `GlobalGap` across an arbitrary `NativeAnchoredPrefix`. -/
theorem native_gap (ju : j < u) (ul : u ≤ l) (Fj : FixedBelow d j δ)
    (H : NativeAnchoredPrefix d t δ j u) (NP : NoStrictPin u) :
    GlobalGap d t δ u := by
  classical
  refine ⟨NP, fun Nu => native_guard_if_no_pin hreg B U L Xmax ju ul Fj H Nu NP, ?_⟩
  intro n i x y e V Md s xi
  by_contra neq
  have move := (e.shape.le _ s.le).lt_of_ne neq
  have uy : u < y i := xi ▸ move
  obtain ⟨yl, Fix⟩ := native_fixThrough hreg B U L ju ul H e V s Md xi move
  obtain ⟨w₀, w₀u, Nw₀, Fw₀u⟩ := exists_nonstep_base_of_finiteLayer u
  have jw₀ : j ≤ w₀ := by
    by_contra! w₀j
    exact layerEnd_not_step hreg L
      (step_of_finiteLayer_lt (finiteLayer_of_le Fw₀u w₀j.le ju.le) w₀j)
  by_cases Rw₀ : Reach w₀ (y i)
  · have G : RowGuard d w₀ t δ := by
      rcases w₀u.eq_or_lt with rfl | w₀u
      · exact native_guard_if_no_pin hreg B U L Xmax ju ul Fj H Nw₀ NP
      rcases H w₀ jw₀ w₀u with ⟨p', c', pw, wc, cu, S⟩ | ⟨_, G, _⟩
      · exact ((cu.trans uy).not_ge (S.top.2 (reach_trans
          ((show Reach p' c' from S.top.1).lower pw wc) Rw₀))).elim
      · exact G Nw₀
    have Z := (G e V s (w₀u.trans uy.le) (yl.trans B.top.bound) Rw₀ Md).1
    exact neq (marked_finite e Z s.le (xi.symm ▸ Fw₀u))
  have T_init : BlockThrough d w₀ u u :=
    ((blockThrough_refl d w₀).enlarge Fw₀u.le).finite Fw₀u le_rfl
  obtain ⟨p', z_fin, l_cut, ploc, Rp, Rpy, uz_fin, zfin_y, lcut_y, T_blk⟩ :=
    native_descent_to_horizon hreg B U L Xmax ju ul Fj H le_rfl uy yl w₀ jw₀ w₀u Nw₀ Rw₀
      w₀ Fw₀u (reach_refl w₀) u u le_rfl uy uy T_init
  have pu : p' ≤ u := by
    rcases ploc with rfl | ⟨_, pu⟩
    · exact (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju))).le
    · exact pu
  have Mp : Marked (Response n x y E E) (y n) p' p' :=
    (Rp e V s (pu.trans uy.le) (yl.trans B.top.bound) Rpy Md).1
  obtain ⟨A, LA, WA⟩ := T_blk
  obtain ⟨P, LP, WP⟩ := Mp
  have du := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  have yyn := e.shape.right _ _ s le_rfl
  let G : Finset Ω := {d, p', z_fin, y i} ∪ (A ∪ P)
  obtain ⟨f, Resp, X⟩ := Fix G (by
    intro z hz
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | hz | hz
    exacts [du.trans (uy.trans yyn), pu.trans_lt (uy.trans yyn), zfin_y.trans yyn, yyn,
      (LA z hz).trans_lt (lcut_y.trans yyn), LP z hz])
  have fd : f d = d := X d (by simp [G]) le_rfl
  have PC : PosCopy (x n) d G f := ⟨Resp.mono, fun _ hz g => X _ hz g.le, Resp.bound, Resp.keep⟩
  have fp := WP _ _ Resp (fun _ hz => by simp [G, hz])
  have fz := WA G (fun _ hz => by simp [G, hz]) _ _ PC fd fp
  have yG : y i ∈ G := by simp [G]
  exact (uz_fin.trans fz).not_gt ((Resp.mono _ (by simp [G]) _ yG zfin_y).trans_eq
    ((Resp.pin _ s.le yG).trans xi))

include hreg in
theorem native_single_pin (ju : j < u) (H : NativeAnchoredPrefix d t δ j u) :
    SinglePin u := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have no_two (z z' h h' : Ω) (uz : u < z) (zz' : z < z')
      (Q : DirectPin u z h) (Q' : DirectPin u z' h') : False := by
    obtain ⟨k', K⟩ := exists_covBy_of_noMaxOrder z
    have kz' : k' ≤ z' := le_of_not_gt (K.2 zz')
    have P := Q.pull (reach_refl _) uz K
    have z'h' := Q'.shape.right 0 1 (by decide) le_rfl
    let F : Finset Ω := {j, u, z, k', z'}
    obtain ⟨f, R⟩ := Q'.respond F (by
      intro a' ha
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      exacts [ju.trans (uz.trans (zz'.trans z'h')), uz.trans (zz'.trans z'h'),
        zz'.trans z'h', kz'.trans_lt z'h', z'h'])
    let C : PosCopy h' u F f := ⟨R.mono, R.fix, R.bound, R.keep⟩
    have fj : f j = j := R.fix _ (by simp [F]) ju
    have fz' : f z' = u := R.pin 0 (by decide) (show z' ∈ F by simp [F])
    have jfu : j < f u := fj.symm.trans_lt (R.mono _ (by simp [F]) _ (by simp [F]) ju)
    have fuu : f u < u := (R.mono _ (by simp [F]) _ (by simp [F]) (uz.trans zz')).trans_eq fz'
    have Qf := P.map C (by simp [F]) (by simp [F]) (by simp [F])
    have strict := R.mono _ (by simp [F]) _ (by simp [F]) uz
    have Rfu' : Reach (f u) (f z') := C.keep 0 _ _ Q'.reach
      (fun _ _ => ⟨by simp [F], by simp [F]⟩)
    have Rfu : Reach (f u) u := fz' ▸ Rfu'
    rcases H (f u) jfu.le fuu with ⟨p', c', pfu, fuc, cu, S⟩ | ⟨NP, _, _⟩
    · exact (cu.not_ge (S.top.2 (reach_trans ((show Reach p' c' from S.top.1).lower pfu fuc) Rfu))).elim
    · exact NP _ _ strict Qf
  intro z h z' h' Q uz Q' uz'
  rcases lt_trichotomy z z' with zz' | eq | z'z
  · exact (no_two z z' h h' uz zz' Q Q').elim
  · exact eq
  · exact (no_two z' z h' h uz' z'z Q' Q).elim

include hreg U in
/-- Inside a `NativeAnchoredPrefix`, **every** strict `DirectPin` based at `s ∈ [j, u)` with
roof `h < δ` and target `z ≤ t` is immediate (`z ⋖ h`): `S.fixedAbove` forbids `h > c'`,
and `S.nativeImmediate` then gives `z ⋖ h`. -/
theorem native_prefix_pin_immediate (H : NativeAnchoredPrefix d t δ j u)
    {s z h : Ω} (js : j ≤ s) (su : s < u) (sz : s < z) (zt : z ≤ t) (V : h < δ)
    (P : DirectPin s z h) : z ⋖ h := by
  rcases H s js su with ⟨p', c', ps, sc, _, S⟩ | ⟨NP, _, _⟩
  · have hc : h ≤ c' := by
      by_contra! ch
      have Mot := P.motion (S.low.trans_le ps) sz
      have Md := QuietObstruction.anchored hreg U le_rfl Mot V zt
      exact sz.ne (S.fixedAbove Mot.2 V ch Md (i := 1) (by decide) ps sc)
    exact S.nativeImmediate s z h ps sz hc P
  · exact (NP z h sz P).elim

include hreg B U L in
/-- Unconditional sub-horizon native pin immediacy under `NativeAnchoredPrefix`:
any strict `DirectPin s z h` with `u ≤ s < z` and `h < cap` (`Reach u cap`, `cap ≤ t`)
is immediate (`z ⋖ h`) — with **zero** `ClosedImmediate` and **zero** `ShortPin`. -/
theorem native_subhorizon_pin_immediate (ju : j < u) (H : NativeAnchoredPrefix d t δ j u)
    (R_u : Reach u cap) (ct : cap ≤ t)
    {s z h : Ω} (us : u ≤ s) (sz : s < z) (hc : h < cap) (P : DirectPin s z h) :
    z ⋖ h := by
  classical
  have zh : z < h := P.shape.right 0 1 (by decide) le_rfl
  by_contra nK
  obtain ⟨k', zk, kh⟩ : ∃ k', z < k' ∧ k' < h := by
    by_contra! X
    exact nK ⟨zh, fun _ g => (X _ g).not_gt⟩
  have uc : u < cap := us.trans_lt (sz.trans (zh.trans hc))
  let F : Finset Ω := {j, s, z, k', h}
  obtain ⟨f, Rf⟩ := R_u.respond F (by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [ju.trans uc, sz.trans (zh.trans hc), zh.trans hc, kh.trans hc, hc])
  let C : PosCopy u u F f := ⟨Rf.mono, Rf.fix, Rf.bound, Rf.keep⟩
  have fj : f j = j := Rf.fix _ (by simp [F]) ju
  have jfs : j < f s := fj.symm.trans_lt (Rf.mono _ (by simp [F]) _ (by simp [F]) (ju.trans_le us))
  have fsu : f s < u := Rf.bound _ (by simp [F])
  have fsz : f s < f z := Rf.mono _ (by simp [F]) _ (by simp [F]) sz
  have fzt : f z ≤ t := (Rf.bound _ (by simp [F])).le.trans (uc.le.trans ct)
  have fhδ : f h < δ := ((Rf.bound _ (by simp [F])).le.trans (uc.le.trans ct)).trans_lt U.base.bound
  have P' : DirectPin (f s) (f z) (f h) := P.map C (by simp [F]) (by simp [F]) (by simp [F])
  have K := native_prefix_pin_immediate hreg U H jfs.le fsu fsz fzt fhδ P'
  exact K.2 (Rf.mono _ (by simp [F]) _ (by simp [F]) zk)
    (Rf.mono _ (by simp [F]) _ (by simp [F]) kh)

include hreg B U L in
/-- `horizon_fixThrough` lifted to `NativeAnchoredPrefix` with zero `ClosedImmediate`! -/
theorem native_horizon_fixThrough (ju : j < u) (H : NativeAnchoredPrefix d t δ j u)
    (R_u : Reach u cap) (wl : cap ≤ l)
    {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (V : y n < δ) (s : i < n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u ≤ x i) (xw : x i ≤ cap) (move : x i < y i) :
    y i ≤ l ∧ FixThrough d n x y := by
  classical
  have rc : r < c := B.roof.above.trans B.roof.roof_lt
  have cx : c < x i := L.lt.trans (ju.trans_le ux)
  have rx : r < x i := rc.trans cx
  have dx : d < x i := B.below.low.trans rx
  have xn : x i < y n := move.trans (e.shape.right _ _ s le_rfl)
  have ct : cap ≤ t := wl.trans B.top.bound
  have Yt : y i ≤ t := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans dx.le) (xw.trans ct)
  have Z : FixThrough d n x y := by
    by_contra N
    obtain ⟨p_base, pc, Q_base⟩ := B.roof.base_pin hreg U
    obtain ⟨b_pin, br, a₁, _, w₁, k₁, da₁, _, _, a₁w₁, w₁k₁, k₁b, H_pin, _⟩ := B.pin
    have da : d < a := B.below.low.trans B.roof.above
    have w₁b : w₁ < b_pin := w₁k₁.trans k₁b
    have a₁b : a₁ < b_pin := a₁w₁.trans w₁b
    let F : Finset Ω := {d, a, p_base, a₁, w₁, k₁, b_pin, y i}
    obtain ⟨f, _, PC, df, _, R_fd_x, fyi⟩ :=
      rising_replies hreg U e V s (dx.trans move) Yt Md N F (by
        intro z hz
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [dx.trans xn, (B.roof.roof_lt.trans cx).trans xn, (pc.trans_lt cx).trans xn,
          ((a₁b.trans br).trans rx).trans xn, ((w₁b.trans br).trans rx).trans xn,
          ((k₁b.trans br).trans rx).trans xn, (br.trans rx).trans xn, e.shape.right _ _ s le_rfl])
    have dF : d ∈ F := by simp [F]
    have aF : a ∈ F := by simp [F]
    have pF : p_base ∈ F := by simp [F]
    have a₁F : a₁ ∈ F := by simp [F]
    have w₁F : w₁ ∈ F := by simp [F]
    have k₁F : k₁ ∈ F := by simp [F]
    have bF : b_pin ∈ F := by simp [F]
    have yiF : y i ∈ F := by simp [F]
    have C_fd : ReachCofinal (f d) (f d) :=
      (Q_base.map PC dF aF pF).cofinal (PC.mono _ dF _ aF da)
    have r_lt_fd : r < f d :=
      (B.below.source_above rx.le df R_fd_x).lt_of_ne fun e' => B.below.no_cofinal (e'.symm ▸ C_fd)
    have c_lt_fd : c < f d := by
      by_contra! fdc
      have S := B.roof.local_seal hreg U B.below.low
      exact cx.not_ge (S.test.isolates S.low S.reach r_lt_fd fdc R_fd_x)
    have j_le_fd : j ≤ f d := by
      by_contra! fdj
      have Ffd : FiniteLayer c (f d) := (L.all _ fdj).resolve_left c_lt_fd.not_gt
      exact not_step_of_reachCofinal C_fd (step_of_finiteLayer_lt Ffd c_lt_fd)
    have fb_lt_x : f b_pin < x i :=
      (PC.mono _ bF _ yiF ((br.trans rx).trans move)).trans_eq fyi
    have fa₁ : f d < f a₁ := PC.mono _ dF _ a₁F da₁
    have fa₁_fw₁ : f a₁ < f w₁ := PC.mono _ a₁F _ w₁F a₁w₁
    have H' : DirectPin (f a₁) (f w₁) (f b_pin) := H_pin.map PC a₁F w₁F bF
    have fbw : f b_pin < cap := fb_lt_x.trans_le xw
    have fwt : f w₁ ≤ t := ((H'.shape.right 0 1 (by decide) le_rfl).trans fbw).le.trans ct
    have fbδ : f b_pin < δ := (fbw.le.trans ct).trans_lt U.base.bound
    have K : f w₁ ⋖ f b_pin := by
      rcases lt_or_ge (f a₁) u with fu | uf
      · exact native_prefix_pin_immediate hreg U H (j_le_fd.trans fa₁.le) fu fa₁_fw₁ fwt fbδ H'
      · exact native_subhorizon_pin_immediate hreg B U L ju H R_u ct uf fa₁_fw₁ fbw H'
    exact K.2 (PC.mono _ w₁F _ k₁F w₁k₁) (PC.mono _ k₁F _ bF k₁b)
  exact ⟨(B.level hreg U).blocks (age_motion (Z.relative_motion e s dx move)) (xw.trans wl), Z⟩

include hreg B U L in
theorem native_horizon_anchor (ju : j < u) (mt : m ≤ t)
    (H : NativeAnchoredPrefix d t δ j u) (C : ReachCofinal u u)
    (Top : IsGreatest {z | Reach u z} m) :
    ∃ b', j < b' ∧ b' < u ∧ IsGreatest {z | Reach b' z} m ∧ BlockThrough d b' m m := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have D := native_guard_tail hreg B L ju ((reach_le Top.1).trans mt) H C
  obtain ⟨a_s, l', H_s, B_le⟩ := D.cofinal.shared U D.low D.bound
  have eq : l' = m :=
    ((H_s.top.2 (reach_trans H_s.to_limit Top.1)).antisymm
      (Top.2 (H_s.closed hreg D.cofinal))).symm
  subst l'
  obtain ⟨b', G_lt, bu, R_bu, Y⟩ := D.tail _ (max_lt H_s.below ju)
  have ab : a_s ≤ b' := (le_max_left _ _).trans G_lt.le
  have jb : j < b' := (le_max_right _ _).trans_lt G_lt
  have db : d < b' := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
  have R'_b : IsGreatest {z | Reach b' z} m :=
    ⟨H_s.common _ (H_s.above.trans_le ab) bu R_bu, fun _ Q => H_s.sub ab bu.le Q⟩
  have hk : ∃ k_cut, (b' = k_cut ∨ b' ⋖ k_cut) ∧ k_cut ≤ u ∧ ¬AnyMotion (o) d k_cut := by
    by_cases Mb : AnyMotion (o) d b'
    · obtain ⟨k_cut, K⟩ := exists_covBy_of_noMaxOrder b'
      have W : k_cut ≤ u := le_of_not_gt (K.2 bu)
      exact ⟨k_cut, .inr K, W, QuietObstruction.safe_succ hreg U Mb K (W.trans D.bound)⟩
    · exact ⟨b', .inl rfl, bu.le, Mb⟩
  obtain ⟨k_cut, Lcut, W_le, Ncut⟩ := hk
  have bk : b' ≤ k_cut := Lcut.elim le_of_eq CovBy.le
  have D_b : RootGuard (o) d b' k_cut m :=
    Y.restrict db.le R'_b.1 (B_le.trans_lt U.base.bound) B_le Lcut Ncut
  exact ⟨b', jb, bu, R'_b,
    (D_b.last_test hreg U B_le (W_le.trans (reach_le Top.1)) R'_b).block (db.le.trans bk)⟩

include hreg B U L Xmax in
theorem native_horizon_no_cross (ju : j < u) (ml : m ≤ l)
    (Fj : FixedBelow d j δ) (H : NativeAnchoredPrefix d t δ j u)
    (C : ReachCofinal u u) (Top : IsGreatest {z | Reach u z} m)
    {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (V : y n < δ) (s : i < n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u ≤ x i) (xm : x i ≤ m) (my : m < y i) : False := by
  classical
  obtain ⟨yl, Z⟩ := native_horizon_fixThrough hreg B U L ju H Top.1 ml e V s Md ux xm (xm.trans_lt my)
  obtain ⟨b', jb, bu, TopB, Blk⟩ := native_horizon_anchor hreg B U L ju (ml.trans B.top.bound) H C Top
  have um := reach_le Top.1
  have bm : b' < m := bu.trans_le um
  have Nb := no_step_of_reach TopB.1 bm
  have nR : ¬Reach b' (y i) := fun R => my.not_ge (TopB.2 R)
  obtain ⟨p_anc, z_fin, l_cut, ploc, Rp, Rpy, uz_fin, zfin_y, lcut_y, T_blk⟩ :=
    native_descent_to_horizon hreg B U L Xmax ju (um.trans ml) Fj H um my yl
      b' jb.le bu.le Nb nR m (FiniteLayer.base m) TopB.1 m m le_rfl my my Blk
  have pu : p_anc ≤ u := by
    rcases ploc with rfl | ⟨_, pu⟩
    · exact (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju))).le
    · exact pu
  have Mp : Marked (Response n x y E E) (y n) p_anc p_anc :=
    (Rp e V s (pu.trans (um.trans my.le)) (yl.trans B.top.bound) Rpy Md).1
  obtain ⟨A, LA, WA⟩ := T_blk
  obtain ⟨P, LP, WP⟩ := Mp
  have dm : d < m := (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))).trans_le um
  have yyn := e.shape.right _ _ s le_rfl
  let G : Finset Ω := {d, p_anc, z_fin, y i} ∪ (A ∪ P)
  obtain ⟨f, Resp, X⟩ := Z G (by
    intro z hz
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | hz | hz
    exacts [dm.trans (my.trans yyn), (pu.trans um).trans_lt (my.trans yyn), zfin_y.trans yyn, yyn,
      (LA z hz).trans_lt (lcut_y.trans yyn), LP z hz])
  have fd : f d = d := X d (by simp [G]) le_rfl
  have PC : PosCopy (x n) d G f := ⟨Resp.mono, fun _ hz g => X _ hz g.le, Resp.bound, Resp.keep⟩
  have fp := WP _ _ Resp (fun _ hz => by simp [G, hz])
  have fz := WA G (fun _ hz => by simp [G, hz]) _ _ PC fd fp
  have yG : y i ∈ G := by simp [G]
  exact (xm.trans (uz_fin.trans fz)).not_gt ((Resp.mono _ (by simp [G]) _ yG zfin_y).trans_eq
    (Resp.pin _ s.le yG))

include hreg B U L in
theorem native_pin_target_mark (ju : j < u) (H : NativeAnchoredPrefix d t δ j u)
    (R_u : Reach u cap) (ct : cap ≤ t) {w_pin h_pin : Ω} (uw : u < w_pin)
    (K : w_pin ⋖ h_pin) (Q : DirectPin u w_pin h_pin)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (s : i < n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (wx : w_pin ≤ x i) (yc : y i ≤ cap) (far : h_pin < y n) :
    Marked (Response n x y E E) (y n) w_pin w_pin := by
  classical
  have Single := native_single_pin hreg ju H
  have Parent := Single.parent hreg Q uw
  have uy : u ≤ y i := uw.le.trans (wx.trans (e.shape.le _ s.le))
  have R : Reach u (y i) := R_u.lower uy yc
  have Mu : Marked (Response n x y E E) (y n) u u := by
    rcases native_cofinal_row hreg B U L ju ((reach_le R_u).trans ct) H
      (Q.cofinal uw) e V s uy (yc.trans ct) R Md with A | ⟨K', uz, P⟩
    · exact A.1
    have eq : y i = w_pin := Single P uz Q uw
    exact (K'.2 (eq.symm ▸ K.lt) far).elim
  obtain ⟨A, Al, HA⟩ := Mu
  let F : Finset Ω := {u, w_pin, h_pin, y i} ∪ A
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | hz
    exacts [uw.trans (K.lt.trans far), K.lt.trans far, far, e.shape.right _ _ s le_rfl, Al _ hz]
  intro G f P I
  have fu := HA _ _ P (fun _ hz => by apply I; simp [F, hz])
  have uG : u ∈ G := I (by simp [F])
  have wG : w_pin ∈ G := I (by simp [F])
  have hG : h_pin ∈ G := I (by simp [F])
  have yG : y i ∈ G := I (by simp [F])
  let PC : PosCopy (x n) (x 0) G f := ⟨P.mono, P.fix, P.bound, P.keep⟩
  by_contra! fw
  rcases fu.eq_or_lt with eq | rise
  · have Q' := Q.map PC uG wG hG
    have strict := P.mono _ uG _ wG uw
    rw [← eq] at strict Q'
    exact fw.ne (Single Q' strict Q uw)
  have fuw : f u < w_pin := (P.mono _ uG _ wG uw).trans fw
  have Rf' : Reach (f u) (f (y i)) := PC.keep 0 _ _ R (fun _ _ => ⟨uG, yG⟩)
  have Rfx : Reach (f u) (x i) := P.pin _ s.le yG ▸ Rf'
  have Rf : Reach (f u) w_pin := Rfx.lower fuw.le wx
  exact Parent.gap _ rise fuw Rf

include hreg B U L in
theorem native_pivot_finite_fixed (ju : j < u) (H : NativeAnchoredPrefix d t δ j u)
    (R_u : Reach u cap) (ct : cap ≤ t) {w_pin h_pin : Ω} (uw : u < w_pin)
    (K : w_pin ⋖ h_pin) (Q : DirectPin u w_pin h_pin)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (s : i < n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (F : FiniteLayer w_pin (x i)) (yc : y i ≤ cap) (far : h_pin < y n) :
    x i = y i :=
  marked_finite e (native_pin_target_mark hreg B U L ju H R_u ct uw K Q e V s Md F.le yc far) s.le F

include hreg B U L Xmax in
theorem native_high_to_top (ju : j < u) (ml : m ≤ l)
    (Fj : FixedBelow d j δ) (H : NativeAnchoredPrefix d t δ j u)
    (C : ReachCofinal u u) (Top : IsGreatest {z | Reach u z} m)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (s : i < n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u ≤ x i) (xm : x i ≤ m) (move : x i < y i) (far : m < y n) :
    y i < m ∧ Motion d m (x i) (y i) := by
  classical
  have um := reach_le Top.1
  have du : d < u := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  obtain ⟨_, Z⟩ := native_horizon_fixThrough hreg B U L ju H Top.1 ml e V s Md ux xm move
  have ym : y i ≤ m := le_of_not_gt fun my =>
    native_horizon_no_cross hreg B U L Xmax ju ml Fj H C Top e V s Md ux xm my
  have Ruy := (show Reach u m from Top.1).lower (ux.trans move.le) ym
  obtain ⟨b', jb, bu, TopB, Blk⟩ := native_horizon_anchor hreg B U L ju (ml.trans B.top.bound) H C Top
  have Ub : NativeUncovered d t δ j u b' := by
    rintro ⟨a', c', ab, bc, cu, S⟩
    exact (cu.trans_le um).not_ge
      (S.top.2 (reach_trans ((show Reach a' c' from S.top.1).lower ab bc) TopB.1))
  have Nb := no_step_of_reach TopB.1 (bu.trans_le um)
  have Rb : RowGuard d b' t δ := by
    rcases H b' jb.le bu with C' | ⟨_, G, _⟩
    · exact (Ub C').elim
    · exact G Nb
  have Mb := (Rb e V s (bu.le.trans (ux.trans move.le))
    (ym.trans (ml.trans B.top.bound))
    ((show Reach b' m from TopB.1).lower (bu.le.trans (ux.trans move.le)) ym) Md).1
  obtain ⟨A, LA, WA⟩ := Blk
  obtain ⟨P, LP, WP⟩ := Mb
  have yyn := e.shape.right _ _ s le_rfl
  have Low₀ : ∀ z ∈ ({d, b', m, y i} ∪ (A ∪ P) : Finset Ω), z < y n := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | hz | hz
    exacts [du.trans (um.trans_lt far), (bu.trans_le um).trans far, far, yyn,
      (LA _ hz).trans_lt far, LP _ hz]
  have ym' : y i < m := by
    by_contra! my
    let G : Finset Ω := {d, b', m, y i} ∪ (A ∪ P)
    obtain ⟨f, Resp, X⟩ := Z G Low₀
    have PC : PosCopy (x n) d G f := ⟨Resp.mono, fun _ hz g => X _ hz g.le, Resp.bound, Resp.keep⟩
    have fd := X d (by simp [G]) le_rfl
    have fb := WP _ _ Resp (fun _ hz => by simp [G, hz])
    have fm := WA G (fun _ hz => by simp [G, hz]) _ _ PC fd fb
    have eq := ym.antisymm my
    have fy := Resp.pin _ s.le (show y i ∈ G by simp [G])
    exact (move.trans_eq eq).not_ge (fm.trans_eq ((congrArg f eq).symm.trans fy))
  have Mu : Marked (Response n x y E E) (y n) u u := by
    rcases native_cofinal_row hreg B U L ju (um.trans (ml.trans B.top.bound)) H
      C e V s (ux.trans move.le) (ym.trans (ml.trans B.top.bound)) Ruy Md with R | ⟨K, _, _⟩
    · exact R.1
    · exact (K.2 ym' far).elim
  obtain ⟨S, LS, WS⟩ := Mu
  refine ⟨ym', move, unfold_E.mpr ⟨trip_shape (du.trans_le ux) move.le ym', ?_⟩⟩
  intro F LF
  let G : Finset Ω := ({d, b', m, y i} ∪ (A ∪ P)) ∪ ({u} ∪ (S ∪ F))
  have I : F ⊆ G := by intro z hz; simp [G, hz]
  obtain ⟨f, Resp, X⟩ := Z G (by
    intro z hz
    simp only [G, Finset.mem_union] at hz
    rcases hz with h | h | h | h
    · exact Low₀ _ (by simpa only [Finset.mem_union] using h)
    · have eq : z = u := Finset.mem_singleton.mp h
      exact eq ▸ um.trans_lt far
    · exact LS _ h
    · exact (LF _ h).trans far)
  have PC : PosCopy (x n) d G f := ⟨Resp.mono, fun _ hz g => X _ hz g.le, Resp.bound, Resp.keep⟩
  have fd := X d (by simp [G]) le_rfl
  have fb := WP _ _ Resp (fun _ hz => by simp [G, hz])
  have fm := WA G (fun _ hz => by simp [G, hz]) _ _ PC fd fb
  have fu := WS _ _ Resp (fun _ hz => by simp [G, hz])
  have uG : u ∈ G := by simp [G]
  have mG : m ∈ G := by simp [G]
  have yG : y i ∈ G := by simp [G]
  have fy := Resp.pin _ s.le yG
  have fux : f u ≤ x i := by
    rcases (ux.trans move.le).eq_or_lt with eq | lt
    · exact (congrArg f eq).le.trans_eq fy
    · exact (Resp.mono _ uG _ yG lt).le.trans_eq fy
  have Rf : Reach (f u) (f m) := PC.keep 0 _ _ Top.1 (fun _ _ => ⟨uG, mG⟩)
  have feq : f m = m :=
    (Top.2 (reach_trans ((show Reach u m from Top.1).lower fu (fux.trans xm)) Rf)).antisymm fm
  refine ⟨f, fun a' ha b'' hb h => Resp.mono a' (I ha) b'' (I hb) h,
    fun a' ha h => X a' (I ha) h.le, ?_,
    fun a' ha => (Resp.mono a' (I ha) m mG (LF _ ha)).trans_eq feq,
    fun k' a' b'' h v' => Resp.keep k' a' b'' h (fun w' z' => let Q := v' w' z'; ⟨I Q.1, I Q.2⟩)⟩
  intro a' _ ha
  interval_cases a'
  · exact X d (I ha) le_rfl
  · exact fy
  · exact (lt_irrefl _ (LF _ ha)).elim

include hreg B U L Xmax in
theorem native_pin_roof_le_top (ju : j < u) (ml : m ≤ l)
    (Fj : FixedBelow d j δ) (H : NativeAnchoredPrefix d t δ j u)
    (Top : IsGreatest {z | Reach u z} m)
    {w_pin h_pin : Ω} (uw : u < w_pin) (Q : DirectPin u w_pin h_pin) (V : h_pin < δ) :
    h_pin ≤ m := by
  have wm := Top.2 Q.reach
  have W := native_no_long_pin hreg B U L ju ((reach_le Top.1).trans (ml.trans B.top.bound))
    H uw (wm.trans (ml.trans B.top.bound)) V Q
  by_contra! mh
  have eq := wm.antisymm (W.le_of_lt mh)
  have du : d < u := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  have Mot := Q.motion du uw
  have Md := QuietObstruction.anchored hreg U le_rfl Mot V (wm.trans (ml.trans B.top.bound))
  exact (native_high_to_top hreg B U L Xmax ju ml Fj H (Q.cofinal uw) Top
    Mot.2 V (i := 1) (by decide) Md le_rfl (reach_le Top.1) uw mh).1.ne eq

include hreg B U L in
theorem native_pivot_roof_free (ju : j < u) (Fj : FixedBelow d j δ)
    (H : NativeAnchoredPrefix d t δ j u) {w_pin h_pin : Ω}
    (uw : u < w_pin) (wl : w_pin ≤ l) (Q : DirectPin u w_pin h_pin)
    {s z : Ω} (us : u ≤ s) (N : Motion d w_pin s z) : False := by
  classical
  have dj : d < j := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans L.lt))
  have wh := Q.shape.right 0 1 (by decide) le_rfl
  let F : Finset Ω := {d, j, s, z, w_pin}
  obtain ⟨f, P⟩ := Q.respond F (by
    intro a' ha
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    exacts [dj.trans (ju.trans (uw.trans wh)), ju.trans (uw.trans wh),
      N.1.trans (N.hi.trans wh), N.hi.trans wh, wh])
  let PC : PosCopy h_pin u F f := ⟨P.mono, P.fix, P.bound, P.keep⟩
  have fd := P.fix d (by simp [F]) (dj.trans ju)
  have fj := P.fix j (by simp [F]) ju
  have fw : f w_pin = u := P.pin 0 (by decide) (show w_pin ∈ F by simp [F])
  have fsj : j < f s := fj.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) (ju.trans_le us))
  have fsu : f s < u := (P.mono _ (by simp [F]) _ (by simp [F]) (N.1.trans N.hi)).trans_eq fw
  have N' := N.map PC (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F])
  rw [fd, fw] at N'
  have ut := uw.le.trans (wl.trans B.top.bound)
  have V := ut.trans_lt U.base.bound
  have Md := QuietObstruction.anchored hreg U le_rfl N' V (N'.hi.le.trans ut)
  have Fix := native_fixed_at_cut ju.le Fj H
  exact N'.1.ne (Fix N'.2 V le_rfl Md (i := 1) (by decide) (dj.trans fsj).le fsu)

include hreg B U L in
theorem native_inside_pocket_high_fixed (ju : j < u) (Fj : FixedBelow d j δ)
    (H : NativeAnchoredPrefix d t δ j u) (R_u : Reach u m) (ml : m ≤ l)
    {w_pin h_pin : Ω} (uw : u < w_pin) (wm : w_pin ≤ m) (K : w_pin ⋖ h_pin)
    (Q : DirectPin u w_pin h_pin)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (s : i < n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u ≤ x i) (yw : y i < w_pin) (wn : w_pin ≤ y n) : x i = y i := by
  classical
  by_contra ne
  have move := (e.shape.le _ s.le).lt_of_ne ne
  have xm := (move.le.trans yw.le).trans wm
  obtain ⟨_, Z⟩ := native_horizon_fixThrough hreg B U L ju H R_u ml e V s Md ux xm move
  have du : d < u := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  have dx := du.trans_le ux
  have noM : ¬Motion d w_pin (x i) (y i) := fun N =>
    native_pivot_roof_free hreg B U L ju Fj H uw (wm.trans ml) Q ux N
  rcases wn.eq_or_lt with eq | wn
  · exact noM (eq.symm ▸ Z.relative_motion e s dx move)
  have Single := native_single_pin hreg ju H
  have Par := Single.parent hreg Q uw
  have Ruy := R_u.lower (ux.trans move.le) (yw.le.trans wm)
  have Mu : Marked (Response n x y E E) (y n) u u := by
    rcases native_cofinal_row hreg B U L ju ((reach_le R_u).trans (ml.trans B.top.bound))
      H (Q.cofinal uw) e V s (ux.trans move.le) (yw.le.trans (wm.trans (ml.trans B.top.bound)))
      Ruy Md with A | ⟨_, uz, P⟩
    · exact A.1
    · exact (yw.ne (Single P uz Q uw)).elim
  obtain ⟨S, LS, WS⟩ := Mu
  apply noM
  refine ⟨move, unfold_E.mpr ⟨trip_shape dx move.le yw, ?_⟩⟩
  intro F LF
  let G : Finset Ω := {d, u, w_pin, y i} ∪ (S ∪ F) ∪ (if h_pin < y n then {h_pin} else ∅)
  have I : F ⊆ G := by intro z hz; simp [G, hz]
  have yyn := e.shape.right _ _ s le_rfl
  obtain ⟨f, P, X⟩ := Z G (by
    intro z hz
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ((rfl | rfl | rfl | rfl) | r' | r') | r'
    · exact dx.trans (move.trans yyn)
    · exact uw.trans wn
    · exact wn
    · exact yyn
    · exact LS _ r'
    · exact (LF _ r').trans wn
    · split_ifs at r' with hn
      · exact (Finset.mem_singleton.mp r') ▸ hn
      · exact (Finset.notMem_empty _ r').elim)
  have PC : PosCopy (x n) d G f := ⟨P.mono, fun _ hz g => X _ hz g.le, P.bound, P.keep⟩
  have uG : u ∈ G := by simp [G]
  have wG : w_pin ∈ G := by simp [G]
  have yG : y i ∈ G := by simp [G]
  have fu := WS _ _ P (fun _ hz => by simp [G, hz])
  have fy := P.pin _ s.le yG
  have fux : f u ≤ x i := (P.mono _ uG _ yG (ux.trans_lt move)).le.trans_eq fy
  have fw : f w_pin ≤ w_pin := by
    rcases le_or_gt (y n) h_pin with nh | hn
    · exact K.le_of_lt ((P.bound _ wG).trans_le ((e.shape.le _ le_rfl).trans nh))
    by_contra! wfw
    have Rf : Reach (f u) (f w_pin) := PC.keep 0 _ _ Q.reach (fun _ _ => ⟨uG, wG⟩)
    have fuw := fux.trans_lt (move.trans yw)
    have eq : f u = u := (le_of_not_gt fun g => Par.gap _ g fuw (Rf.lower fuw.le wfw.le)).antisymm fu
    have hG : h_pin ∈ G := by simp [G, hn]
    have Q' := Q.map PC uG wG hG
    have strict := P.mono _ uG _ wG uw
    rw [eq] at Q' strict
    exact wfw.ne' (Single Q' strict Q uw)
  refine ⟨f, fun a' ha b'' hb l' => P.mono _ (I ha) _ (I hb) l',
    fun a' ha l' => X _ (I ha) l'.le, ?_,
    fun a' ha => (P.mono _ (I ha) _ wG (LF _ ha)).trans_le fw,
    fun k' a' b'' e' g => P.keep _ _ _ e' (fun m' r' => ⟨I (g _ r').1, I (g _ r').2⟩)⟩
  intro a' _ ha
  interval_cases a'
  · exact X _ (I ha) le_rfl
  · exact fy
  · exact (lt_irrefl _ (LF _ ha)).elim

include hreg B U L Xmax in
theorem native_high_response (ju : j < u) (ml : m ≤ l)
    (Fj : FixedBelow d j δ) (H : NativeAnchoredPrefix d t δ j u)
    (C : ReachCofinal u u) (Top : IsGreatest {z | Reach u z} m)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (s : i < n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u ≤ x i) (xm : x i ≤ m) (move : x i < y i) (far : m < y n) :
    ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ G f, F ⊆ G ∧ Response n x y E E G f ∧ f m = m ∧ u ≤ f u ∧ f u ≤ x i ∧
        (∀ z ∈ G, z ≤ d → f z = z) := by
  classical
  have um := reach_le Top.1
  have du : d < u := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  obtain ⟨_, Z⟩ := native_horizon_fixThrough hreg B U L ju H Top.1 ml e V s Md ux xm move
  have ym : y i ≤ m := le_of_not_gt fun my =>
    native_horizon_no_cross hreg B U L Xmax ju ml Fj H C Top e V s Md ux xm my
  have Ruy := (show Reach u m from Top.1).lower (ux.trans move.le) ym
  obtain ⟨b', jb, bu, TopB, Blk⟩ := native_horizon_anchor hreg B U L ju (ml.trans B.top.bound) H C Top
  have Ub : NativeUncovered d t δ j u b' := by
    rintro ⟨a', c', ab, bc, cu, S⟩
    exact (cu.trans_le um).not_ge
      (S.top.2 (reach_trans ((show Reach a' c' from S.top.1).lower ab bc) TopB.1))
  have Nb := no_step_of_reach TopB.1 (bu.trans_le um)
  have Rb : RowGuard d b' t δ := by
    rcases H b' jb.le bu with C' | ⟨_, G, _⟩
    · exact (Ub C').elim
    · exact G Nb
  have Mb := (Rb e V s (bu.le.trans (ux.trans move.le))
    (ym.trans (ml.trans B.top.bound))
    ((show Reach b' m from TopB.1).lower (bu.le.trans (ux.trans move.le)) ym) Md).1
  obtain ⟨A, LA, WA⟩ := Blk
  obtain ⟨P, LP, WP⟩ := Mb
  have yyn := e.shape.right _ _ s le_rfl
  have Low₀ : ∀ z ∈ ({d, b', m, y i} ∪ (A ∪ P) : Finset Ω), z < y n := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | hz | hz
    exacts [du.trans (um.trans_lt far), (bu.trans_le um).trans far, far, yyn,
      (LA _ hz).trans_lt far, LP _ hz]
  have ym' : y i < m := by
    by_contra! my
    let G : Finset Ω := {d, b', m, y i} ∪ (A ∪ P)
    obtain ⟨f, Resp, X⟩ := Z G Low₀
    have PC : PosCopy (x n) d G f := ⟨Resp.mono, fun _ hz g => X _ hz g.le, Resp.bound, Resp.keep⟩
    have fd := X d (by simp [G]) le_rfl
    have fb := WP _ _ Resp (fun _ hz => by simp [G, hz])
    have fm := WA G (fun _ hz => by simp [G, hz]) _ _ PC fd fb
    have eq := ym.antisymm my
    have fy := Resp.pin _ s.le (show y i ∈ G by simp [G])
    exact (move.trans_eq eq).not_ge (fm.trans_eq ((congrArg f eq).symm.trans fy))
  have Mu : Marked (Response n x y E E) (y n) u u := by
    rcases native_cofinal_row hreg B U L ju (um.trans (ml.trans B.top.bound)) H
      C e V s (ux.trans move.le) (ym.trans (ml.trans B.top.bound)) Ruy Md with R | ⟨K, _, _⟩
    · exact R.1
    · exact (K.2 ym' far).elim
  obtain ⟨S, LS, WS⟩ := Mu
  intro F LF
  let G : Finset Ω := ({d, b', m, y i} ∪ (A ∪ P)) ∪ ({u} ∪ (S ∪ F))
  have I : F ⊆ G := by intro z hz; simp [G, hz]
  obtain ⟨f, Resp, X⟩ := Z G (by
    intro z hz
    simp only [G, Finset.mem_union] at hz
    rcases hz with h | h | h | h
    · exact Low₀ _ (by simpa only [Finset.mem_union] using h)
    · have eq : z = u := Finset.mem_singleton.mp h
      exact eq ▸ um.trans_lt far
    · exact LS _ h
    · exact LF _ h)
  have PC : PosCopy (x n) d G f := ⟨Resp.mono, fun _ hz g => X _ hz g.le, Resp.bound, Resp.keep⟩
  have fd := X d (by simp [G]) le_rfl
  have fb := WP _ _ Resp (fun _ hz => by simp [G, hz])
  have fm := WA G (fun _ hz => by simp [G, hz]) _ _ PC fd fb
  have fu := WS _ _ Resp (fun _ hz => by simp [G, hz])
  have uG : u ∈ G := by simp [G]
  have mG : m ∈ G := by simp [G]
  have yG : y i ∈ G := by simp [G]
  have fy := Resp.pin _ s.le yG
  have fux : f u ≤ x i := by
    rcases (ux.trans move.le).eq_or_lt with eq | lt
    · exact (congrArg f eq).le.trans_eq fy
    · exact (Resp.mono _ uG _ yG lt).le.trans_eq fy
  have Rf : Reach (f u) (f m) := PC.keep 0 _ _ Top.1 (fun _ _ => ⟨uG, mG⟩)
  have feq : f m = m :=
    (Top.2 (reach_trans ((show Reach u m from Top.1).lower fu (fux.trans xm)) Rf)).antisymm fm
  exact ⟨G, f, I, Resp, feq, fu, fux, X⟩

include hreg B U L Xmax in
theorem native_no_high_pivot_cross (ju : j < u) (ml : m ≤ l)
    (Fj : FixedBelow d j δ) (H : NativeAnchoredPrefix d t δ j u)
    (Top : IsGreatest {z | Reach u z} m)
    {w_pin h_pin : Ω} (uw : u < w_pin) (hm : h_pin ≤ m) (Q : DirectPin u w_pin h_pin)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (s : i < n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u ≤ x i) (xw : x i < w_pin) (wy : w_pin ≤ y i) (far : m < y n) : False := by
  classical
  have wh := Q.shape.right 0 1 (by decide) le_rfl
  have xm := xw.le.trans (wh.le.trans hm)
  have move := xw.trans_le wy
  let F : Finset Ω := {d, u, w_pin, h_pin, m, y i}
  obtain ⟨G, f, I, P, fm, fu, fux, _⟩ := native_high_response hreg B U L Xmax ju ml Fj H
    (Q.cofinal uw) Top e V s Md ux xm move far F (by
      intro z hz
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans
        (L.lt.trans (ju.trans (uw.trans (wh.trans (hm.trans_lt far))))))),
        uw.trans (wh.trans (hm.trans_lt far)), wh.trans (hm.trans_lt far), hm.trans_lt far, far,
        e.shape.right _ _ s le_rfl])
  have uG : u ∈ G := I (by simp [F])
  have mG : m ∈ G := I (by simp [F])
  have wG : w_pin ∈ G := I (by simp [F])
  have hG : h_pin ∈ G := I (by simp [F])
  have yG : y i ∈ G := I (by simp [F])
  let PC : PosCopy (x n) (x 0) G f := ⟨P.mono, P.fix, P.bound, P.keep⟩
  have Par := (native_single_pin hreg ju H).parent hreg Q uw
  have Rf : Reach (f u) (f m) := PC.keep 0 _ _ Top.1 (fun _ _ => ⟨uG, mG⟩)
  have fuw := fux.trans_lt xw
  have eq : f u = u := (le_of_not_gt fun g => Par.gap _ g fuw
    ((fm ▸ Rf).lower fuw.le (wh.le.trans hm))).antisymm fu
  have Q' := Q.map PC uG wG hG
  have str := P.mono _ uG _ wG uw
  rw [eq] at Q' str
  have fw := native_single_pin hreg ju H Q' str Q uw
  have fy := P.pin _ s.le yG
  have fx : f w_pin ≤ x i := (wy.eq_or_lt.elim (fun z => (congrArg f z).le)
      (fun z => (P.mono _ wG _ yG z).le)).trans_eq fy
  exact xw.not_ge (fw ▸ fx)

/-! ## Section 4: Anchor-Successor Reduction for Post-Pivot High Motion -/

include hreg B U L Xmax in
/-- **Post-Pivot High Motion Reduction (`native_high_postpivot_reduces_to_anchor_succ`)**:
Under `NativeAnchoredPrefix d t δ j u` (with zero `ClosedImmediate` and zero `ShortPin`),
any high marked movement above the pivot (`m < y n < δ`, `w_pin ≤ x i ≤ m`, `x i < y i`)
reduces via `RootGuard.reset` + `BlockThrough.level` + `native_pin_target_mark` to a 2-step
motion `Motion b' m_next (x i) (y i)` at `m ⋖ m_next` over an anchor `b' ∈ (j, u)` satisfying:
1. `IsGreatest {z | Reach b' z} m` and `PrefixLevel b' m`,
2. `w_pin < x i < y i < m ⋖ m_next` and `h_pin < m`,
3. `Motion b' m_next (x i) (y i)`,
4. `Marked (Response 2 (triple b' (x i) m_next) (triple b' (y i) m_next) E E) m_next w_pin w_pin`,
5. `∀ x' y', b' < x' → x' < w_pin → y' < m → ¬Motion b' m_next x' y'`. -/
theorem native_high_postpivot_reduces_to_anchor_succ (ju : j < u) (ml : m ≤ l)
    (Fj : FixedBelow d j δ) (H : NativeAnchoredPrefix d t δ j u)
    (Top : IsGreatest {z | Reach u z} m)
    {w_pin h_pin : Ω} (uw : u < w_pin) (K : w_pin ⋖ h_pin) (hm : h_pin ≤ m)
    (Q : DirectPin u w_pin h_pin)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (s : i < n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (wx : w_pin ≤ x i) (xm : x i ≤ m) (move : x i < y i) (far : m < y n) :
    ∃ b' m_next,
      j < b' ∧ b' < u ∧ m ⋖ m_next ∧ m_next < δ ∧ h_pin < m ∧
      w_pin < x i ∧ y i < m ∧
      IsGreatest {z | Reach b' z} m ∧
      PrefixLevel b' m ∧
      Motion b' m_next (x i) (y i) ∧
      Marked (Response 2 (triple b' (x i) m_next) (triple b' (y i) m_next) E E) m_next w_pin w_pin ∧
      (∀ x' y', b' < x' → x' < w_pin → y' < m → ¬Motion b' m_next x' y') := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have C := Q.cofinal uw
  have mt : m ≤ t := ml.trans B.top.bound
  have ym : y i < m :=
    (native_high_to_top hreg B U L Xmax ju ml Fj H C Top e V s Md
      (uw.le.trans wx) xm move far).1
  have hm_lt : h_pin < m := hm.lt_of_ne fun eq =>
    (K.2 (wx.trans_lt move) (ym.trans_eq eq.symm)).elim
  have wx_lt : w_pin < x i := wx.lt_of_ne fun eq =>
    move.ne (native_pivot_finite_fixed hreg B U L ju H Top.1 mt uw K Q e V s Md
      (eq ▸ FiniteLayer.base w_pin) ym.le (hm_lt.trans far))
  obtain ⟨m_next, Km⟩ := exists_covBy_of_noMaxOrder m
  have mn_le_yn : m_next ≤ y n := le_of_not_gt (Km.2 far)
  have mn_lt_δ : m_next < δ := mn_le_yn.trans_lt V
  -- Extract anchor `b'` with `RootGuard` and `BlockThrough d b' m m`
  have D_tail := native_guard_tail hreg B L ju ((reach_le Top.1).trans mt) H C
  obtain ⟨a_s, l', H_s, B_le⟩ := D_tail.cofinal.shared U D_tail.low D_tail.bound
  have eq_l : l' = m :=
    ((H_s.top.2 (reach_trans H_s.to_limit Top.1)).antisymm
      (Top.2 (H_s.closed hreg D_tail.cofinal))).symm
  subst l'
  obtain ⟨b', G_lt, bu, R_bu, Rb⟩ := D_tail.tail _ (max_lt H_s.below ju)
  have ab : a_s ≤ b' := (le_max_left _ _).trans G_lt.le
  have jb : j < b' := (le_max_right _ _).trans_lt G_lt
  have db : d < b' := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
  have TopB : IsGreatest {z | Reach b' z} m :=
    ⟨H_s.common _ (H_s.above.trans_le ab) bu R_bu, fun _ Q' => H_s.sub ab bu.le Q'⟩
  have hk : ∃ k_b, (b' = k_b ∨ b' ⋖ k_b) ∧ k_b ≤ u ∧ ¬AnyMotion (o) d k_b := by
    by_cases Mb : AnyMotion (o) d b'
    · obtain ⟨k_b, Kb⟩ := exists_covBy_of_noMaxOrder b'
      have W : k_b ≤ u := le_of_not_gt (Kb.2 bu)
      exact ⟨k_b, .inr Kb, W, QuietObstruction.safe_succ hreg U Mb Kb (W.trans D_tail.bound)⟩
    · exact ⟨b', .inl rfl, bu.le, Mb⟩
  obtain ⟨k_b, Lkb, kbu, Nkb⟩ := hk
  have bk : b' ≤ k_b := Lkb.elim le_of_eq CovBy.le
  have D_b : RootGuard (o) d b' k_b m :=
    Rb.restrict db.le TopB.1 (B_le.trans_lt U.base.bound) B_le Lkb Nkb
  have Blk : BlockThrough d b' m m :=
    (D_b.last_test hreg U B_le (kbu.trans (reach_le Top.1)) TopB).block (db.le.trans bk)
  have L_bm : PrefixLevel b' m := Blk.level db (bu.le.trans (reach_le Top.1))
  -- Marker `Mb` for `b'` in `e`
  have Mb : Marked (Response n x y E E) (y n) b' b' :=
    (Rb e V s (bu.le.trans ((uw.le.trans wx).trans move.le)) (ym.le.trans mt)
      ((show Reach b' m from TopB.1).lower (bu.le.trans ((uw.le.trans wx).trans move.le)) ym.le) Md).1
  obtain ⟨P_b, LP_b, WP_b⟩ := Mb
  -- Build `M_next : Motion b' m_next (x i) (y i)` via `D_b.reset`
  have bx : b' < x i := bu.trans (uw.trans wx_lt)
  have kbx : k_b < x i := kbu.trans_lt (uw.trans wx_lt)
  have kby : k_b < y i := kbx.trans move
  have M_next : Motion b' m_next (x i) (y i) := by
    refine ⟨move, unfold_E.mpr ⟨trip_shape bx move.le (ym.trans Km.lt), ?_⟩⟩
    intro F LF
    have LF_le : ∀ z ∈ F, z ≤ m := fun z hz => Km.le_of_lt (LF z hz)
    let F₀ : Finset Ω := {o, d, b', k_b, y i, m} ∪ F
    have LF₀_le : ∀ z ∈ F₀, z ≤ m := by
      intro z hz
      simp only [F₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl) | hz
      exacts [botElem_le hreg m, (db.trans (bu.trans_le (reach_le Top.1))).le,
        (bu.trans_le (reach_le Top.1)).le, kbu.trans (reach_le Top.1), ym.le, le_rfl, LF_le z hz]
    obtain ⟨G, f, IG, Resp, fm_eq, _, _, X_fix⟩ :=
      native_high_response hreg B U L Xmax ju ml Fj H C Top e V s Md
        (uw.le.trans wx) xm move far (F₀ ∪ P_b) (by
          intro z hz
          rcases Finset.mem_union.mp hz with hz | hz
          · exact (LF₀_le z hz).trans_lt far
          · exact LP_b z hz)
    have sub₀ : F₀ ⊆ G := Finset.subset_union_left.trans IG
    have subP : P_b ⊆ G := Finset.subset_union_right.trans IG
    have subF : F ⊆ F₀ := Finset.subset_union_right
    have PC₀ : PosCopy (x n) d F₀ f :=
      (⟨Resp.mono, fun _ hz g => X_fix _ hz g.le, Resp.bound, Resp.keep⟩ : PosCopy (x n) d G f).restrict sub₀
    have fd_eq : f d = d := X_fix d (sub₀ (by simp [F₀])) le_rfl
    have fb_ge : b' ≤ f b' := WP_b G f Resp subP
    have fF₀_le : ∀ z ∈ F₀, f z ≤ m := fun z hz =>
      (LF₀_le z hz).eq_or_lt.elim (fun e' => (congrArg f e').le.trans_eq fm_eq)
        (fun lt' => (PC₀.mono z hz m (by simp [F₀]) lt').le.trans_eq fm_eq)
    have L_fd : RowGuard d (f d) m δ := by
      rw [fd_eq]; exact (RowGuard.base U).lower mt
    have W : PosCopy (x n) k_b F₀ (restoreThrough k_b f) :=
      D_b.reset hreg U mt PC₀ (by simp [F₀]) (by simp [F₀]) (by simp [F₀]) (by simp [F₀])
        fb_ge L_fd LF₀_le fF₀_le
    let g := restoreThrough k_b f
    have gm_eq : g m = m :=
      (show restoreThrough k_b f m = f m from if_neg (kby.trans ym).not_ge).trans fm_eq
    have gy_eq : g (y i) = x i :=
      (show restoreThrough k_b f (y i) = f (y i) from if_neg kby.not_ge).trans
        (Resp.pin i s.le (sub₀ (by simp [F₀])))
    have gb_eq : g b' = b' := show restoreThrough k_b f b' = b' from if_pos bk
    refine ⟨g,
      fun p₁ hp₁ q₁ hq₁ pq => W.mono p₁ (subF hp₁) q₁ (subF hq₁) pq,
      fun p₁ hp₁ pb => W.fix p₁ (subF hp₁) (pb.trans_le bk), ?_, ?_,
      fun n' u' v' e' onF => W.keep n' u' v' e' fun j' hj' => ⟨subF (onF j' hj').1, subF (onF j' hj').2⟩⟩
    · intro idx _ hmem
      interval_cases idx
      · exact gb_eq
      · exact gy_eq
      · exact (lt_irrefl m_next (LF m_next hmem)).elim
    · intro p₁ hp₁
      rcases (LF_le p₁ hp₁).eq_or_lt with rfl | pm
      · exact gm_eq.trans_lt Km.lt
      · exact (W.mono p₁ (subF hp₁) m (by simp [F₀]) pm).trans (gm_eq.trans_lt Km.lt)
  -- `Marked ... d d` holds trivially on any `Motion b' m_next x' y'` because `d < b'`
  have md_of_motion : ∀ {x' y' : Ω} (M' : Motion b' m_next x' y'),
      Marked (Response 2 (triple b' x' m_next) (triple b' y' m_next) E E) m_next d d := by
    intro x' y' M'
    refine ⟨{d}, ?_, ?_⟩
    · intro z hz
      obtain rfl : z = d := Finset.mem_singleton.mp hz
      exact db.trans (M'.lo.trans (M'.1.trans M'.hi))
    · intro G f R I
      exact (R.fix d (I (Finset.mem_singleton_self d)) db).ge
  have Mw : Marked (Response 2 (triple b' (x i) m_next) (triple b' (y i) m_next) E E)
      m_next w_pin w_pin :=
    native_pin_target_mark hreg B U L ju H Top.1 mt uw K Q M_next.2 mn_lt_δ (i := 1) (by decide)
      (md_of_motion M_next) wx ym.le (hm_lt.trans Km.lt)
  have NoBefore : ∀ x' y', b' < x' → x' < w_pin → y' < m → ¬Motion b' m_next x' y' := by
    intro x' y' bx' xw' y'm M'
    have Md' := md_of_motion M'
    rcases lt_or_ge x' u with xu' | ux'
    · exact M'.1.ne ((native_fixed_at_cut ju.le Fj H) M'.2 mn_lt_δ
        ((reach_le Top.1).trans Km.le) Md' (i := 1) (by decide) (db.trans bx').le xu')
    · rcases lt_or_ge y' w_pin with yw' | wy'
      · exact M'.1.ne (native_inside_pocket_high_fixed hreg B U L ju Fj H Top.1 ml
          uw (K.le.trans hm) K Q M'.2 mn_lt_δ (i := 1) (by decide) Md' ux' yw'
          ((K.le.trans hm).trans Km.le))
      · exact native_no_high_pivot_cross hreg B U L Xmax ju ml Fj H Top uw hm Q
          M'.2 mn_lt_δ (i := 1) (by decide) Md' ux' xw' wy' Km.lt
  exact ⟨b', m_next, jb, bu, Km, mn_lt_δ, hm_lt, wx_lt, ym, TopB, L_bm, M_next, Mw, NoBefore⟩

/-! ## Section 5: Outer-Horizon Closure Under `NativeAnchoredPrefix` -/

include hreg B U L J in
/-- Once `NativeAnchoredPrefix d t δ j l_next` (`l ⋖ l_next`) reaches the outer horizon `l`,
both `NativeCofinalCover (o) d l_next` and `ProtectedThroughAct (o) d l t δ` hold
unconditionally (without `ClosedImmediate` or `ShortPin`). -/
theorem protectedThroughAct_outer_of_native_prefix
    (Fj : FixedBelow d j δ) {l_next : Ω} (Kl : l ⋖ l_next)
    (H : NativeAnchoredPrefix d t δ j l_next) :
    NativeCofinalCover (o) d l_next ∧ ProtectedThroughAct (o) d l t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have jl : j ≤ l := L.le
  have Hl_next : FixedBelow d l_next δ := native_fixed_at_cut (jl.trans Kl.le) Fj H
  have Cov_j : NativeCofinalCover (o) d j :=
    (cofinalCover_of_noCofinal_below hreg B U L (fun _ jz zj => (jz.not_gt zj).elim)).toNative hreg
  have Cov : NativeCofinalCover (o) d l_next := by
    intro u' du' u'_lt Cu'
    rcases lt_or_ge u' j with u'j | ju'
    · exact Cov_j u' du' u'j Cu'
    · rcases H u' ju' u'_lt with ⟨p', c', pu', u'c', _, S⟩ | ⟨NP, _, _⟩
      · obtain ⟨c'_next, Kc'⟩ := exists_covBy_of_noMaxOrder c'
        refine ⟨p', c'_next, pu', ?_, fun _ Ru'y => ?_⟩
        · intro s z h ps _ sz hc P
          exact S.nativeImmediate s z h ps sz (Kc'.le_of_lt hc) P
        · have Rp'u' : Reach p' u' := (show Reach p' c' from S.top.1).lower pu' u'c'
          exact (S.top.2 (reach_trans Rp'u' Ru'y)).trans Kc'.le
      · refine ⟨u', l_next, le_rfl, ?_, fun _ Ru'y => ?_⟩
        · intro s z h u's _ sz hl P
          have sl : s ≤ l := Kl.le_of_lt ((sz.trans (P.shape.right 0 1 (by decide) le_rfl)).trans hl)
          have zt : z ≤ t := (Kl.le_of_lt ((P.shape.right 0 1 (by decide) le_rfl).trans hl)).trans B.top.bound
          have hδ : h < δ := ((Kl.le_of_lt hl).trans B.top.bound).trans_lt U.base.bound
          exact native_prefix_pin_immediate hreg U H (ju'.trans u's) (sl.trans_lt Kl.lt) sz zt hδ P
        · have u'l : u' ≤ l := Kl.le_of_lt u'_lt
          have ru' : r < u' := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le ju'))
          have Rru' : Reach r u' := (show Reach r l from B.top.top.1).lower ru'.le u'l
          exact (B.top.top.2 (reach_trans Rru' Ru'y)).trans Kl.le
  have dl : d < l := B.below.low.trans B.top.longer
  obtain ⟨b_pin, br, Pin⟩ := B.pin
  have Rdl : Reach d l := (U.limit.reach hreg U.lt.le).2.lower dl.le B.top.bound
  have Act : ActiveLevel (o) d l :=
    Cov.active hreg Pin (br.trans B.top.longer) Rdl Kl.le
      (B.below.test_last hreg U B.top B.noAge B.active)
  have lt_t : l < t := by
    refine B.top.bound.lt_of_ne fun EqTop => ?_
    obtain ⟨n, x, y, i, e, Ht, V, s, G, move, Y⟩ := QuietObstruction.high_witness U
    have W : t < y n := Ht.trans_le (e.shape.le _ le_rfl)
    have Z := (U.minimal.local_lower hreg U.base e Ht V s (U.limit.1.trans G) move Y).1
    have Md : Marked (Response n x y E E) (y n) d d := by
      by_contra N
      exact (U.immediate hreg (QuietObstruction.exceptional hreg U e V s
        (G.trans move).le Y N).motion).2 Z W
    have l'yn : l_next ≤ y n := le_of_not_gt (Kl.2 (EqTop.symm ▸ W))
    have xl' : x i < l_next := ((move.le.trans Y).trans_eq EqTop.symm).trans_lt Kl.lt
    exact move.ne (Hl_next e V l'yn Md s G.le xl')
  have Closed : ∀ ⦃u' w'⦄, d < u' → u' ≤ l → Reach u' w' → w' ≤ l := by
    intro u' w' du' u'l R
    rcases lt_or_ge u' r with u'r | ru'
    · exact (B.below.closed du' u'r R).le.trans B.top.longer.le
    · exact B.top.top.2 (reach_trans ((show Reach r l from B.top.top.1).lower ru' u'l) R)
  have Stop : ∀ ⦃v' z' m'⦄, d ≤ v' → v' ≤ l → l < z' → z' < m' → ChainStop d d v' m' := by
    intro v' z' m' dv' v'l lz' z'm'
    have lm' : l < m' := lz'.trans z'm'
    rcases lt_or_ge v' j with v'j | jv'
    · exact B.stop_before hreg U J L jl dv' v'j (jl.trans_lt lm').le
    · obtain ⟨A, Al, HA⟩ := native_swept_base_exclusion (j := j) hreg B U
      obtain ⟨p_base, pc, Q_base⟩ := B.roof.base_pin hreg U
      have da : d < a := B.below.low.trans B.roof.above
      have rc : r < c := B.roof.above.trans B.roof.roof_lt
      have cl : c < l := L.lt.trans_le jl
      have rl : r < l := rc.trans cl
      let A_st : Finset Ω := {d, a, p_base} ∪ A
      refine ⟨A_st, ?_, ?_⟩
      · intro z hz
        simp only [A_st, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl) | hz
        exacts [dl.trans lm', (B.roof.roof_lt.trans cl).trans lm', (pc.trans_lt cl).trans lm',
          ((Al _ hz).trans_lt cl).trans lm']
      intro F s' f Sub PC R
      by_contra! df
      have dF : d ∈ F := Sub (by simp [A_st])
      have aF : a ∈ F := Sub (by simp [A_st])
      have pF : p_base ∈ F := Sub (by simp [A_st])
      have C_fd : ReachCofinal (f d) (f d) :=
        (Q_base.map PC dF aF pF).cofinal (PC.mono _ dF _ aF da)
      have r_le_v' : r ≤ v' := (rc.trans (L.lt.trans_le jv')).le
      have r_lt_fd : r < f d :=
        (B.below.source_above r_le_v' df R).lt_of_ne fun e => B.below.no_cofinal (e.symm ▸ C_fd)
      have c_lt_fd : c < f d := by
        by_contra! fdc
        have S := B.roof.local_seal hreg U B.below.low
        exact (L.lt.trans_le jv').not_ge (S.test.isolates S.low S.reach r_lt_fd fdc R)
      have j_le_fd : j ≤ f d := by
        by_contra! fdj
        have Ffd : FiniteLayer c (f d) := (L.all _ fdj).resolve_left c_lt_fd.not_gt
        exact not_step_of_reachCofinal C_fd (step_of_finiteLayer_lt Ffd c_lt_fd)
      have fd_lt_lnext : f d < l_next := ((reach_le R).trans v'l).trans_lt Kl.lt
      apply HA (Finset.subset_union_right.trans Sub) PC
      rcases H (f d) j_le_fd fd_lt_lnext with ⟨p', c', pf, fc, _, C⟩ | ⟨NP, _, _⟩
      · exact .inl ⟨p', c', pf, fc, C⟩
      · exact .inr NP
  have Fixed : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → l < y n →
      Marked (Response n x y E E) (y n) d d → i < n → d ≤ x i → x i ≤ l → x i = y i :=
    fun _ _ _ _ e V lyn Md s dx xl =>
      Hl_next e V (le_of_not_gt (Kl.2 lyn)) Md s dx (xl.trans_lt Kl.lt)
  exact ⟨Cov, ⟨⟨dl.le, lt_t, Act.to_prefixLevel dl.le, Closed, Stop, Fixed⟩, Act⟩⟩

end NativeSweep

#print axioms DirectPin.reach_of_covBy
#print axioms NativeCofinalCover.exclude
#print axioms NativeCofinalCover.active
#print axioms native_covered_base_exclusion
#print axioms native_spine_stop
#print axioms native_guard_tail
#print axioms native_cofinal_row
#print axioms native_no_long_pin
#print axioms native_gap
#print axioms native_single_pin
#print axioms native_prefix_pin_immediate
#print axioms native_subhorizon_pin_immediate
#print axioms native_horizon_fixThrough
#print axioms native_horizon_anchor
#print axioms native_horizon_no_cross
#print axioms native_pin_target_mark
#print axioms native_pivot_finite_fixed
#print axioms native_high_to_top
#print axioms native_pin_roof_le_top
#print axioms native_inside_pocket_high_fixed
#print axioms native_high_response
#print axioms native_no_high_pivot_cross
#print axioms native_high_postpivot_reduces_to_anchor_succ
#print axioms protectedThroughAct_outer_of_native_prefix

end LogicUnity.CrossRepo.JointPinsClosureNativeSweep
