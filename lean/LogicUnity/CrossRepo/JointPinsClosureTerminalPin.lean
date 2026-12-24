import LogicUnity.CrossRepo.JointPinsClosureNoJumpBranch

/-!
# Transfinite Elimination of Quiet Cofinal Horizons and Reduction to an Exact Terminal Pin

Building on `JointPinsClosureNoJumpBranch`, we eliminate **all** `¬ReachCofinal` side-conditions
across `[j, l]` whenever no cofinal point `v ∈ (j, l)` carries an **exact terminal horizon pin**
`v < w_v ⋖ l_v` (`DirectPin v w_v l_v` at its greatest reach `l_v`):

1. **`no_incomingPin_of_fixedBelow_at`:** `FixedBelow d z δ` alone excludes `IncomingPin d z` for
   every `z ∈ [j, l]`, requiring no `¬ReachCofinal` hypothesis on `[j, z)`.
2. **`reachParent_in_band`:** Using `ReachCofinal.closed`, every nonstep, non-cofinal `u ∈ [j, l]`
   admits a nonstep `ReachParent p u` with `p = r ∨ (j ≤ p ∧ p < u)` without `¬ReachCofinal`
   below `u`.
3. **`spineStop_of_fixedBelow` and `no_subhorizon_pin_of_fixedBelow`:** `B.pin` yields
   `SpineStop d u` from `FixedBelow` on `[j, u]`, and reflecting along `Reach v l_v` rules out
   every `DirectPin v w_v k_v` with `v < w_v` and `k_v < l_v` (pulling any intermediate reach to
   `z ∈ (v, w_v)` also yields `ReachParent v w_v` when `w_v ⋖ l_v`).
4. **`descent_blockThrough_across_cofinals` and `no_jump_row_of_fixedBelow_all`:** Unified
   well-founded `BlockThrough` descent across arbitrarily many cofinal and non-cofinal ancestors,
   proving that without a `TerminalCofinalPin`, `FixedBelow d v δ` propagates across the entire
   interval `[j, l_next]` (`l ⋖ l_next`) and contradicts `MaxCofinalCover (o) d r t δ`.
5. **`gap_forces_terminal_cofinal_pin`:** Consequently, in ZFC, `(iterCore hreg 1).1 < coreLimit hreg`
   unconditionally forces a cofinal point `v ∈ (j, l)` (`ReachCofinal v v`, `FixedBelow` on `[j, v]`,
   `SpineStop d v`, `¬IncomingPin d v`, `GuardTail d v t δ`) whose greatest reach `l_v ≤ l` is an
   immediate successor `w_v ⋖ l_v` carrying `Motion d l_v v w_v`, `DirectPin v w_v l_v`,
   `ReachParent v w_v`, reach-isolation `∀ z ∈ (v, w_v), ∀ y', Reach z y' → y' < w_v`, and full
   `RowGuard` at `v` for all roofs `y n ≠ l_v`.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureTerminalPin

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

/-- Reflexive `BlockThrough`. -/
theorem blockThrough_refl (d u : Ω) : BlockThrough d u u u :=
  ⟨∅, by simp, fun _ _ _ _ _ _ hu => hu⟩

/-- `FiniteLayer` is upward-restrictable in its lower endpoint: if `FiniteLayer w u` and
`w ≤ z ≤ u`, then `FiniteLayer z u`. -/
theorem finiteLayer_from_mid {w z u : Ω} (F : FiniteLayer w u) (wz : w ≤ z) (zu : z ≤ u) :
    FiniteLayer z u := by
  obtain ⟨m, J⟩ := F
  induction m generalizing u with
  | zero =>
    obtain rfl := iterSucc_zero.mp J
    rw [le_antisymm zu wz]
    exact FiniteLayer.base _
  | succ m ih =>
    rcases zu.eq_or_lt with rfl | lt
    · exact FiniteLayer.base _
    obtain ⟨r, h, s⟩ := J
    exact (ih (s.le_of_lt lt) h).next s

/-- Exact terminal-horizon pin configuration at a cofinal point `v ∈ (j, l)`:
the greatest reach `l_v` of `v` is an immediate successor `w_v ⋖ l_v ≤ l` carrying
`Motion d l_v v w_v`, `DirectPin v w_v l_v`, `ReachParent v w_v`, reach-closure of `(v, w_v)`
below `w_v`, and full `RowGuard` at `v` for all roofs `y n ≠ l_v`. -/
structure TerminalCofinalPin (d j l t δ v w_v l_v : Ω) : Prop where
  above_j : j < v
  lt_w : v < w_v
  step : w_v ⋖ l_v
  le_l : l_v ≤ l
  cofinal : ReachCofinal v v
  greatest : IsGreatest {z | Reach v z} l_v
  fixed_below : ∀ z, j ≤ z → z ≤ v → FixedBelow d z δ
  spine : SpineStop d v
  no_incoming : ¬IncomingPin d v
  guard_tail : GuardTail d v t δ
  motion : Motion d l_v v w_v
  pin : DirectPin v w_v l_v
  parent : ReachParent v w_v
  closed_mid : ∀ ⦃z y'⦄, v < z → z < w_v → Reach z y' → y' < w_v
  row_ne : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄,
    E n x y → y n < δ → y n ≠ l_v → i < n → v ≤ y i → y i ≤ t →
    Reach v (y i) → Marked (Response n x y E E) (y n) d d →
      Marked (Response n x y E E) (y n) v v ∧ ∀ m ≤ n, x m ≤ v → x m = y m

section UnconditionalHorizonClimb

variable {a b c d p q r t w k l v j δ u u_hi y_hi : Ω}
variable {n i : ℕ} {x y : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (Xmax : MaxCofinalCover (botElem hreg) d r t δ)

include hreg B U in
/-- `FixedBelow d z δ` alone excludes `IncomingPin d z` for every `z ∈ [j, l]` (requiring no
non-cofinality assumption on `[j, z)`). -/
theorem no_incomingPin_of_fixedBelow_at (L : LayerEnd c j) (jz : j ≤ z) (zl : z ≤ l)
    (Hz : FixedBelow d z δ) : ¬IncomingPin d z := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rintro ⟨a', P⟩
  rcases lt_or_ge a' r with ar | ra
  · exact (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jz))).not_gt
      (B.below.closed P.low ar P.reach)
  rcases ra.eq_or_lt with rfl | ra
  · exact B.below.no_cofinal P.cofinal
  rcases le_or_gt a' c with ac | ca
  · have S := B.roof.local_seal hreg U B.below.low
    exact (L.lt.trans_le jz).not_ge (S.test.isolates S.low S.reach ra ac P.reach)
  rcases lt_or_ge a' j with aj | ja
  · have Fa : FiniteLayer c a' := (L.all _ aj).resolve_left ca.not_gt
    exact not_step_of_reachCofinal P.cofinal (step_of_finiteLayer_lt Fa ca)
  obtain ⟨z', Kz⟩ := exists_covBy_of_noMaxOrder z
  have zt : z ≤ t := zl.trans B.top.bound
  have T_az : DirectPin a' z z' := P.pin.choose_spec.pull (reach_refl z) P.lt Kz
  have Mot_az : Motion d z' a' z := T_az.motion P.low P.lt
  have z'_δ : z' < δ := U.room zt Kz
  have Md_az : Marked (Response 2 (triple d a' z') (triple d z z') E E) z' d d :=
    QuietObstruction.anchored hreg U le_rfl Mot_az z'_δ zt
  exact P.lt.ne (Hz Mot_az.2 z'_δ Kz.le Md_az (i := 1) (by decide) P.low.le P.lt)

include hreg B U in
/-- No `DirectPin v w_v k_v` with `v < w_v` and `k_v < l_v` (`Reach v l_v`) can exist at any
`v ∈ (j, l]` carrying `FixedBelow` on `[j, v]`: reflecting `{j, v, w_v, k_v}` along `Reach v l_v`
creates an `IncomingPin` inside `(j, v)`, contradicting `no_incomingPin_of_fixedBelow_at`. -/
theorem no_subhorizon_pin_of_fixedBelow (L : LayerEnd c j)
    (jv_lt : j < v) (vl : v ≤ l)
    (Hbelow : ∀ z, j ≤ z → z ≤ v → FixedBelow d z δ)
    {w_v k_v l_v : Ω} (vw : v < w_v) (kl : k_v < l_v)
    (Rvl : Reach v l_v) (Pin : DirectPin v w_v k_v) : False := by
  classical
  have wk : w_v < k_v := Pin.shape.right 0 1 (by decide) le_rfl
  have vl_lt : v < l_v := vw.trans (wk.trans kl)
  let G : Finset Ω := {j, v, w_v, k_v}
  obtain ⟨f, P⟩ := Rvl.respond G (by
    intro z hz
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [jv_lt.trans vl_lt, vl_lt, wk.trans kl, kl])
  have Q : PosCopy v v G f := ⟨P.mono, P.fix, P.bound, P.keep⟩
  have jG : j ∈ G := by simp [G]
  have vG : v ∈ G := by simp [G]
  have wG : w_v ∈ G := by simp [G]
  have kG : k_v ∈ G := by simp [G]
  have j_lt_fv : j < f v := (P.fix j jG jv_lt).symm.trans_lt (P.mono j jG v vG jv_lt)
  have fv_lt_fw : f v < f w_v := P.mono v vG w_v wG vw
  have fw_lt_v : f w_v < v := P.bound w_v wG
  have Pin' : DirectPin (f v) (f w_v) (f k_v) := Pin.map Q vG wG kG
  have dj : d < j := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans L.lt))
  have j_le_fw : j ≤ f w_v := (j_lt_fv.trans fv_lt_fw).le
  have Inc : IncomingPin d (f w_v) := ⟨f v, dj.trans j_lt_fv, fv_lt_fw, _, Pin'⟩
  exact no_incomingPin_of_fixedBelow_at hreg B U L j_le_fw (fw_lt_v.le.trans vl)
    (Hbelow (f w_v) j_le_fw fw_lt_v.le) Inc

include hreg B U Xmax in
/-- Every nonstep, non-cofinal `u ∈ [j, l]` has a nonstep `ReachParent p u` with
`p = r ∨ (j ≤ p ∧ p < u)` (proved via `ReachCofinal.closed`, without any `noC` assumption
on `[j, u)`). -/
theorem reachParent_in_band (L : LayerEnd c j) (ju : j ≤ u) (ul : u ≤ l)
    (noCu : ¬ReachCofinal u u) :
    ∃ p, (p = r ∨ (j ≤ p ∧ p < u)) ∧ ¬Step p ∧ ReachParent p u := by
  have ru : r < u := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le ju))
  have Rru : Reach r u := (show Reach r l from B.top.top.1).lower ru.le ul
  let T : Set Ω := {z | z < u ∧ ∀ w, z < w → w < u → ¬Reach w u}
  have Tne : T.Nonempty := by
    by_contra h
    apply noCu
    intro b' bu
    by_contra! H
    exact h ⟨b', bu, H⟩
  obtain ⟨p, ⟨pu, pgap⟩, pmin⟩ := (@wellFounded_lt Ω _ _).has_min T Tne
  have rp : r ≤ p := by
    by_contra! pr
    exact pgap r pr ru Rru
  have no_mid : ∀ w, r < w → w < u → Reach w u → j ≤ w := by
    intro w rw wu Rwu
    rcases le_or_gt w c with wc | cw
    · have S := B.roof.local_seal hreg U B.below.low
      exact ((L.lt.trans_le ju).not_ge (S.test.isolates S.low S.reach rw wc Rwu)).elim
    rcases lt_or_ge w j with wj | jw
    · have Fw : FiniteLayer c w := (L.all _ wj).resolve_left cw.not_gt
      exact (no_step_of_reach Rwu wu (step_of_finiteLayer_lt Fw cw)).elim
    exact jw
  have Rpu : Reach p u := by
    rcases rp.eq_or_lt with rfl | rp'
    · exact Rru
    by_contra nRpu
    have step_below : ReachCofinal p u := by
      intro b' bp
      have nb : b' ∉ T := fun hb => pmin b' hb bp
      simp only [T, Set.mem_setOf_eq, not_and, not_forall, not_not] at nb
      obtain ⟨w, bw, wu, Rwu⟩ := nb (bp.trans pu)
      have wp : w ≤ p := le_of_not_gt fun pw => pgap w pw wu Rwu
      exact ⟨w, bw, wp.lt_of_ne (fun e => nRpu (e ▸ Rwu)), Rwu⟩
    exact nRpu (step_below.closed hreg (B.below.low.trans rp') pu.le)
  have ploc : p = r ∨ (j ≤ p ∧ p < u) := by
    rcases rp.eq_or_lt with rfl | rp'
    · exact .inl rfl
    exact .inr ⟨no_mid p rp' pu Rpu, pu⟩
  have Np : ¬Step p := by
    rcases ploc with rfl | ⟨_, _⟩
    · exact Xmax.limit
    exact no_step_of_reach Rpu pu
  exact ⟨p, ploc, Np, pu, Rpu, pgap⟩

include hreg B U in
/-- Given `FixedBelow` on `[j, u]` (`j < u ≤ l`), `SpineStop d u` holds unconditionally
(even if `[j, u)` contains earlier cofinal points). -/
theorem spineStop_of_fixedBelow (L : LayerEnd c j) (ju : j < u) (ul : u ≤ l)
    (Hbelow : ∀ z, j ≤ z → z ≤ u → FixedBelow d z δ) :
    SpineStop d u := by
  classical
  obtain ⟨p_base, pc, Q_base⟩ := B.roof.base_pin hreg U
  obtain ⟨b_pin, br, a₁, p₁, w₁, k₁, da₁, _, _, a₁w₁, w₁k₁, k₁b, H_pin, _⟩ := B.pin
  have da : d < a := B.below.low.trans B.roof.above
  have rc : r < c := B.roof.above.trans B.roof.roof_lt
  have cu : c < u := L.lt.trans ju
  have ru : r < u := rc.trans cu
  have w₁b : w₁ < b_pin := w₁k₁.trans k₁b
  have a₁b : a₁ < b_pin := a₁w₁.trans w₁b
  let A : Finset Ω := {d, a, p_base, a₁, w₁, b_pin}
  refine ⟨A, ?_, ?_⟩
  · intro z hz
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [B.below.low.trans ru, B.roof.roof_lt.trans cu, pc.trans_lt cu,
      (a₁b.trans br).trans ru, (w₁b.trans br).trans ru, br.trans ru]
  intro F s b' f Sub PC hv _ R
  by_contra! df
  have dF : d ∈ F := Sub (by simp [A])
  have aF : a ∈ F := Sub (by simp [A])
  have pF : p_base ∈ F := Sub (by simp [A])
  have a₁F : a₁ ∈ F := Sub (by simp [A])
  have w₁F : w₁ ∈ F := Sub (by simp [A])
  have bF : b_pin ∈ F := Sub (by simp [A])
  have C_fd : ReachCofinal (f d) (f d) :=
    (Q_base.map PC dF aF pF).cofinal (PC.mono _ dF _ aF da)
  have r_lt_fd : r < f d :=
    (B.below.source_above ru.le df R).lt_of_ne fun e => B.below.no_cofinal (e.symm ▸ C_fd)
  have c_lt_fd : c < f d := by
    by_contra! fdc
    have S := B.roof.local_seal hreg U B.below.low
    exact cu.not_ge (S.test.isolates S.low S.reach r_lt_fd fdc R)
  have j_le_fd : j ≤ f d := by
    by_contra! fdj
    have Ffd : FiniteLayer c (f d) := (L.all _ fdj).resolve_left c_lt_fd.not_gt
    exact not_step_of_reachCofinal C_fd (step_of_finiteLayer_lt Ffd c_lt_fd)
  have fb_lt_u : f b_pin < u := hv b_pin (by simp [A])
  have fa₁ : f d < f a₁ := PC.mono _ dF _ a₁F da₁
  have fa₁_fw₁ : f a₁ < f w₁ := PC.mono _ a₁F _ w₁F a₁w₁
  have fw₁_fb : f w₁ < f b_pin := PC.mono _ w₁F _ bF w₁b
  have H' : DirectPin (f a₁) (f w₁) (f b_pin) := H_pin.map PC a₁F w₁F bF
  have Mot_d : Motion d (f b_pin) (f a₁) (f w₁) := H'.motion (df.trans fa₁) fa₁_fw₁
  have fb_le_t : f b_pin ≤ t := (fb_lt_u.le.trans ul).trans B.top.bound
  have fb_δ : f b_pin < δ := fb_le_t.trans_lt U.base.bound
  have Md_d : Marked (Response 2 (triple d (f a₁) (f b_pin)) (triple d (f w₁) (f b_pin)) E E)
      (f b_pin) d d :=
    QuietObstruction.anchored hreg U le_rfl Mot_d fb_δ (fw₁_fb.le.trans fb_le_t)
  have j_le_fb : j ≤ f b_pin := j_le_fd.trans (fa₁.trans (fa₁_fw₁.trans fw₁_fb)).le
  exact fa₁_fw₁.ne (Hbelow (f b_pin) j_le_fb fb_lt_u.le Mot_d.2 fb_δ le_rfl Md_d
    (i := 1) (by decide) (df.trans fa₁).le (fa₁_fw₁.trans fw₁_fb))

include hreg B U Xmax in
/-- Assuming no `TerminalCofinalPin` occurs in `(j, l]`, given `FixedBelow` on `[j, u_hi]`
(`u_hi ≤ l`), **every** nonstep `v ∈ [j, u_hi]` (both cofinal and non-cofinal) carries
`RowGuard d v t δ`. -/
theorem rowGuard_of_fixedBelow_no_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ) :
    ∀ v, j ≤ v → v ≤ u_hi → ¬Step v → RowGuard d v t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro jv vu Nv
    by_cases Cv : ReachCofinal v v
    · have jv_lt : j < v := jv.lt_of_ne fun e => layerEnd_not_cofinal L (e ▸ Cv)
      have vl : v ≤ l := vu.trans ul
      have rv : r < v := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jv_lt))
      have dv : d < v := B.below.low.trans rv
      have vt : v ≤ t := vl.trans B.top.bound
      have Hbelow_v : ∀ z, j ≤ z → z ≤ v → FixedBelow d z δ :=
        fun z jz zv => Hbelow z jz (zv.trans vu)
      have GT_v : GuardTail d v t δ := by
        refine ⟨dv, vt, fun z zv => ?_⟩
        obtain ⟨b, mzb, bv, Rbv⟩ := Cv (max j z) (max_lt jv_lt zv)
        have jb : j ≤ b := ((le_max_left j z).trans_lt mzb).le
        have zb : z < b := (le_max_right j z).trans_lt mzb
        have Nb : ¬Step b := no_step_of_reach Rbv bv
        exact ⟨b, zb, bv, Rbv, ih b bv jb (bv.le.trans vu) Nb⟩
      have Spine_v : SpineStop d v :=
        spineStop_of_fixedBelow hreg B U L jv_lt vl Hbelow_v
      have NoPin_v : ¬IncomingPin d v :=
        no_incomingPin_of_fixedBelow_at hreg B U L jv vl (Hbelow v jv vu)
      obtain ⟨a_s, l_v, H_s, _⟩ := Cv.shared U dv vt
      have R_v_lv : Reach v l_v := H_s.closed hreg Cv
      have lv_top : IsGreatest {z | Reach v z} l_v :=
        ⟨R_v_lv, fun _ Rvz => H_s.top.2 (reach_trans H_s.to_limit Rvz)⟩
      have R_r_v : Reach r v := (show Reach r l from B.top.top.1).lower rv.le vl
      have lv_le_l : l_v ≤ l := B.top.top.2 (reach_trans R_r_v R_v_lv)
      have hrow_ne : ∀ ⦃n' i' : ℕ⦄ ⦃x' y' : ℕ → Ω⦄,
          E n' x' y' → y' n' < δ → y' n' ≠ l_v → i' < n' → v ≤ y' i' → y' i' ≤ t →
          Reach v (y' i') → Marked (Response n' x' y' E E) (y' n') d d →
            Marked (Response n' x' y' E E) (y' n') v v ∧
            ∀ m' ≤ n', x' m' ≤ v → x' m' = y' m' := by
        intro n' i' x' y' e' V' yn_ne s' v_yi' yi'_t Rvy' Md'
        rcases GT_v.dichotomy hreg U Spine_v e' V' s' v_yi' yi'_t Rvy' Md' with Mv | ⟨Kyn', Mot'⟩
        · refine ⟨Mv, fun m' hm' x_le => ?_⟩
          rcases x_le.lt_or_eq with xlt | xeq
          · exact GT_v.before e' V' s' v_yi' yi'_t Rvy' Md' hm' xlt
          · exact marked_finite e' Mv hm' (xeq.symm ▸ FiniteLayer.base v)
        · exfalso
          have Pin' : DirectPin v (y' i') (y' n') :=
            guardTail_pin_unconditional hreg U GT_v Mot' Kyn' yi'_t Rvy'
          have yi'_lt_lv : y' i' < l_v :=
            guardTail_taller_unconditional hreg U GT_v Pin' Mot'.1 lv_top
          have yn'_lt_lv : y' n' < l_v :=
            (le_of_not_gt (Kyn'.2 yi'_lt_lv)).lt_of_ne yn_ne
          exact no_subhorizon_pin_of_fixedBelow hreg B U L jv_lt vl Hbelow_v
            Mot'.1 yn'_lt_lv R_v_lv Pin'
      intro n x y i e V s v_yi yi_t Rvy Md
      by_cases h_ne : y n ≠ l_v
      · exact hrow_ne e V h_ne s v_yi yi_t Rvy Md
      · push Not at h_ne
        rcases GT_v.dichotomy hreg U Spine_v e V s v_yi yi_t Rvy Md with Mv | ⟨Kyn, Mot⟩
        · refine ⟨Mv, fun m hm x_le => ?_⟩
          rcases x_le.lt_or_eq with xlt | xeq
          · exact GT_v.before e V s v_yi yi_t Rvy Md hm xlt
          · exact marked_finite e Mv hm (xeq.symm ▸ FiniteLayer.base v)
        · exfalso
          have Kwl : y i ⋖ l_v := h_ne ▸ Kyn
          have Mot_l : Motion d l_v v (y i) := h_ne ▸ Mot
          have Pin_l : DirectPin v (y i) l_v :=
            guardTail_pin_unconditional hreg U GT_v Mot_l Kwl yi_t Rvy
          have P_v_yi : ReachParent v (y i) := by
            refine ⟨Mot.1, Rvy, fun z vz zyi Rz => ?_⟩
            obtain ⟨z_next, Kz⟩ := exists_covBy_of_noMaxOrder z
            have zn_lt_lv : z_next < l_v := (le_of_not_gt (Kz.2 zyi)).trans_lt Kwl.lt
            have Pin_z : DirectPin v z z_next := Pin_l.pull Rz vz Kz
            exact no_subhorizon_pin_of_fixedBelow hreg B U L jv_lt vl Hbelow_v
              vz zn_lt_lv R_v_lv Pin_z
          have closed_mid : ∀ ⦃z y'⦄, v < z → z < y i → Reach z y' → y' < y i := by
            intro z y' vz zyi Rzy'
            by_contra! yi_le
            exact P_v_yi.gap z vz zyi (Rzy'.lower zyi.le yi_le)
          exact NoTerm ⟨v, y i, l_v, jv_lt, Mot.1, Kwl, lv_le_l, Cv, lv_top, Hbelow_v,
            Spine_v, NoPin_v, GT_v, Mot_l, Pin_l, P_v_yi, closed_mid, hrow_ne⟩
    · obtain ⟨p, ploc, Np, Ppv⟩ := reachParent_in_band hreg B U Xmax L jv (vu.trans ul) Cv
      have Rp : RowGuard d p t δ := by
        rcases ploc with rfl | ⟨jp, pv⟩
        · exact B.guard hreg
        · exact ih p pv jp (pv.le.trans vu) Np
      have dp : d ≤ p := by
        rcases ploc with rfl | ⟨jp, _⟩
        · exact B.below.low.le
        · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
      exact (Hbelow v jv vu).row Ppv Rp dp

include hreg B U Xmax in
/-- Assuming no `TerminalCofinalPin` occurs in `(j, l]`, under `FixedBelow` on `[j, u_hi]`
(`u_hi ≤ l`), every `v ∈ [j, u_hi]` satisfies `SourceRowsBefore (o) d v t δ`. -/
theorem sourceRowsBefore_of_fixedBelow_no_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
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
  have zu : z ≤ u_hi := zv.le.trans vu
  have Rwz : RowGuard d z t δ :=
    rowGuard_of_fixedBelow_no_terminal hreg B U Xmax L ul NoTerm Hbelow z jz zu Nz
  exact sourceRow_of_rowGuard hreg Rwz
    (no_incomingPin_of_fixedBelow_at hreg B U L jz (zu.trans ul) (Hbelow z jz zu))

include hreg B U Xmax in
/-- Assuming no `TerminalCofinalPin` occurs in `(j, l]`, every nonstep, non-cofinal
`w_lim ∈ [j, u_hi]` failing to reach `y_hi ∈ (w_lim, l]` admits a nested
`SourceGeometry (o) d p w_lim t δ l_w` with `p = r ∨ (j ≤ p ∧ p < w_lim)`, `¬Step p`,
and `w_lim < l_w < y_hi`. -/
theorem sourceGeometry_of_unreached_no_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    {w_lim : Ω} (jw : j ≤ w_lim) (wu : w_lim ≤ u_hi) (Nw : ¬Step w_lim)
    (noCw : ¬ReachCofinal w_lim w_lim)
    (wy : w_lim < y_hi) (yl : y_hi ≤ l) (nR : ¬Reach w_lim y_hi) :
    ∃ p l_w, (p = r ∨ (j ≤ p ∧ p < w_lim)) ∧ ¬Step p ∧
      w_lim < l_w ∧ l_w < y_hi ∧ SourceGeometry (o) d p w_lim t δ l_w := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have wl : w_lim ≤ l := wu.trans ul
  have Hw : FixedBelow d w_lim δ := Hbelow w_lim jw wu
  have Rw : RowGuard d w_lim t δ :=
    rowGuard_of_fixedBelow_no_terminal hreg B U Xmax L ul NoTerm Hbelow w_lim jw wu Nw
  obtain ⟨p, ploc, Np, Ppw⟩ := reachParent_in_band hreg B U Xmax L jw wl noCw
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  have dw : d < w_lim :=
    B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jw)))
  have wt : w_lim ≤ t := wl.trans B.top.bound
  have Flat_w : FlatRoof p w_lim := flatRoof_of_le (Hw.flat hreg U wt Nw) dp
  have SR_w : SourceRow (o) d w_lim t δ :=
    sourceRow_of_rowGuard hreg Rw (no_incomingPin_of_fixedBelow_at hreg B U L jw wl Hw)
  obtain ⟨w', Kw⟩ := exists_covBy_of_noMaxOrder w_lim
  have Rww' : Reach w_lim w' := Hw.further hreg U dw wt Nw Kw
  let Bad : Set Ω := {v' | w_lim < v' ∧ ¬Reach w_lim v'}
  obtain ⟨m_bad, ⟨wmb, nRmb⟩, mb_min⟩ := (@wellFounded_lt Ω _ _).has_min Bad ⟨y_hi, wy, nR⟩
  have mb_le : m_bad ≤ y_hi := le_of_not_gt fun h => mb_min y_hi ⟨wy, nR⟩ h
  have reach_below : ∀ z, w_lim ≤ z → z < m_bad → Reach w_lim z := by
    intro z wz zmb
    rcases wz.eq_or_lt with rfl | wz'
    · exact reach_refl w_lim
    by_contra nRz
    exact mb_min z ⟨wz', nRz⟩ zmb
  have step_mb : Step m_bad := by
    by_contra nS
    apply nRmb
    refine reach_right_limit wmb ?_ reach_below
    intro z zmb
    obtain ⟨z', Kz⟩ := exists_covBy_of_noMaxOrder z
    have z'le : z' ≤ m_bad := le_of_not_gt (Kz.2 zmb)
    exact ⟨z', Kz.lt, z'le.lt_of_ne fun e => nS ⟨z, e ▸ Kz⟩⟩
  obtain ⟨l_w, Klw⟩ := step_mb
  have w'_lt_mb : w' < m_bad := by
    by_contra! h
    exact nRmb (Rww'.lower wmb.le h)
  have w_lt_lw : w_lim < l_w := Kw.lt.trans_le (Klw.le_of_lt w'_lt_mb)
  have lw_lt_y : l_w < y_hi := Klw.lt.trans_le mb_le
  have Rwlw : Reach w_lim l_w := reach_below l_w w_lt_lw.le Klw.lt
  have greatest : IsGreatest {v' | Reach w_lim v'} l_w := by
    refine ⟨Rwlw, fun v' Rv' => ?_⟩
    by_contra! lwv
    exact nRmb ((show Reach w_lim v' from Rv').lower wmb.le (le_of_not_gt (Klw.2 lwv)))
  have lw_t : l_w ≤ t := (lw_lt_y.le.trans yl).trans B.top.bound
  exact ⟨p, l_w, ploc, Np, w_lt_lw, lw_lt_y,
    ⟨Ppw, Nw, SR_w, Flat_w, w_lt_lw, greatest, lw_t⟩⟩

include hreg B U Xmax in
theorem no_age_to_child_no_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    {b' : Ω} (ploc : p = r ∨ (j ≤ p ∧ p < v))
    (jv : j ≤ v) (vu : v ≤ u_hi) (Ppv : ReachParent p v)
    (bv : b' < v) (H : Age p b' v) : False := by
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
  · have a'u : a' ≤ u_hi := a'v.le.trans vu
    have Ha' : FixedBelow d a' δ := Hbelow a' ja' a'u
    have nRa'v : ¬Reach a' v := Ppv.gap a' pa' a'v
    have vl : v ≤ l := vu.trans ul
    obtain ⟨_, l_a, _, _, a'_lt_la, la_lt_v, SGa⟩ :=
      sourceGeometry_of_unreached_no_terminal hreg B U Xmax L ul NoTerm Hbelow ja' a'u Na'
        Pa'.no_cofinal a'v vl nRa'v
    have Flat_a' : FlatRoof p a' :=
      flatRoof_of_le (Ha'.flat hreg U ((a'v.le.trans vl).trans B.top.bound) Na') dp
    have SGa' : SourceGeometry (o) d p a' t δ l_a :=
      ⟨Pa', Na', SGa.row, Flat_a', a'_lt_la, SGa.top, SGa.bound⟩
    have SBa' : SourceRowsBefore (o) d a' t δ :=
      sourceRowsBefore_of_fixedBelow_no_terminal hreg B U Xmax L ul NoTerm Hbelow ja' a'u
    exact skip_parent_child_no_age_le hreg U dp SGa' (SGa.bound.trans_lt U.base.bound) SBa'
      Lev la_lt_v R

include hreg B U Xmax in
theorem blockThrough_of_unreached_parent_child_no_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    {l_v : Ω} (jv : j ≤ v) (vu : v ≤ u_hi) (Nv : ¬Step v)
    (ploc : p = r ∨ (j ≤ p ∧ p < v)) (Rp : RowGuard d p t δ)
    (SG : SourceGeometry (o) d p v t δ l_v) :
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
      (no_age_to_child_no_terminal hreg B U Xmax L ul NoTerm Hbelow ploc jv vu SG.parent sv)
  have SBv : SourceRowsBefore (o) d v t δ :=
    sourceRowsBefore_of_fixedBelow_no_terminal hreg B U Xmax L ul NoTerm Hbelow jv vu
  have NoAge : ∀ z, l_v < z → ¬Age p v z := fun z lv_z Hage =>
    skip_parent_child_no_age_le hreg U dp SG (SG.bound.trans_lt U.base.bound) SBv Lev lv_z Hage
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

include hreg B U in
/-- Given `FixedBelow` on `[j, u]` (`j ≤ u ≤ l`), any marked row below `δ` moving `x i = u` upward
satisfies `y i ≤ l` and `FixThrough d n x y` (with no `¬ReachCofinal` assumption on `[j, u]`). -/
theorem fixThrough_and_horizon_of_jump_row (L : LayerEnd c j)
    (ju : j ≤ u) (ul : u ≤ l)
    (Hbelow : ∀ z, j ≤ z → z ≤ u → FixedBelow d z δ)
    (e : E n x y) (V : y n < δ) (un : u < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (s : i < n) (xiu : x i = u) (m : x i < y i) :
    y i ≤ l ∧ FixThrough d n x y := by
  classical
  have rc : r < c := B.roof.above.trans B.roof.roof_lt
  have cu : c < u := L.lt.trans_le ju
  have ru : r < u := rc.trans cu
  have du : d < u := B.below.low.trans ru
  have dx : d < x i := xiu ▸ du
  have uy : u < y i := xiu ▸ m
  have yyn : y i < y n := e.shape.right _ _ s le_rfl
  have Yt : y i ≤ t := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans dx.le)
    ((xiu.le.trans ul).trans B.top.bound)
  have Z : FixThrough d n x y := by
    by_contra N
    obtain ⟨p_base, pc, Q_base⟩ := B.roof.base_pin hreg U
    obtain ⟨b_pin, br, a₁, p₁, w₁, k₁, da₁, _, _, a₁w₁, w₁k₁, k₁b, H_pin, _⟩ := B.pin
    have da : d < a := B.below.low.trans B.roof.above
    have w₁b : w₁ < b_pin := w₁k₁.trans k₁b
    have a₁b : a₁ < b_pin := a₁w₁.trans w₁b
    let F : Finset Ω := {d, a, p_base, a₁, w₁, b_pin, y i}
    obtain ⟨f, _, PC, df, _, R_fd_x, fyi⟩ :=
      rising_replies hreg U e V s (dx.trans m) Yt Md N F (by
        intro z hz
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [du.trans un, (B.roof.roof_lt.trans cu).trans un, (pc.trans_lt cu).trans un,
          ((a₁b.trans br).trans ru).trans un, ((w₁b.trans br).trans ru).trans un,
          (br.trans ru).trans un, yyn])
    have dF : d ∈ F := by simp [F]
    have aF : a ∈ F := by simp [F]
    have pF : p_base ∈ F := by simp [F]
    have a₁F : a₁ ∈ F := by simp [F]
    have w₁F : w₁ ∈ F := by simp [F]
    have bF : b_pin ∈ F := by simp [F]
    have yiF : y i ∈ F := by simp [F]
    have R_fd_u : Reach (f d) u := xiu ▸ R_fd_x
    have C_fd : ReachCofinal (f d) (f d) :=
      (Q_base.map PC dF aF pF).cofinal (PC.mono _ dF _ aF da)
    have r_lt_fd : r < f d :=
      (B.below.source_above ru.le df R_fd_u).lt_of_ne fun e' => B.below.no_cofinal (e'.symm ▸ C_fd)
    have c_lt_fd : c < f d := by
      by_contra! fdc
      have S := B.roof.local_seal hreg U B.below.low
      exact cu.not_ge (S.test.isolates S.low S.reach r_lt_fd fdc R_fd_u)
    have j_le_fd : j ≤ f d := by
      by_contra! fdj
      have Ffd : FiniteLayer c (f d) := (L.all _ fdj).resolve_left c_lt_fd.not_gt
      exact not_step_of_reachCofinal C_fd (step_of_finiteLayer_lt Ffd c_lt_fd)
    have fb_lt_u : f b_pin < u :=
      (PC.mono _ bF _ yiF ((br.trans ru).trans uy)).trans_eq (fyi.trans xiu)
    have fa₁ : f d < f a₁ := PC.mono _ dF _ a₁F da₁
    have fa₁_fw₁ : f a₁ < f w₁ := PC.mono _ a₁F _ w₁F a₁w₁
    have fw₁_fb : f w₁ < f b_pin := PC.mono _ w₁F _ bF w₁b
    have H' : DirectPin (f a₁) (f w₁) (f b_pin) := H_pin.map PC a₁F w₁F bF
    have Mot_d : Motion d (f b_pin) (f a₁) (f w₁) := H'.motion (df.trans fa₁) fa₁_fw₁
    have fb_le_t : f b_pin ≤ t := (fb_lt_u.le.trans ul).trans B.top.bound
    have fb_δ : f b_pin < δ := fb_le_t.trans_lt U.base.bound
    have Md_d : Marked (Response 2 (triple d (f a₁) (f b_pin)) (triple d (f w₁) (f b_pin)) E E)
        (f b_pin) d d :=
      QuietObstruction.anchored hreg U le_rfl Mot_d fb_δ (fw₁_fb.le.trans fb_le_t)
    have j_le_fb : j ≤ f b_pin := j_le_fd.trans (fa₁.trans (fa₁_fw₁.trans fw₁_fb)).le
    exact fa₁_fw₁.ne (Hbelow (f b_pin) j_le_fb fb_lt_u.le Mot_d.2 fb_δ le_rfl Md_d
      (i := 1) (by decide) (df.trans fa₁).le (fa₁_fw₁.trans fw₁_fb))
  have yl : y i ≤ l :=
    (B.level hreg U).blocks (age_motion (Z.relative_motion e s dx m)) (xiu.le.trans ul)
  exact ⟨yl, Z⟩

include hreg B U Xmax in
/-- Unified `BlockThrough` descent across arbitrarily many cofinal and non-cofinal ancestors. -/
theorem descent_blockThrough_across_cofinals (L : LayerEnd c j)
    (ul : u ≤ l)
    (NoTerm : ¬∃ v w_v l_v, TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u → FixedBelow d z δ)
    {w₀ : Ω} (jw₀ : j ≤ w₀) (w₀u : w₀ ≤ u) (Nw₀ : ¬Step w₀) (Fw₀u : FiniteLayer w₀ u)
    (uy : u < y_hi) (yl : y_hi ≤ l) :
    ∀ v', j ≤ v' → v' ≤ w₀ → ¬Step v' → Reach v' w₀ → ¬Reach v' y_hi →
      ∀ z_blk l_tail, u ≤ z_blk → z_blk < y_hi → l_tail < y_hi →
        BlockThrough d v' z_blk l_tail →
        ∃ p_anc z_fin l_cut,
          (p_anc = r ∨ (j ≤ p_anc ∧ p_anc ≤ w₀)) ∧
          RowGuard d p_anc t δ ∧ Reach p_anc y_hi ∧
          u ≤ z_fin ∧ z_fin < y_hi ∧ l_cut < y_hi ∧
          BlockThrough d p_anc z_fin l_cut := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v'
  induction v' using WellFoundedLT.induction with
  | ind v' ih =>
    intro jv' v'w₀ Nv' Rv'w₀ nRv' z_blk l_tail uz_blk zblk_y ltail_y T_tail
    have v'u : v' ≤ u := v'w₀.trans w₀u
    by_cases Cv' : ReachCofinal v' v'
    · have jv'_lt : j < v' := jv'.lt_of_ne fun e => layerEnd_not_cofinal L (e ▸ Cv')
      have dv' : d < v' :=
        B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jv'_lt)))
      have v't : v' ≤ t := (v'u.trans ul).trans B.top.bound
      obtain ⟨a_s, l_v', H_s, lv'_le_t⟩ := Cv'.shared U dv' v't
      have R_v'_lv' : Reach v' l_v' := H_s.closed hreg Cv'
      have lv'_top : IsGreatest {z | Reach v' z} l_v' :=
        ⟨R_v'_lv', fun _ R => H_s.top.2 (reach_trans H_s.to_limit R)⟩
      have lv'_lt_y : l_v' < y_hi := by
        by_contra! y_le_lv'
        exact nRv' (R_v'_lv'.lower (v'u.trans_lt uy).le y_le_lv')
      obtain ⟨w₀', Kw₀'⟩ := exists_covBy_of_noMaxOrder w₀
      have dw₀ : d < w₀ :=
        B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jw₀)))
      have Rw₀w₀' : Reach w₀ w₀' :=
        (Hbelow w₀ jw₀ w₀u).further hreg U dw₀ ((w₀u.trans ul).trans B.top.bound) Nw₀ Kw₀'
      have w₀_lt_lv' : w₀ < l_v' :=
        Kw₀'.lt.trans_le (lv'_top.2 (reach_trans Rv'w₀ Rw₀w₀'))
      obtain ⟨b, m_lt_b, bv', Rbv'⟩ := Cv' (max a_s j) (max_lt H_s.below jv'_lt)
      have a_le_b : a_s ≤ b := ((le_max_left a_s j).trans_lt m_lt_b).le
      have jb : j < b := (le_max_right a_s j).trans_lt m_lt_b
      have Nb : ¬Step b := no_step_of_reach Rbv' bv'
      have Rb : RowGuard d b t δ :=
        rowGuard_of_fixedBelow_no_terminal hreg B U Xmax L ul NoTerm Hbelow b jb.le
          (bv'.le.trans v'u) Nb
      have R'_b : IsGreatest {z | Reach b z} l_v' :=
        ⟨H_s.common b (H_s.above.trans_le a_le_b) bv' Rbv', fun _ Q => H_s.sub a_le_b bv'.le Q⟩
      have nRby : ¬Reach b y_hi := fun Rby => lv'_lt_y.not_ge (R'_b.2 Rby)
      have db : d < b :=
        B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
      have hk_b : ∃ k_b, (b = k_b ∨ b ⋖ k_b) ∧ k_b ≤ l_v' ∧ ¬AnyMotion (o) d k_b := by
        by_cases Mb : AnyMotion (o) d b
        · obtain ⟨k_b, Kb⟩ := exists_covBy_of_noMaxOrder b
          have kbv' : k_b ≤ v' := le_of_not_gt (Kb.2 bv')
          exact ⟨k_b, .inr Kb, kbv'.trans (v'w₀.trans w₀_lt_lv'.le),
            QuietObstruction.safe_succ hreg U Mb Kb (kbv'.trans v't)⟩
        · exact ⟨b, .inl rfl, (bv'.le.trans (v'w₀.trans w₀_lt_lv'.le)), Mb⟩
      obtain ⟨k_b, Lkb, kb_le_lv', Nkb⟩ := hk_b
      have bk : b ≤ k_b := Lkb.elim le_of_eq CovBy.le
      have D_b : RootGuard (o) d b k_b l_v' :=
        Rb.restrict db.le R'_b.1 (lv'_le_t.trans_lt U.base.bound) lv'_le_t Lkb Nkb
      have T_b_lv' : BlockThrough d b l_v' l_v' :=
        (D_b.last_test hreg U lv'_le_t kb_le_lv' R'_b).block (db.le.trans bk)
      rcases le_or_gt u l_v' with u_le_lv' | lv'_lt_u
      · exact ih b bv' jb.le (bv'.le.trans v'w₀) Nb (reach_trans Rbv' Rv'w₀) nRby
          l_v' l_v' u_le_lv' lv'_lt_y lv'_lt_y T_b_lv'
      · have F_lv'_u : FiniteLayer l_v' u := finiteLayer_from_mid Fw₀u w₀_lt_lv'.le lv'_lt_u.le
        have T_b_u : BlockThrough d b u u := (T_b_lv'.enlarge F_lv'_u.le).finite F_lv'_u le_rfl
        exact ih b bv' jb.le (bv'.le.trans v'w₀) Nb (reach_trans Rbv' Rv'w₀) nRby
          u u le_rfl uy uy T_b_u
    · obtain ⟨p, l_1, ploc, Np, _, l1_lt_y, SG⟩ :=
        sourceGeometry_of_unreached_no_terminal hreg B U Xmax L ul NoTerm Hbelow jv' v'u Nv' Cv'
          (v'u.trans_lt uy) yl nRv'
      have Rp : RowGuard d p t δ := by
        rcases ploc with rfl | ⟨jp, pv'⟩
        · exact B.guard hreg
        · exact rowGuard_of_fixedBelow_no_terminal hreg B U Xmax L ul NoTerm Hbelow p jp
            (pv'.le.trans v'u) Np
      have T_pv' : BlockThrough d p v' l_1 :=
        blockThrough_of_unreached_parent_child_no_terminal hreg B U Xmax L ul NoTerm Hbelow
          jv' v'u Nv' ploc Rp SG
      have T_new : BlockThrough d p z_blk (max l_tail l_1) :=
        (T_tail.enlarge (le_max_left l_tail l_1)).compose (T_pv'.enlarge (le_max_right l_tail l_1))
      by_cases Rpy : Reach p y_hi
      · have ploc_w₀ : p = r ∨ (j ≤ p ∧ p ≤ w₀) :=
          ploc.imp_right fun ⟨jp, pv'⟩ => ⟨jp, pv'.le.trans v'w₀⟩
        exact ⟨p, z_blk, max l_tail l_1, ploc_w₀, Rp, Rpy, uz_blk, zblk_y,
          max_lt ltail_y l1_lt_y, T_new⟩
      · rcases ploc with hp_eq | ⟨jp, pv'⟩
        · rw [hp_eq] at Rpy
          have ry : r < y_hi :=
            (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jv'))).trans (v'u.trans_lt uy)
          exact (Rpy ((show Reach r l from B.top.top.1).lower ry.le yl)).elim
        · exact ih p pv' jp (pv'.le.trans v'w₀) Np (reach_trans SG.parent.reach Rv'w₀) Rpy
            z_blk (max l_tail l_1) uz_blk zblk_y (max_lt ltail_y l1_lt_y) T_new

include hreg B U Xmax in
theorem no_jump_row_of_fixedBelow_no_terminal (L : LayerEnd c j)
    (ju : j ≤ u) (ul : u ≤ l)
    (NoTerm : ¬∃ v w_v l_v, TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u → FixedBelow d z δ)
    (e : E n x y) (V : y n < δ) (un : u < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (s : i < n) (xiu : x i = u) (m : x i < y i) : False := by
  classical
  obtain ⟨yl, Z⟩ := fixThrough_and_horizon_of_jump_row hreg B U L ju ul Hbelow e V un Md s xiu m
  obtain ⟨w₀, w₀u, Nw₀, Fw₀u⟩ := exists_nonstep_base_of_finiteLayer u
  have jw₀ : j ≤ w₀ := by
    by_contra! w₀j
    exact layerEnd_not_step hreg L
      (step_of_finiteLayer_lt (finiteLayer_of_le Fw₀u w₀j.le ju) w₀j)
  have Rw₀ : RowGuard d w₀ t δ :=
    rowGuard_of_fixedBelow_no_terminal hreg B U Xmax L ul NoTerm Hbelow w₀ jw₀ w₀u Nw₀
  have uy : u < y i := xiu ▸ m
  have w₀y : w₀ < y i := w₀u.trans_lt uy
  have nRw₀ : ¬Reach w₀ (y i) := by
    intro Rwy
    have Mw₀ := (Rw₀ e V s w₀y.le (yl.trans B.top.bound) Rwy Md).1
    exact m.ne (marked_finite e Mw₀ s.le (xiu.symm ▸ Fw₀u))
  have T_init : BlockThrough d w₀ u u :=
    ((blockThrough_refl d w₀).enlarge Fw₀u.le).finite Fw₀u le_rfl
  obtain ⟨p_anc, z_fin, l_cut, ploc, Rp, Rpy, uz_fin, zfin_y, lcut_y, T_blk⟩ :=
    descent_blockThrough_across_cofinals hreg B U Xmax L ul NoTerm Hbelow jw₀ w₀u Nw₀ Fw₀u uy yl
      w₀ jw₀ le_rfl Nw₀ (reach_refl w₀) nRw₀ u u le_rfl uy uy T_init
  have p_le_w₀ : p_anc ≤ w₀ := by
    rcases ploc with rfl | ⟨_, pw₀⟩
    · exact (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jw₀))).le
    · exact pw₀
  have Mp : Marked (Response n x y E E) (y n) p_anc p_anc :=
    (Rp e V s (p_le_w₀.trans w₀y.le) (yl.trans B.top.bound) Rpy Md).1
  obtain ⟨A, LA, WA⟩ := T_blk
  obtain ⟨P, LP, WP⟩ := Mp
  have du : d < u :=
    B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le ju)))
  have yyn : y i < y n := e.shape.right _ _ s le_rfl
  let G : Finset Ω := {d, p_anc, z_fin, y i} ∪ (A ∪ P)
  obtain ⟨f, Resp, X⟩ := Z G (by
    intro z hz
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | hz | hz
    exacts [du.trans un, (p_le_w₀.trans w₀u).trans_lt un, zfin_y.trans yyn, yyn,
      (LA z hz).trans_lt (lcut_y.trans yyn), LP z hz])
  have fd : f d = d := X d (by simp [G]) le_rfl
  have PC : PosCopy (x n) d G f := ⟨Resp.mono, fun _ hz g => X _ hz g.le, Resp.bound, Resp.keep⟩
  have fp : p_anc ≤ f p_anc := WP _ _ Resp (fun _ hz => by simp [G, hz])
  have fz : z_fin ≤ f z_fin := WA G (fun _ hz => by simp [G, hz]) _ _ PC fd fp
  have yG : y i ∈ G := by simp [G]
  exact (uz_fin.trans fz).not_gt
    ((Resp.mono _ (by simp [G]) _ yG zfin_y).trans_eq ((Resp.pin _ s.le yG).trans xiu))

include hreg B U Xmax in
theorem fixedBelow_all_to_horizon_succ_no_terminal (L : LayerEnd c j) (Fj : FixedBelow d j δ)
    (NoTerm : ¬∃ v w_v l_v, TerminalCofinalPin d j l t δ v w_v l_v)
    {l_next : Ω} (Kl : l ⋖ l_next) :
    ∀ v, j ≤ v → v ≤ l_next → FixedBelow d v δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro jv v_le
    rcases jv.eq_or_lt with rfl | jv'
    · exact Fj
    by_cases hs : Step v
    · obtain ⟨u, Ku⟩ := hs
      have ju : j ≤ u := Ku.le_of_lt jv'
      have ul : u ≤ l := Kl.le_of_lt (Ku.lt.trans_le v_le)
      have Hbelow : ∀ z, j ≤ z → z ≤ u → FixedBelow d z δ :=
        fun z jz zu => ih z (zu.trans_lt Ku.lt) jz ((zu.trans_lt Ku.lt).le.trans v_le)
      intro n i x y e V vyn Md s dx xv
      have xle : x i ≤ u := Ku.le_of_lt xv
      rcases xle.lt_or_eq with xlt | xiu
      · exact Hbelow u ju le_rfl e V (Ku.lt.le.trans vyn) Md s dx xlt
      refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
      exact no_jump_row_of_fixedBelow_no_terminal hreg B U Xmax L ju ul NoTerm Hbelow
        e V (Ku.lt.trans_le vyn) Md s xiu m
    · intro n i x y e V vyn Md s dx xv
      rcases lt_or_ge (x i) j with xj | jx
      · exact Fj e V (jv'.le.trans vyn) Md s dx xj
      obtain ⟨z, Kz⟩ := exists_covBy_of_noMaxOrder (x i)
      have zv : z < v := (le_of_not_gt (Kz.2 xv)).lt_of_ne fun eq => hs ⟨x i, eq ▸ Kz⟩
      exact ih z zv (jx.trans Kz.le) (zv.le.trans v_le) e V (zv.le.trans vyn) Md s dx Kz.lt

include hreg B U J Xmax in
/-- Having `FixedBelow d v δ` for all `v ∈ [j, l_next]` (`l ⋖ l_next`) yields
`ImmediateBetween (o) d j l`, `CofinalCover (o) d l_next`, and `ProtectedThroughAct (o) d l t δ`,
contradicting `MaxCofinalCover (o) d r t δ`. -/
theorem not_fixedBelow_all_horizon_succ (L : LayerEnd c j) (jl : j ≤ l)
    {l_next : Ω} (Kl : l ⋖ l_next)
    (H_all : ∀ v, j ≤ v → v ≤ l_next → FixedBelow d v δ) : False := by
  classical
  have Imm_l : ImmediateBetween (o) d j l := by
    intro p' w' l' jp' Mp' _ Mot_o l'_lt_l
    have dp' : d < p' := Mp'.choose_spec.1
    have jl' : j ≤ l' := jp'.trans (Mot_o.1.trans Mot_o.hi).le
    have l'_le_t : l' ≤ t := l'_lt_l.le.trans B.top.bound
    have l'_δ : l' < δ := l'_le_t.trans_lt U.base.bound
    have w'_le_t : w' ≤ t := Mot_o.hi.le.trans l'_le_t
    by_cases Md : Marked (Response 2 (triple (o) p' l') (triple (o) w' l') E E) l' d d
    · exact (Mot_o.1.ne (H_all l' jl' (l'_lt_l.le.trans Kl.le) Mot_o.2 l'_δ le_rfl Md
        (i := 1) (by decide) dp'.le (Mot_o.1.trans Mot_o.hi))).elim
    · exact U.immediate hreg
        (QuietObstruction.exceptional hreg U Mot_o.2 l'_δ (by decide : 1 < 2)
          (dp'.trans Mot_o.1).le w'_le_t Md).motion
  have Cov_j : CofinalCover (o) d j :=
    cofinalCover_of_noCofinal_below hreg B U L (fun _ jz zj => (jz.not_gt zj).elim)
  have Cov : CofinalCover (o) d l_next := by
    intro u' du' u'_lt Cu'
    rcases lt_or_ge u' j with u'j | ju'
    · exact Cov_j u' du' u'j Cu'
    · have u'l : u' ≤ l := Kl.le_of_lt u'_lt
      have ru' : r < u' := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le ju'))
      have R_r_u' : Reach r u' := (show Reach r l from B.top.top.1).lower ru'.le u'l
      exact ⟨j, l, ju', Imm_l, fun _ Ru'y => B.top.top.2 (reach_trans R_r_u' Ru'y)⟩
  have dl : d < l := B.below.low.trans B.top.longer
  obtain ⟨b_pin, br, Pin⟩ := B.pin
  have Rdl : Reach d l := (U.limit.reach hreg U.lt.le).2.lower dl.le B.top.bound
  have Act : ActiveLevel (o) d l :=
    Cov.active hreg Pin (br.trans B.top.longer) Rdl Kl.le
      (B.below.test_last hreg U B.top B.noAge B.active)
  have Hl_next : FixedBelow d l_next δ := H_all l_next (jl.trans Kl.le) le_rfl
  have lt_t : l < t := by
    refine B.top.bound.lt_of_ne fun EqTop => ?_
    obtain ⟨n, x, y, i, e, Ht, V, s, G, m, Y⟩ := QuietObstruction.high_witness U
    have W : t < y n := Ht.trans_le (e.shape.le _ le_rfl)
    have Z := (U.minimal.local_lower hreg U.base e Ht V s (U.limit.1.trans G) m Y).1
    have Md : Marked (Response n x y E E) (y n) d d := by
      by_contra N
      exact (U.immediate hreg (QuietObstruction.exceptional hreg U e V s
        (G.trans m).le Y N).motion).2 Z W
    have l'yn : l_next ≤ y n := le_of_not_gt (Kl.2 (EqTop.symm ▸ W))
    have xl' : x i < l_next := ((m.le.trans Y).trans_eq EqTop.symm).trans_lt Kl.lt
    exact m.ne (Hl_next e V l'yn Md s G.le xl')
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
    · obtain ⟨p_base, pc, Q_base⟩ := B.roof.base_pin hreg U
      obtain ⟨a₁, _, w₁, k₁, da₁, _, _, a₁w₁, w₁k₁, k₁b, H_pin, L_pin⟩ := Pin
      have da : d < a := B.below.low.trans B.roof.above
      have rc : r < c := B.roof.above.trans B.roof.roof_lt
      have cl : c < l := L.lt.trans_le jl
      have rl : r < l := rc.trans cl
      have w₁b : w₁ < b_pin := w₁k₁.trans k₁b
      have a₁b : a₁ < b_pin := a₁w₁.trans w₁b
      let A_st : Finset Ω := {d, a, p_base, a₁, w₁, b_pin}
      refine ⟨A_st, ?_, ?_⟩
      · intro z hz
        simp only [A_st, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [dl.trans lm', (B.roof.roof_lt.trans cl).trans lm', (pc.trans_lt cl).trans lm',
          ((a₁b.trans br).trans rl).trans lm', ((w₁b.trans br).trans rl).trans lm',
          (br.trans rl).trans lm']
      intro F s' f Sub PC R
      by_contra! df
      have dF : d ∈ F := Sub (by simp [A_st])
      have aF : a ∈ F := Sub (by simp [A_st])
      have pF : p_base ∈ F := Sub (by simp [A_st])
      have a₁F : a₁ ∈ F := Sub (by simp [A_st])
      have w₁F : w₁ ∈ F := Sub (by simp [A_st])
      have bF : b_pin ∈ F := Sub (by simp [A_st])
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
      have fd_le_l : f d ≤ l := (reach_le R).trans v'l
      have R_db : Reach d b_pin := Rdl.lower (da₁.trans a₁b).le (br.trans rl).le
      have R_fd_fb : Reach (f d) (f b_pin) := PC.keep 0 _ _ R_db (fun _ _ => ⟨dF, bF⟩)
      have R_r_fd : Reach r (f d) := (show Reach r l from B.top.top.1).lower r_lt_fd.le fd_le_l
      have fb_le_l : f b_pin ≤ l := B.top.top.2 (reach_trans R_r_fd R_fd_fb)
      have fa₁ : f d < f a₁ := PC.mono _ dF _ a₁F da₁
      have fa₁_fw₁ : f a₁ < f w₁ := PC.mono _ a₁F _ w₁F a₁w₁
      have fw₁_fb : f w₁ < f b_pin := PC.mono _ w₁F _ bF w₁b
      have H' : DirectPin (f a₁) (f w₁) (f b_pin) := H_pin.map PC a₁F w₁F bF
      have Mot_d : Motion d (f b_pin) (f a₁) (f w₁) := H'.motion (df.trans fa₁) fa₁_fw₁
      have fb_le_t : f b_pin ≤ t := fb_le_l.trans B.top.bound
      have fb_δ : f b_pin < δ := fb_le_t.trans_lt U.base.bound
      have Md_d : Marked (Response 2 (triple d (f a₁) (f b_pin)) (triple d (f w₁) (f b_pin)) E E)
          (f b_pin) d d :=
        QuietObstruction.anchored hreg U le_rfl Mot_d fb_δ (fw₁_fb.le.trans fb_le_t)
      have j_le_fb : j ≤ f b_pin := j_le_fd.trans (fa₁.trans (fa₁_fw₁.trans fw₁_fb)).le
      exact fa₁_fw₁.ne (H_all (f b_pin) j_le_fb (fb_le_l.trans Kl.le) Mot_d.2 fb_δ le_rfl Md_d
        (i := 1) (by decide) (df.trans fa₁).le (fa₁_fw₁.trans fw₁_fb))
  have Fixed : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → l < y n →
      Marked (Response n x y E E) (y n) d d → i < n → d ≤ x i → x i ≤ l → x i = y i :=
    fun _ _ _ _ e V lyn Md s dx xl =>
      Hl_next e V (le_of_not_gt (Kl.2 lyn)) Md s dx (xl.trans_lt Kl.lt)
  have PT : ProtectedThroughAct (o) d l t δ :=
    ⟨⟨dl.le, lt_t, Act.to_prefixLevel dl.le, Closed, Stop, Fixed⟩, Act⟩
  exact (B.top.longer.trans Kl.lt).not_ge (Xmax.bounds l_next (PT.to_below Kl) Cov)

end UnconditionalHorizonClimb

/-- **Main Reduction Theorem (`gap_forces_terminal_cofinal_pin`):**
In ZFC, any strict gap `(iterCore hreg 1).1 < coreLimit hreg` unconditionally forces a cofinal
point `v ∈ (j, l)` (`v < w_v ⋖ l_v ≤ l ≤ t < δ ≤ S_E`) carrying a full
`TerminalCofinalPin d j l t δ v w_v l_v` (`ReachCofinal v v`, `IsGreatest {z | Reach v z} l_v`,
`FixedBelow` on `[j, v]`, `SpineStop d v`, `¬IncomingPin d v`, `GuardTail d v t δ`,
`Motion d l_v v w_v`, `DirectPin v w_v l_v`, `ReachParent v w_v`, reach-closure of `(v, w_v)`
below `w_v`, and `RowGuard` at `v` for all roofs `y n ≠ l_v`). -/
theorem gap_forces_terminal_cofinal_pin (hreg : OmegaRegular Ω)
    (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ q d t δ r l a w k c j v w_v l_v,
      δ ≤ (iterCore hreg 1).1 ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (botElem hreg) q d t δ ∧ ¬PathSuccess (botElem hreg) q d t δ ∧
      MaxCofinalCover (botElem hreg) d r t δ ∧ FarRoof (botElem hreg) d r a w k c l t δ ∧
      LayerEnd c j ∧ j < l ∧
      TerminalCofinalPin d j l t δ v w_v l_v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q, d, t, δ, r, l, a, w, k, c, j, S, J, U, P, No, Xmax, B, L, jl, _, Fj, _, _⟩ :=
    gap_beyond_first_layer hreg Gap
  obtain ⟨l_next, Kl⟩ := exists_covBy_of_noMaxOrder l
  have hex : ∃ v w_v l_v, TerminalCofinalPin d j l t δ v w_v l_v := by
    by_contra NoTerm
    have H_all : ∀ v, j ≤ v → v ≤ l_next → FixedBelow d v δ :=
      fixedBelow_all_to_horizon_succ_no_terminal hreg B U Xmax L Fj NoTerm Kl
    exact not_fixedBelow_all_horizon_succ hreg B U J Xmax L jl.le Kl H_all
  obtain ⟨v, w_v, l_v, Term⟩ := hex
  exact ⟨q, d, t, δ, r, l, a, w, k, c, j, v, w_v, l_v,
    S, J, U, P, No, Xmax, B, L, jl, Term⟩

#print axioms finiteLayer_from_mid
#print axioms no_incomingPin_of_fixedBelow_at
#print axioms no_subhorizon_pin_of_fixedBelow
#print axioms reachParent_in_band
#print axioms spineStop_of_fixedBelow
#print axioms rowGuard_of_fixedBelow_no_terminal
#print axioms descent_blockThrough_across_cofinals
#print axioms no_jump_row_of_fixedBelow_no_terminal
#print axioms fixedBelow_all_to_horizon_succ_no_terminal
#print axioms not_fixedBelow_all_horizon_succ
#print axioms gap_forces_terminal_cofinal_pin

end LogicUnity.CrossRepo.JointPinsClosureTerminalPin
