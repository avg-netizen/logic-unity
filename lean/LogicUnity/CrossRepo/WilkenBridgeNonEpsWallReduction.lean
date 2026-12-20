import LogicUnity.CrossRepo.WilkenLocationResidual
import LogicUnity.CrossRepo.WilkenBridgeSuccEpsAndE4Walls
import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowGamma0Walls
import LogicUnity.CrossRepo.HeightStopsBandPowerLaw
import LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth
import R1Calculator

/-!
# WILKEN-BRIDGE: Non-Epsilon & Successor-Epsilon Reduction of `ExactWall` and Global `κ`

Proves for every `R : Rows` with `presents (· ≤ 2) false R`:
1. **Repaired-Wilken empty-scope recursion below `infOp 1`**:
   - Additive band split: `(trackingPair [] (a + z)).total = (trackingPair [] a).total + (trackingPair [] z).total`
     for principal `a`, `0 < z`, `a + z < a * ω`, `a + z < ω₁`.
   - Non-epsilon principal log split: for `1 < x < infOp 1`, `IsAddPrincipal x`, `¬ IsEps x`,
     `trackingPair [] x = (eval [x], (trackingPair [] (log ω x)).total)`.
2. **Unconditional full agreement below `ε₀`**:
   For every ordinal `x < ε₀`, `kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x`.
3. **Repaired-Wilken band power law on nonweak epsilon bands**:
   For every epsilon ordinal `α ≤ towerID 1` with `muBase 1 α < α ^ ω` and
   `∀ γ < α, IsEps γ → muBase 1 γ ≤ α`, and every `0 < δ < nextEps α`:
   `fixedOps.kappa [] (α * ω ^ δ) = (α * muBase 1 α) * ω ^ δ`.
   Consequently, whenever `lhVal α * ω = (α * muBase 1 α) * ω`, for every `0 < δ < nextEps α`:
   - `kappaVal R (α * ω ^ δ) = fixedOps.kappa [] (α * ω ^ δ)`,
   - `ExactWall (α * ω ^ δ) ↔ ExactWall (α + δ)`.
4. **Global reduction below `Γ₀` to limit epsilon ordinals**:
   For every `b ≤ Γ₀`,
   `(∀ x < b, ExactWall x) ↔ (∀ α < b, IsEps α → (∀ c, α ≠ nextEps c) → ExactWall α)`,
   and the same limit-epsilon condition yields `∀ x < b, kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x`.
5. **Unconditional full-segment agreement below `ε_ω`**:
   For every ordinal `x < ε_ ω` (all ordinals, principal and non-principal alike),
   `kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction

open Ordinal Order OriginalProblems.Patterns
open Wilken2021 hiding EvalCall evalStep evalO evalPlan
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRecurrence DotWilkenHeight
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightStopsBandPowerLaw (kappaVal_opow_eq_lhVal_mul_opow_sub lhVal_opow_eq_lhVal_mul_opow_sub_add
  kappaVal_mul_opow_eq)
open HeightThetaGammaZero (omega0_lt_gamma0_local bigTheta_std_two_two_zero_eq_gamma0)
open Wilken2021W25Evaluator (EvalCall evalStep evalO repaired_thm336)
open Wilken2021W24Case42 (repairedFourth)
open Wilken2021W26PrincipalComponents (eval)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W86CanonicalTrackingOperators (Scope)
open Wilken2021W87CheckedTrackingOperands (ValidKappa)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W199KappaConservation (public_pair_from_any_state)
open Wilken2021W211KappaPrincipalRays (public_same_principal_band_sum)
open DotWilkenBridgePrincipalGridBound (first_sector_fixed_kappa_eval)
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf
  first_sector_epsilon_own_index first_sector_epsilon_grid_identity)
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor)
open DotWilkenBridgeNextEpsilonCone (repaired_principal_eval_next_epsilon)
open DotWilkenBridgeBelowGamma (last_veblen_level_of_eps_below_gamma)
open WilkenBridgeBelowBHOPriorElimination (trackingPair_empty_one_total)
open WilkenBridgeSuccEpsAndE4Walls (nextEps_full_repaired_comparison eps0_eq_nextEps_zero)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_le_self global_trackingPair_total_lt_eps)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge
  shifted_veblen_repaired_global_wall_exact)
open WilkenLocation (ExactWall zero_wall)

noncomputable section
set_option maxHeartbeats 1600000

/-! ### Section 1: Repaired-Wilken Empty-Scope Recursion Below `infOp 1` -/

private theorem gamma0_le_towerID_one : (Γ₀ : O) ≤ towerID 1 := by
  rw [← bigTheta_std_two_two_zero_eq_gamma0, DotWilkenHeight.towerID_eq_thetaSup]
  exact (lt_thetaSup (n := 2) (j := 0) stdLadder (by decide) 2).le

private theorem towerID_one_lt_A : towerID 1 < A := by
  rw [← HeightChainUpper.index 1]
  exact nativeChainIndex_lt_A 1

private theorem lt_omega1_of_lt_infOp_one {x : O} (hx : x < infOp 1) : x < ω₁ :=
  hx.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))

private theorem eps0_lt_towerID_one : (ε₀ : O) < towerID 1 := by
  have h1 : (ε₀ : O) < Γ₀ := by
    rw [show (ε₀ : O) = veblen 1 0 from (HeightThetaGammaZero.veblen_one_eq_epsilon 0).symm]
    exact HeightThetaGammaZero.veblen_lt_gamma0_of_lt
      (one_lt_omega0.trans omega0_lt_gamma0_local)
      (zero_lt_one.trans (one_lt_omega0.trans omega0_lt_gamma0_local))
  exact h1.trans_le gamma0_le_towerID_one

private theorem eps0_lt_infOp_one : (ε₀ : O) < infOp 1 :=
  eps_first_sector_bho_inf eps0_lt_towerID_one.le

/-- Empty-scope additive split for `trackingPair []` on any principal band `[a, a * ω)` below `ω₁`. -/
theorem trackingPair_empty_add_principal_band {a z : O} (P : IsAddPrincipal a) (Z : 0 < z)
    (upper : a + z < a * ω) (H : a + z < ω₁) :
    trackingPair [] (a + z) =
      ((trackingPair [] a).total + (trackingPair [] z).1, (trackingPair [] z).2) ∧
    (trackingPair [] (a + z)).total = (trackingPair [] a).total + (trackingPair [] z).total := by
  have V : ValidKappa [] (a + z) := .inl ⟨rfl, H⟩
  have eq := public_same_principal_band_sum P Z upper V
  refine ⟨eq, ?_⟩
  rw [eq]
  simp only [Pair.total, add_assoc]

/-- Empty-scope log recursion for every non-epsilon principal ordinal `1 < x < infOp 1`. -/
theorem trackingPair_empty_nonEps_principal {x : O} (P : IsAddPrincipal x) (x1 : 1 < x)
    (I : x < infOp 1) (NE : ¬ IsEps x) :
    trackingPair [] x = (eval [x], (trackingPair [] (log ω x)).total) ∧
    (trackingPair [] x).total = eval [x] + (trackingPair [] (log ω x)).total := by
  have hcap : x ≤ (Stack.unit : Stack primaryBlock).cap := by
    change x ≤ infOp primaryBlock.floor
    rw [primary_floor]
    exact I.le
  have hins : x < infOp (Stack.unit : Stack primaryBlock).base := by
    change x < infOp primaryBlock.floor
    rw [primary_floor]
    exact I
  let s : State primaryBlock := ⟨.unit, x, trivial, hcap, hins⟩
  have hbase : s.stack.base = 1 := primary_floor
  have hup : s.stack.base < s.x := hbase.symm ▸ x1
  have hfull : s.stack.fullRefs = [] := by
    simp [s, primaryBlock, Stack.fullRefs, Stack.refs, segPrefix]
  have hp : trackingPair [] x = localCountableFix s := by
    have H := public_pair_from_any_state s
    rwa [hfull] at H
  have hlog := fixed_log (fun y hy => (globalFix y (hy.trans primaryBlock.small)).2) s P hup NE
  change localCountableFix s = _ at hlog
  let Q := Wilken2021W44CanonicalCallGuards.current_quotient_guard
    (Wilken2021W40ReferencePolicy.reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal) hup s.inside P NE
  have hcut_full : (s.cut _ Q.1).stack.fullRefs = [] := hfull
  have hcut_x : (s.cut _ Q.1).x = log ω x := by
    change log ω (s.x / s.stack.base) = log ω x
    rw [hbase]
    simp [s]
  have hcut_eq : localCountableFix (s.cut _ Q.1) = trackingPair [] (log ω x) := by
    have H := public_pair_from_any_state (s.cut _ Q.1)
    rw [hcut_full, hcut_x] at H
    exact H.symm
  have hfst : (trackingPair [] x).1 = eval [x] :=
    first_sector_fixed_kappa_eval P I
  have hsnd : (trackingPair [] x).2 = (trackingPair [] (log ω x)).total := by
    rw [hp, hlog]
    exact congrArg Pair.total hcut_eq
  have hpair : trackingPair [] x = (eval [x], (trackingPair [] (log ω x)).total) :=
    Prod.ext hfst hsnd
  exact ⟨hpair, by rw [hpair]⟩

/-- Exact agreement at `x = 1`: `kappaVal R 1 = fixedOps.kappa [] 1 = 1` and `ExactWall 1`. -/
theorem exactWall_and_kappa_one {R : Rows} (hR : presents (· ≤ 2) false R) :
    kappaVal R 1 = fixedOps.kappa [] 1 ∧ fixedOps.kappa [] 1 = 1 ∧ ExactWall 1 := by
  have h1I : (1 : O) < infOp 1 := lt_infOp (.inl rfl)
  have hP1 : IsAddPrincipal (1 : O) := ⟨isPrincipal_add_one, one_ne_zero⟩
  have hts1 : tsExt (1 : O) = [1] := by
    have Z := upsilonSeg_eq_zero_iff.2 (h1I.trans_eq upsilon_one.symm)
    rw [tsExt_eq_base Z (.inl rfl)]
    simpa [segPrefix, upsilon_zero] using
      tsBase_small (.inl rfl) (by simp) (fun q => (lt_irrefl _) q.2)
  have hev1 : eval [(1 : O)] = 1 :=
    hts1 ▸ repaired_thm336.2.2.1 1 hP1
  have hfk1 : fixedOps.kappa [] 1 = 1 :=
    (first_sector_fixed_kappa_eval hP1 h1I).trans hev1
  have hnk1 : kappaVal R 1 = 1 := by
    have h1lt : (1 : O) < ε₀ := one_lt_omega0.trans (omega0_lt_epsilon 0)
    have h := (Wilken2021W30InitialKappaDepth.complete_initial_agreement hR h1lt).1
    rw [Wilken2021W30InitialKappaDepth.kappaDepth_principal hP1 h1lt] at h
    have hkp1 : Wilken2021W26PrincipalComponents.kappaPrincipal 1 = 1 := by
      have heq := Wilken2021W26PrincipalComponents.kappa_equals_segment_eval
        (l := 0) (m := 0) (.inl rfl) hP1
        (by simp [upsilon_zero]) (by simpa [upsilon_one] using h1I.le)
      simpa [segPrefix] using heq.trans (by simpa [segPrefix] using hev1)
    rw [hkp1] at h
    exact h.symm
  have hwall1 : ExactWall 1 := by
    unfold ExactWall
    rw [lhVal_one, trackingPair_empty_one_total]
  exact ⟨hnk1.trans hfk1.symm, hfk1, hwall1⟩

/-! ### Section 2: Unconditional Full Agreement Below `ε₀` -/

/-- Below `ε₀`, every additively principal ordinal satisfies `eval [x] = x`. -/
theorem eval_singleton_below_eps0 {x : O} (P : IsAddPrincipal x) (hx : x < ε₀) :
    eval [x] = x := by
  have hI : x < infOp 1 := hx.trans eps0_lt_infOp_one
  have h1 : (1 : O) ≤ x := Order.one_le_iff_ne_zero.2 P.2
  have hno : ∀ e : O, IsEps e → (1 : O) < e → x < e := fun e he _ =>
    hx.trans_le (epsilon_zero_le_of_omega0_opow_le he.le)
  have htsBase : tsBase 1 x = [x] :=
    tsBase_below_eps (.inl rfl) x P h1 hI hno
  have Z := upsilonSeg_eq_zero_iff.2 (hI.trans_eq upsilon_one.symm)
  have htsExt : tsExt x = [x] := by
    rw [tsExt_eq_base Z (.inl rfl)]
    simpa [segPrefix, upsilon_zero] using htsBase
  exact htsExt ▸ repaired_thm336.2.2.1 x P

/-- **Unconditional full agreement below `ε₀`**: for every ordinal `x < ε₀`,
`kappaVal R x = fixedOps.kappa [] x` and `ExactWall x` (`lhVal x = (trackingPair [] x).total`). -/
theorem below_eps0_exactWall_and_kappa {R : Rows} (hR : presents (· ≤ 2) false R)
    {x : O} (hx : x < ε₀) :
    kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x := by
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    have hI : x < infOp 1 := hx.trans eps0_lt_infOp_one
    have hω₁ : x < ω₁ := lt_omega1_of_lt_infOp_one hI
    have hA : x < A := hx.trans (eps0_lt_towerID_one.trans towerID_one_lt_A)
    by_cases hz : x = 0
    · subst x
      have hk0 : fixedOps.kappa [] 0 = 0 := by
        change (trackingPair [] 0).1 = 0
        rw [trackingPair, if_pos rfl, dif_pos hω₁, globalFix.eq_def, dif_pos rfl]
      exact ⟨(kappaVal_zero hR).trans hk0.symm, zero_wall⟩
    by_cases hP : IsAddPrincipal x
    · by_cases h1 : x = 1
      · subst x
        exact ⟨(exactWall_and_kappa_one hR).1, (exactWall_and_kappa_one hR).2.2⟩
      · have x1 : (1 : O) < x := (Order.one_le_iff_ne_zero.2 hz).lt_of_ne (Ne.symm h1)
        have hNE : ¬ IsEps x := fun he => hx.not_ge (epsilon_zero_le_of_omega0_opow_le he.le)
        obtain ⟨β, hβ⟩ := principal_eq_opow hP.1 hP.2
        have hlog : log ω x = β := by rw [← hβ, log_opow one_lt_omega0]
        have hβx : β < x := by
          have hle : β ≤ x := hβ ▸ right_le_opow β one_lt_omega0
          exact hle.lt_of_ne fun e => hNE (by unfold IsEps; exact e ▸ hβ)
        have hih := ih β hβx (hβx.trans hx)
        have hfk : fixedOps.kappa [] x = x :=
          (first_sector_fixed_kappa_eval hP hI).trans (eval_singleton_below_eps0 hP hx)
        have hnk : kappaVal R x = x := by
          have h := (Wilken2021W30InitialKappaDepth.complete_initial_agreement hR hx).1
          rw [Wilken2021W30InitialKappaDepth.kappaDepth_principal hP hx] at h
          have hkp : Wilken2021W26PrincipalComponents.kappaPrincipal x = x := by
            have heq := Wilken2021W26PrincipalComponents.kappa_equals_segment_eval
              (l := 0) (m := 0) (.inl rfl) hP
              (by simpa [upsilon_zero] using zero_lt_one.trans x1) (by simpa [upsilon_one] using hI.le)
            simpa [segPrefix] using heq.trans (by simpa [segPrefix] using eval_singleton_below_eps0 hP hx)
          rw [hkp] at h
          exact h.symm
        have htr := (trackingPair_empty_nonEps_principal hP x1 hI hNE).2
        have hnat : lhVal x = kappaVal R x + lhVal β := by
          have hβA : (ω : O) ^ β < A := hβ.symm ▸ hA
          rw [← hβ]
          exact secondRecurrence_lhVal hR β hβA
        have hwall : ExactWall x := by
          unfold ExactWall
          rw [hnat, hnk, htr, eval_singleton_below_eps0 hP hx, hlog, hih.2]
        exact ⟨hnk.trans hfk.symm, hwall⟩
    · let a : O := (ω : O) ^ log ω x
      let z : O := x - a
      have haP : IsAddPrincipal a := ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
      have hax_le : a ≤ x := opow_log_le_self ω hz
      have hax : a < x := hax_le.lt_of_ne fun e => hP (e ▸ haP)
      have hzpos : 0 < z := pos_iff_ne_zero.2 fun e => hax.not_ge (Ordinal.sub_eq_zero_iff_le.1 e)
      have hsum : a + z = x := Ordinal.add_sub_cancel_of_le hax_le
      have hupper : a + z < a * ω := by
        rw [hsum]
        change x < (ω : O) ^ log ω x * ω
        simpa only [opow_succ] using lt_opow_succ_log_self one_lt_omega0 x
      have hzx : z < x := by
        have hle : z ≤ x := hsum ▸ le_add_self
        exact hle.lt_of_ne fun e =>
          (hsum ▸ hupper).not_ge (Ordinal.add_eq_right_iff_mul_omega0_le.1 (e ▸ hsum))
      have hiha := ih a hax (hax.trans hx)
      have hihz := ih z hzx (hzx.trans hx)
      have htr := trackingPair_empty_add_principal_band haP hzpos hupper (hsum.symm ▸ hω₁)
      have hwall : ExactWall x := by
        unfold ExactWall
        rw [← hsum, lhVal_add (hax.trans hA) (hzx.trans hA), htr.2, hiha.2, hihz.2]
      have hkap : kappaVal R x = fixedOps.kappa [] x := by
        have hnk : kappaVal R (a + z) = lhVal a + kappaVal R z :=
          kappaVal_add hR (hax.trans hA) (hzx.trans hA) hzpos
        have hfk : fixedOps.kappa [] (a + z) = (trackingPair [] a).total + fixedOps.kappa [] z :=
          congrArg Prod.fst htr.1
        rw [← hsum, hnk, hfk, hiha.2, hihz.1]
      exact ⟨hkap, hwall⟩

/-! ### Section 3: Repaired-Wilken Band Power Law on Nonweak Epsilon Bands -/

private theorem prod_lt_of_multPrincipal {b : O} (hb : IsMultPrincipal b) :
    ∀ {l : List O}, (∀ y ∈ l, y < b) → l.prod < b
  | [], _ => by simpa using hb.2
  | y :: ys, h => by
    change y * ys.prod < b
    exact hb.1 (h y (by simp)) (prod_lt_of_multPrincipal hb fun z hz => h z (by simp [hz]))

private theorem dropWhile_cons_head_false {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {c : α} {rs : List α}, l.dropWhile p = c :: rs → p c = false
  | [], _, _, h => by simp at h
  | x :: xs, c, rs, h => by
    rw [List.dropWhile_cons] at h
    cases hx : p x
    · rw [hx] at h; simp at h; exact h.1 ▸ hx
    · rw [hx] at h; exact dropWhile_cons_head_false p h

/-- For any additively principal `M` and multiplicatively principal `b ≤ M`,
`truncMNF M b * b = M * b`. -/
theorem truncMNF_mul_eq {M b : O} (hM : IsAddPrincipal M) (hb : IsMultPrincipal b)
    (_hbM : b ≤ M) : truncMNF M b * b = M * b := by
  let l := (mnfFactors M).takeWhile fun y => decide (b ≤ y)
  let r := (mnfFactors M).dropWhile fun y => decide (b ≤ y)
  have hlr : l ++ r = mnfFactors M := List.takeWhile_append_dropWhile
  have hprod : l.prod * r.prod = M := by
    rw [← List.prod_append, hlr, mnf_prod hM]
  cases hr : r with
  | nil =>
    have hl : l = mnfFactors M := by simpa [hr] using hlr
    change l.prod * b = M * b
    rw [hl, mnf_prod hM]
  | cons c rs =>
    have hc_not : ¬ (b ≤ c) := by
      have hf := dropWhile_cons_head_false (fun y => decide (b ≤ y)) hr
      simpa using hf
    have hcb : c < b := lt_of_not_ge hc_not
    have hsub : (c :: rs).Sublist (mnfFactors M) := by
      rw [← hlr, ← hr]; exact List.sublist_append_right l r
    have hpair : (c :: rs).Pairwise (· ≥ ·) := (mnf_normal M).1.sublist hsub
    have hr_lt : ∀ y ∈ (c :: rs), y < b := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hmem
      · exact hcb
      · exact ((List.pairwise_cons.1 hpair).1 y hmem).trans_lt hcb
    have hr_inMNF : InMNF (c :: rs) :=
      ⟨hpair, fun y hy => (mnf_normal M).2 y (hsub.subset hy)⟩
    have hr_pos : 0 < (c :: rs).prod := (mnf_prod_principal hr_inMNF).2.bot_lt
    have hr_prod_lt : (c :: rs).prod < b := prod_lt_of_multPrincipal hb hr_lt
    have habs : (c :: rs).prod * b = b := mul_absorb hb hr_pos hr_prod_lt
    change l.prod * b = M * b
    rw [← hprod, hr, mul_assoc, habs]

/-- For `M` additively principal and `b` multiplicatively principal with `b ≤ M`,
`truncMNF M b` is additively principal and `b ≤ truncMNF M b ≤ M`. -/
theorem truncMNF_props {M b : O} (hM : IsAddPrincipal M) (hb : IsMultPrincipal b)
    (hbM : b ≤ M) :
    IsAddPrincipal (truncMNF M b) ∧ b ≤ truncMNF M b ∧ truncMNF M b ≤ M := by
  let l := (mnfFactors M).takeWhile fun y => decide (b ≤ y)
  have hpref : l <+: mnfFactors M := List.takeWhile_prefix _
  obtain ⟨r, hr⟩ := hpref
  have hsub_l : l.Sublist (mnfFactors M) := by rw [← hr]; exact List.sublist_append_left l r
  have hsub_r : r.Sublist (mnfFactors M) := by rw [← hr]; exact List.sublist_append_right l r
  have hl_inMNF : InMNF l := ⟨(mnf_normal M).1.sublist hsub_l, fun y hy => (mnf_normal M).2 y (hsub_l.subset hy)⟩
  have hr_inMNF : InMNF r := ⟨(mnf_normal M).1.sublist hsub_r, fun y hy => (mnf_normal M).2 y (hsub_r.subset hy)⟩
  have hlP : IsAddPrincipal l.prod := mnf_prod_principal hl_inMNF
  have hleM : l.prod ≤ M := by
    have hr1 : 1 ≤ r.prod := Order.one_le_iff_ne_zero.2 (mnf_prod_principal hr_inMNF).2
    have hprod : l.prod * r.prod = M := by rw [← List.prod_append, hr, mnf_prod hM]
    exact (le_mul_of_one_le_right zero_le hr1).trans_eq hprod
  have hM1 : 1 < M := hb.2.trans_le hbM
  have hne : mnfFactors M ≠ [] := mnf_nonempty hM hM1
  have hhead_ge : b ≤ mnfHead M := by
    by_contra hlt
    push Not at hlt
    have hall : ∀ y ∈ mnfFactors M, y < b := fun y hy =>
      (by
        have H := (mnf_normal M).1
        unfold mnfHead at hlt
        cases e : mnfFactors M with
        | nil => simp [e] at hy
        | cons q qs =>
          rw [e] at H hy hlt
          rcases List.mem_cons.1 hy with rfl | hmem
          · exact hlt
          · exact ((List.pairwise_cons.1 H).1 y hmem).trans_lt hlt)
    exact hbM.not_gt (mnf_prod hM ▸ prod_lt_of_multPrincipal hb hall)
  have hb_le_l : b ≤ l.prod := by
    cases e : mnfFactors M with
    | nil => exact (hne e).elim
    | cons q qs =>
      have hq : mnfHead M = q := by simp [mnfHead, e]
      have hbq : b ≤ q := hq ▸ hhead_ge
      have hl_cons : l = q :: qs.takeWhile (fun y => decide (b ≤ y)) := by
        simp [l, e, hbq]
      have ht_inMNF : InMNF (qs.takeWhile (fun y => decide (b ≤ y))) := by
        have hsub' : (qs.takeWhile (fun y => decide (b ≤ y))).Sublist l := by
          rw [hl_cons]; exact List.sublist_cons_self _ _
        exact ⟨hl_inMNF.1.sublist hsub', fun y hy => hl_inMNF.2 y (hsub'.subset hy)⟩
      have ht1 : 1 ≤ (qs.takeWhile (fun y => decide (b ≤ y))).prod :=
        Order.one_le_iff_ne_zero.2 (mnf_prod_principal ht_inMNF).2
      rw [hl_cons, List.prod_cons]
      exact hbq.trans (le_mul_of_one_le_right zero_le ht1)
  exact ⟨hlP, hb_le_l, hleM⟩

/-- If no epsilon ordinal `γ < y` has `y ≤ muBase 1 γ`, then `tsBase 1 y = [y]`. -/
theorem tsBase_one_single_of_muBase_lt {y : O} (hP : IsAddPrincipal y) (hM : IsMultPrincipal y)
    (hy1 : 1 < y) (hyI : y < infOp 1) (hno : ∀ γ < y, IsEps γ → muBase 1 γ < y) :
    tsBase 1 y = [y] := by
  have hθ := evalTheta (.inl rfl : IsE1 (1 : O)) hP hy1.le hyI
  have L := baseLadder (.inl rfl : IsE1 (1 : O))
  have heq : tsBase 1 y = tsMult 1 y := by
    rw [tsBase, max_eq_left le_rfl, tsAt.eq_def, if_neg hyI.ne, if_pos ⟨hM, hy1⟩]
  rw [heq, tsMult.eq_def]
  dsimp only
  split
  · next h =>
    exfalso
    have hidx : tsIndex 1 y < locLen (baseΩ 1) y ∧
        y ≤ muBase 1 (loc (baseΩ 1) y (tsIndex 1 y)) := by
      unfold tsIndex at *
      exact (Nat.findGreatest_spec (P := fun i => i = 0 ∨ i < locLen (baseΩ 1) y ∧
        y ≤ muBase 1 (loc (baseΩ 1) y i)) (Nat.zero_le _) (.inl rfl)).resolve_left h.1
    have hpos := Nat.pos_of_ne_zero h.1
    have hlt := lvl_loc_lt L hθ hpos hidx.1
    have heps : IsEps (loc (baseΩ 1) y (tsIndex 1 y)) :=
      (eps_of_argD_ne_zero L (loc_isTheta0 L hθ hpos) (ne_of_gt (lt_of_le_of_lt zero_le hlt))).1
    exact (hno _ h.2 heps).not_ge hidx.2
  · rfl

private abbrev PV := {b : O // IsAddPrincipal b}

private def mulPart (s : List O) : O :=
  if IsAddPrincipal (evalStep s).2 then (evalStep s).2 else 1

private theorem mulPart_principal (s : List O) : IsAddPrincipal (mulPart s) := by
  unfold mulPart
  split
  · assumption
  · exact ⟨isPrincipal_add_one, one_ne_zero⟩

private def evBody (s : List O) (rec : ∀ r, EvalCall r s → PV) : PV :=
  let b := mulPart s
  if e : ∃ r, EvalCall r s then
    let v := rec e.choose e.choose_spec
    ⟨v.val * b, eval_mul_principal v.property (mulPart_principal s)⟩
  else ⟨b, mulPart_principal s⟩

private def evAcc (s : List O) (h : Acc EvalCall s) : PV :=
  Acc.rec (motive := fun _ _ => PV) (fun x _ ih => evBody x ih) h

private theorem evAcc_eq (s : List O) (h : Acc EvalCall s) :
    evAcc s h = evBody s (fun r e => evAcc r (h.inv e)) := by cases h; rfl

private theorem evalO_def_eq (s : List O) :
    evalO s = (if h : Acc EvalCall s then (evAcc s h).val else 1) := rfl

private theorem eval_stop_eq {s : List O} {b : O} (P : IsAddPrincipal b)
    (E : evalStep s = (none, b)) : eval s = b := by
  have no : ¬ ∃ r, EvalCall r s := by simp [EvalCall, E]
  have acc : Acc EvalCall s := .intro _ fun r R => (no ⟨r, R⟩).elim
  change evalO s = b
  rw [evalO_def_eq, dif_pos acc, evAcc_eq, evBody, dif_neg no]
  simp [mulPart, E, P]

private theorem eval_go_eq {s r : List O} {b : O} (P : IsAddPrincipal b)
    (E : evalStep s = (some r, b)) (h : Acc EvalCall r) : eval s = eval r * b := by
  have he : ∃ q, EvalCall q s := ⟨r, by simp [EvalCall, E]⟩
  have unique : ∀ q, EvalCall q s → q = r := by simp [EvalCall, E, eq_comm]
  have hs : Acc EvalCall s := .intro _ fun q hq => (unique q hq).symm ▸ h
  change evalO s = evalO r * b
  rw [evalO_def_eq, dif_pos hs, evAcc_eq, evBody, dif_pos he, evalO_def_eq, dif_pos h]
  have eq := unique _ he.choose_spec
  subst r
  simp [mulPart, E, P]

private theorem evalBase_of_lt_infOp_one {a : O} (ai : a < infOp 1) : evalBase a = 1 := by
  have Z := upsilonSeg_eq_zero_iff.2 (ai.trans_eq upsilon_one.symm)
  simp [evalBase, evalRoot, Z, upsilon_zero]

private theorem singleton_tsBase_eps {a : O} (A : IsEps a) (H : a ≤ towerID 1) :
    tsBase 1 a = [a] := by
  have I := eps_first_sector_bho_inf H
  have E := first_sector_epsilon_own_index A H
  have Z := upsilonSeg_eq_zero_iff.2 (I.trans_eq upsilon_one.symm)
  simpa [tsExt, Z, upsilon_zero, tsBase] using E

private theorem multPrincipal_ge_eps_pow_omega {α y : O} (hα : IsEps α)
    (hyP : IsAddPrincipal y) (hy : IsMultPrincipal y) (hαy : α < y) : α ^ ω ≤ y := by
  obtain ⟨e, he⟩ := principal_eq_opow hyP.1 hyP.2
  have he_gt : α < e := by
    by_contra hle
    push Not at hle
    have : y ≤ α := by
      rw [← he, ← hα]
      exact (isNormal_opow one_lt_omega0).monotone hle
    exact hαy.not_ge this
  have hα_pos : 0 < α := (one_lt_of_eps hα).pos
  have he_ge : α * ω ≤ e := by
    by_contra hlt
    push Not at hlt
    have hlt_pow : y < α ^ ω := by
      rw [← he]
      have hpow : α ^ ω = (ω : O) ^ (α * ω) := by
        conv_lhs => rw [← hα]
        rw [← opow_mul]
      rw [hpow]
      exact (isNormal_opow one_lt_omega0).strictMono hlt
    -- Since `α < y < α ^ ω` and `y` is multiplicatively principal, `α ^ n < y` for all `n < ω`,
    -- contradiction with `y < α ^ ω`.
    have hpow_le : ∀ n : ℕ, α ^ (n : O) < y := by
      intro n
      induction n with
      | zero => simpa using (one_lt_of_eps hα).trans hαy
      | succ n ih =>
        rw [Nat.cast_succ, opow_add_one]
        exact hy.1 ih hαy
    have hsup : α ^ ω ≤ y := by
      rw [(isNormal_opow (one_lt_of_eps hα)).apply_of_isSuccLimit isSuccLimit_omega0]
      refine Ordinal.iSup_le fun z => ?_
      obtain ⟨n, hn⟩ := lt_omega0.1 z.2
      exact (hn ▸ hpow_le n).le
    exact hlt_pow.not_ge hsup
  have hpow : α ^ ω = (ω : O) ^ (α * ω) := by
    conv_lhs => rw [← hα]
    rw [← opow_mul]
  rw [hpow, ← he]
  exact (isNormal_opow one_lt_omega0).monotone he_ge

/-- **Repaired-Wilken band power law on every nonweak epsilon band `(α, nextEps α)`**:
For every epsilon ordinal `α ≤ towerID 1` with `muBase 1 α < α ^ ω` and
`∀ γ < α, IsEps γ → muBase 1 γ ≤ α`, and every `0 < δ < nextEps α`,
`fixedOps.kappa [] (α * ω ^ δ) = (α * muBase 1 α) * ω ^ δ`. -/
theorem eval_band_power_law {α δ : O} (hα : IsEps α) (hαH : α ≤ towerID 1)
    (hM_lt : muBase 1 α < α ^ ω)
    (hprior : ∀ γ < α, IsEps γ → muBase 1 γ ≤ α)
    (hδ0 : 0 < δ) (hδE : δ < nextEps α) :
    fixedOps.kappa [] (α * (ω : O) ^ δ) = (α * muBase 1 α) * (ω : O) ^ δ := by
  let M := muBase 1 α
  let x := α * (ω : O) ^ δ
  have hαI : α < infOp 1 := eps_first_sector_bho_inf hαH
  have hα1 : (1 : O) < α := one_lt_of_eps hα
  have hα_pos : 0 < α := hα1.pos
  have hpow_eq : (ω : O) ^ (α + δ) = x := by rw [opow_add, hα]
  have hxP : IsAddPrincipal x := by
    rw [← hpow_eq]
    exact ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  have hαx : α < x := by
    have h1 : (1 : O) < (ω : O) ^ δ := by
      rw [← opow_zero (ω : O)]
      exact (isNormal_opow one_lt_omega0).strictMono hδ0
    simpa only [mul_one] using mul_lt_mul_of_pos_left h1 hα_pos
  have hx1 : (1 : O) < x := hα1.trans hαx
  have hxE : x < nextEps α := by
    have hαd : α + δ < nextEps α := (principal_of_eps (nextEps_isEps α)) (lt_nextEps α) hδE
    rw [← hpow_eq, ← nextEps_isEps α]
    exact (isNormal_opow one_lt_omega0).strictMono hαd
  have hNE : ¬ IsEps x := fun he => hxE.not_ge (nextEps_le_of_lt_eps hαx he)
  have hnext_le_BHO : nextEps α ≤ infOp 1 := by
    exact nextEps_le_of_lt_eps hαI (opow_infOp (.inl rfl))
  have hxI : x < infOp 1 := hxE.trans_le hnext_le_BHO
  rw [first_sector_fixed_kappa_eval hxP hxI]
  have hMP : IsAddPrincipal M := ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  have hαw_lt_next : α ^ ω < nextEps α := by
    have hpow : α ^ ω = (ω : O) ^ (α * ω) := by
      conv_lhs => rw [← hα]; rw [← opow_mul]
    have hαw : α * ω < nextEps α :=
      (epsMult₁₉ (nextEps_isEps α)).1 (lt_nextEps α) (omega0_lt_epsilon 0 |>.trans_le
        (epsilon_zero_le_of_omega0_opow_le (nextEps_isEps α).le))
    rw [hpow, ← nextEps_isEps α]
    exact (isNormal_opow one_lt_omega0).strictMono hαw
  have hM_lt_next : M < nextEps α := hM_lt.trans hαw_lt_next
  have hmnf_ne : mnfFactors x ≠ [] := mnf_nonempty hxP hx1
  have hhead_mem : mnfHead x ∈ mnfFactors x := by
    unfold mnfHead
    cases e : mnfFactors x with
    | nil => exact (hmnf_ne e).elim
    | cons q qs => simp
  obtain ⟨hheadM, hheadP⟩ := (mnf_normal x).2 _ hhead_mem
  have hhead_le_x : mnfHead x ≤ x := by
    have ht1 : 1 ≤ mnfTail x := Order.one_le_iff_ne_zero.2 (mnfTail_principal x).2
    exact (le_mul_of_one_le_right zero_le ht1).trans_eq (mnf_split hxP)
  have hα_le_head : α ≤ mnfHead x := by
    by_contra hlt
    push Not at hlt
    have hall : ∀ y ∈ mnfFactors x, y < α := fun y hy => by
      have H := (mnf_normal x).1
      unfold mnfHead at hlt
      cases e : mnfFactors x with
      | nil => simp [e] at hy
      | cons q qs =>
        rw [e] at H hy hlt
        rcases List.mem_cons.1 hy with rfl | hmem
        · exact hlt
        · exact ((List.pairwise_cons.1 H).1 y hmem).trans_lt hlt
    exact hαx.not_ge (mnf_prod hxP ▸ prod_lt_of_multPrincipal (epsMult₁₉ hα) hall).le
  by_cases hC3 : EvalC3 [] x
  · -- Case 1: `EvalC3 [] x` holds.
    have hhead_eps : IsEps (mnfHead x) := hC3.2.1
    have hhead_eq : mnfHead x = α :=
      le_antisymm (le_of_not_gt fun hgt => (hhead_le_x.trans_lt hxE).not_ge
        (nextEps_le_of_lt_eps hgt hhead_eps)) hα_le_head
    have htail_eq : mnfTail x = (ω : O) ^ δ := by
      have hm := mnf_split hxP
      rw [hhead_eq] at hm
      exact (isNormal_mul_right hα_pos).strictMono.injective hm
    have hlen : 1 < (mnfFactors x).length := hC3.2.2.1
    obtain ⟨q, s, rs, hrs⟩ : ∃ q s rs, mnfFactors x = q :: s :: rs := by
      cases e : mnfFactors x with
      | nil => simp [e] at hlen
      | cons q tl =>
        cases e2 : tl with
        | nil => simp [e, e2] at hlen
        | cons s rs => exact ⟨q, s, rs, rfl⟩
    have hq_eq : q = α := by
      have : mnfHead x = q := by simp [mnfHead, hrs]
      exact this.symm.trans hhead_eq
    have hs_eq : evalSecond x = s := by simp [evalSecond, hrs]
    have hs_mem : s ∈ mnfFactors x := by rw [hrs]; simp
    obtain ⟨hsM, hsP⟩ := (mnf_normal x).2 s hs_mem
    have hs_le_α : s ≤ α := by
      have H := (mnf_normal x).1
      rw [hrs] at H
      rw [← hq_eq]
      exact (List.pairwise_cons.1 H).1 s (by simp)
    have hs_le_M : s ≤ M := by
      have h := hC3.2.2.2
      rw [hhead_eq, evalBase_of_lt_infOp_one hαI, hs_eq] at h
      exact h
    have htail_split : mnfTail x = s * rs.prod := by
      simp [mnfTail, hrs]
    let T := truncMNF M s
    obtain ⟨hTP, hs_le_T, hT_le_M⟩ := truncMNF_props hMP hsM hs_le_M
    have hT1 : 1 < T := hsM.2.trans_le hs_le_T
    have hT_not_eps_gt : ¬ (IsEps T ∧ α < T) := fun ⟨hTE, hαT⟩ =>
      (hT_le_M.trans_lt hM_lt_next).not_ge (nextEps_le_of_lt_eps hαT hTE)
    have hsk : sk s α = [α, T] := by
      unfold sk
      rw [evalBase_of_lt_infOp_one hαI, skAt.eq_def]
      rw [dif_pos ⟨.inl rfl, hα, hα1, hαI, hs_le_M⟩]
      change (if _h' : IsEps T ∧ α < T then α :: skAt 1 s T else [α, T]) = [α, T]
      rw [dif_neg hT_not_eps_gt]
    have hhOp : hOp (evalSecond x) [] (mnfHead x) = [α, T] := by
      rw [hs_eq, hhead_eq]
      unfold hOp
      rw [if_neg hs_le_α.not_gt, evalBase_of_lt_infOp_one hαI, if_pos hs_le_M, List.nil_append, hsk]
    have hstep : evalStep [x] = (some [α, T], mnfTail x) := by
      change Wilken2021W25Evaluator.evalPlan [] x = (some [α, T], mnfTail x)
      rw [Wilken2021W25Evaluator.evalPlan, if_neg (by simp [EvalC2]), if_pos hC3, hhOp]
    have hacc : Acc EvalCall [α, T] := by
      have hts : IsExtTS [α, T] := by
        have R : IsLamRS 0 [α] := by
          refine ⟨.inl rfl, 0, [α], rfl, .inr ⟨α, ?_⟩⟩
          simpa [upsilon_zero] using (RefEnd.first hα1 hα hαI)
        have C : T ≤ segmentMu α := (segmentMu_one_of hα1 hαI).symm ▸ hT_le_M
        exact ⟨0, .inl rfl, T, hTP, .inr ⟨[], α, rfl, R, hT1, C⟩⟩
      exact repaired_thm336.1 [α, T] hts
    have hev_pair : eval [α, T] = α * T :=
      repaired_principal_eval_next_epsilon hα hαH hTP hT1 hT_le_M (hT_le_M.trans hM_lt_next.le)
    have hev_x : eval [x] = eval [α, T] * mnfTail x :=
      eval_go_eq (mnfTail_principal x) hstep hacc
    calc eval [x]
        = (α * T) * mnfTail x := by rw [hev_x, hev_pair]
      _ = α * ((T * s) * rs.prod) := by rw [htail_split, mul_assoc, mul_assoc]
      _ = α * ((M * s) * rs.prod) := by rw [truncMNF_mul_eq hMP hsM hs_le_M]
      _ = (α * M) * mnfTail x := by rw [htail_split, mul_assoc, mul_assoc]
      _ = (α * M) * (ω : O) ^ δ := by rw [htail_eq]
  · -- Case 2: `¬ EvalC3 [] x`.
    -- Step 2a: Show `tsBase 1 (mnfHead x) = [mnfHead x]` so `eval [x] = x`.
    have hts_head : tsBase 1 (mnfHead x) = [mnfHead x] := by
      rcases hα_le_head.eq_or_lt with hEq | hLt
      · rw [← hEq]; exact singleton_tsBase_eps hα hαH
      · have hge : α ^ ω ≤ mnfHead x := multPrincipal_ge_eps_pow_omega hα hheadP hheadM hLt
        have hno : ∀ γ < mnfHead x, IsEps γ → muBase 1 γ < mnfHead x := by
          intro γ hγlt hγE
          have hγα : γ ≤ α := le_of_not_gt fun hαlt =>
            (hhead_le_x.trans_lt hxE).not_ge ((nextEps_le_of_lt_eps hαlt hγE).trans hγlt.le)
          rcases hγα.lt_or_eq with hlt' | rfl
          · exact (hprior γ hlt' hγE).trans_lt hLt
          · exact hM_lt.trans_le hge
        exact tsBase_one_single_of_muBase_lt hheadP hheadM (hα1.trans hLt)
          (hhead_le_x.trans_lt hxI) hno
    have hF : evalFinalBlock [] x = [mnfHead x] := by
      have hprev : evalPrev [] x = 1 := by simp [evalPrev, evalBase_of_lt_infOp_one hxI]
      rw [evalFinalBlock, hprev, if_neg hx1.not_ge, if_neg hC3, hts_head]
    have hblocks : evalBlocks [] x = [([], [mnfHead x])] := by
      simp [evalBlocks, hF]
    have hstep : evalStep [x] = (none, x) := by
      change Wilken2021W25Evaluator.evalPlan [] x = (none, x)
      rw [Wilken2021W25Evaluator.evalPlan, if_neg (by simp [EvalC2]), if_neg hC3]
      simp [repairedFourth, evalPivot, hblocks]
    have hev_x : eval [x] = x := eval_stop_eq hxP hstep
    -- Step 2b: Show `(α * M) * ω ^ δ = x = α * ω ^ δ`, i.e. `M * ω ^ δ = ω ^ δ`.
    have hM_absorb : M * (ω : O) ^ δ = (ω : O) ^ δ := by
      rcases hα_le_head.eq_or_lt with hEq | hLt
      · have hhead_eq : mnfHead x = α := hEq.symm
        have htail_eq : mnfTail x = (ω : O) ^ δ := by
          have hm := mnf_split hxP
          rw [hhead_eq] at hm
          exact (isNormal_mul_right hα_pos).strictMono.injective hm
        have hlen : 1 < (mnfFactors x).length := by
          cases e : mnfFactors x with
          | nil => exact (hmnf_ne e).elim
          | cons q tl =>
            cases e2 : tl with
            | nil =>
              have hq : mnfHead x = q := by simp [mnfHead, e]
              have ht : mnfTail x = 1 := by simp [mnfTail, e, e2]
              have h1 : (ω : O) ^ δ = 1 := htail_eq.symm.trans ht
              have hgt : (1 : O) < (ω : O) ^ δ := by
                rw [← opow_zero (ω : O)]
                exact (isNormal_opow one_lt_omega0).strictMono hδ0
              exact (hgt.ne' h1).elim
            | cons s rs => simp
        obtain ⟨q, s, rs, hrs⟩ : ∃ q s rs, mnfFactors x = q :: s :: rs := by
          cases e : mnfFactors x with
          | nil => simp [e] at hlen
          | cons q tl =>
            cases e2 : tl with
            | nil => simp [e, e2] at hlen
            | cons s rs => exact ⟨q, s, rs, rfl⟩
        have hs_eq : evalSecond x = s := by simp [evalSecond, hrs]
        have hs_mem : s ∈ mnfFactors x := by rw [hrs]; simp
        obtain ⟨hsM, _⟩ := (mnf_normal x).2 s hs_mem
        have hM_lt_s : M < s := by
          by_contra hle
          push Not at hle
          apply hC3
          refine ⟨?_, hhead_eq.symm ▸ hα, hlen, ?_⟩
          · simp [evalPrev, evalBase_of_lt_infOp_one hxI, hhead_eq, hα1]
          · rw [hhead_eq, evalBase_of_lt_infOp_one hαI, hs_eq]
            exact hle
        have htail_split : mnfTail x = s * rs.prod := by simp [mnfTail, hrs]
        rw [← htail_eq, htail_split, ← mul_assoc, mul_absorb hsM hMP.2.bot_lt hM_lt_s]
      · have hge : α ^ ω ≤ x := (multPrincipal_ge_eps_pow_omega hα hheadP hheadM hLt).trans hhead_le_x
        have hpow_αw : α ^ ω = (ω : O) ^ (α * ω) := by
          conv_lhs => rw [← hα]; rw [← opow_mul]
        have hαw_le_add : α * ω ≤ α + δ := by
          rw [hpow_αw, ← hpow_eq] at hge
          exact (isNormal_opow one_lt_omega0).strictMono.le_iff_le.1 hge
        have hαw_le_δ : α * ω ≤ δ := by
          by_contra hlt
          push Not at hlt
          have hPαw : IsPrincipal (· + ·) (α * ω) := by
            have : (ω : O) ^ (α + 1) = α * ω := by rw [opow_add, opow_one, hα]
            exact this ▸ isPrincipal_add_omega0_opow (α + 1)
          have hα_lt_αw : α < α * ω := by
            simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 hα_pos
          exact hαw_le_add.not_gt (hPαw hα_lt_αw hlt)
        obtain ⟨m, hm⟩ := principal_eq_opow hMP.1 hMP.2
        have hm_lt : m < α * ω := by
          change M < α ^ ω at hM_lt
          rw [← hm, hpow_αw] at hM_lt
          exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 hM_lt
        have hm_add : m + δ = δ := by
          have hPαw : IsPrincipal (· + ·) (α * ω) := by
            have : (ω : O) ^ (α + 1) = α * ω := by rw [opow_add, opow_one, hα]
            exact this ▸ isPrincipal_add_omega0_opow (α + 1)
          have hm_lt_δ : m < δ := hm_lt.trans_le hαw_le_δ
          have hsub : δ = α * ω + (δ - α * ω) := (Ordinal.add_sub_cancel_of_le hαw_le_δ).symm
          have habs : m + α * ω = α * ω := hPαw.add_eq_right hm_lt
          conv_lhs => rw [hsub]
          rw [← add_assoc, habs, ← hsub]
        rw [← hm, ← opow_add, hm_add]
    rw [hev_x, mul_assoc, hM_absorb]

/-- On any nonweak epsilon band `(α, nextEps α)` where `lhVal α * ω = (α * muBase 1 α) * ω`,
every `ω`-power `α * ω ^ δ` (`0 < δ < nextEps α`) has exact `κ`-agreement and reduces
`ExactWall (α * ω ^ δ)` to `ExactWall (α + δ)`. -/
theorem band_exactWall_and_kappa_of_base {R : Rows} (hR : presents (· ≤ 2) false R)
    {α δ : O} (hα : IsEps α) (hαH : α ≤ towerID 1)
    (hM_lt : muBase 1 α < α ^ ω)
    (hprior : ∀ γ < α, IsEps γ → muBase 1 γ ≤ α)
    (hwall_mul : lhVal α * ω = (α * muBase 1 α) * ω)
    (hδ0 : 0 < δ) (hδE : δ < nextEps α) :
    kappaVal R (α * (ω : O) ^ δ) = fixedOps.kappa [] (α * (ω : O) ^ δ) ∧
    (ExactWall (α * (ω : O) ^ δ) ↔ ExactWall (α + δ)) := by
  have hαA : α < A := hαH.trans_lt towerID_one_lt_A
  have hαI : α < infOp 1 := eps_first_sector_bho_inf hαH
  have hpow_eq : (ω : O) ^ (α + δ) = α * (ω : O) ^ δ := by rw [opow_add, hα]
  have hα_lt_ad : α < α + δ := by simpa using (add_lt_add_iff_left α).2 hδ0
  have had_lt_next : α + δ < nextEps α :=
    (principal_of_eps (nextEps_isEps α)) (lt_nextEps α) hδE
  have hxP : IsAddPrincipal (α * (ω : O) ^ δ) := by
    rw [← hpow_eq]; exact ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  have hx1 : (1 : O) < α * (ω : O) ^ δ :=
    (one_lt_of_eps hα).trans (by
      have h1 : (1 : O) < (ω : O) ^ δ := by
        rw [← opow_zero (ω : O)]; exact (isNormal_opow one_lt_omega0).strictMono hδ0
      simpa only [mul_one] using mul_lt_mul_of_pos_left h1 (one_lt_of_eps hα).pos)
  have hxE : α * (ω : O) ^ δ < nextEps α := by
    rw [← hpow_eq, ← nextEps_isEps α]
    exact (isNormal_opow one_lt_omega0).strictMono had_lt_next
  have hxI : α * (ω : O) ^ δ < infOp 1 :=
    hxE.trans_le (nextEps_le_of_lt_eps hαI (opow_infOp (.inl rfl)))
  have hNE : ¬ IsEps (α * (ω : O) ^ δ) := fun he =>
    hxE.not_ge (nextEps_le_of_lt_eps (by
      have h1 : (1 : O) < (ω : O) ^ δ := by
        rw [← opow_zero (ω : O)]; exact (isNormal_opow one_lt_omega0).strictMono hδ0
      simpa only [mul_one] using mul_lt_mul_of_pos_left h1 (one_lt_of_eps hα).pos) he)
  have hδ_split : (ω : O) ^ δ = ω * (ω : O) ^ (δ - 1) := by
    have h1 : 1 + (δ - 1) = δ := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 hδ0)
    conv_lhs => rw [← h1, opow_add, opow_one]
  have hmul_eq : lhVal α * (ω : O) ^ δ = (α * muBase 1 α) * (ω : O) ^ δ := by
    rw [hδ_split, ← mul_assoc, hwall_mul, mul_assoc]
  have hnk : kappaVal R (α * (ω : O) ^ δ) = lhVal α * (ω : O) ^ δ :=
    kappaVal_mul_opow_eq hR hαA hα hδ0 hδE
  have hfk : fixedOps.kappa [] (α * (ω : O) ^ δ) = (α * muBase 1 α) * (ω : O) ^ δ :=
    eval_band_power_law hα hαH hM_lt hprior hδ0 hδE
  have hkap : kappaVal R (α * (ω : O) ^ δ) = fixedOps.kappa [] (α * (ω : O) ^ δ) := by
    rw [hnk, hmul_eq, hfk]
  have hlog : log ω (α * (ω : O) ^ δ) = α + δ := by
    rw [← hpow_eq, log_opow one_lt_omega0]
  have hnat : lhVal (α * (ω : O) ^ δ) = lhVal α * (ω : O) ^ δ + lhVal (α + δ) := by
    have h := lhVal_opow_eq_lhVal_mul_opow_sub_add hR hαA hα hα_lt_ad had_lt_next
    rwa [hpow_eq, Ordinal.add_sub_cancel] at h
  have hwil : (trackingPair [] (α * (ω : O) ^ δ)).total =
      fixedOps.kappa [] (α * (ω : O) ^ δ) + (trackingPair [] (α + δ)).total := by
    have h := (trackingPair_empty_nonEps_principal hxP hx1 hxI hNE).2
    rwa [← first_sector_fixed_kappa_eval hxP hxI, hlog] at h
  refine ⟨hkap, ?_⟩
  unfold ExactWall
  rw [hnat, hwil, hmul_eq, hfk]
  exact add_right_inj _

/-! ### Section 4: Global Reduction Below `Γ₀`, Unconditional `< ε_ω`, and Successor-Epsilon Bands -/

private theorem mul_omega_eq_of_sandwiched {A B : O} (hA : 0 < A)
    (hlo : A ≤ B) (hhi : B < A * ω) : B * ω = A * ω := by
  apply le_antisymm
  · conv_lhs => rw [← iSup_natCast, Ordinal.mul_iSup]
    refine Ordinal.iSup_le fun n => ?_
    obtain ⟨m, hm⟩ := lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt hA.ne').1 hhi)
    have hB_le : B ≤ A * ((m + 1 : ℕ) : O) := by
      have hsp := Ordinal.div_add_mod B A
      rw [hm] at hsp
      have hmod : B % A < A := Ordinal.mod_lt B hA.ne'
      calc B = A * (m : O) + B % A := hsp.symm
        _ ≤ A * (m : O) + A := add_le_add_right hmod.le _
        _ = A * ((m + 1 : ℕ) : O) := by rw [Nat.cast_succ, mul_add_one]
    calc B * (n : O) ≤ (A * ((m + 1 : ℕ) : O)) * (n : O) := mul_le_mul_left hB_le _
      _ = A * (((m + 1) * n : ℕ) : O) := by rw [mul_assoc, Ordinal.natCast_mul]
      _ ≤ A * ω := mul_le_mul_right (natCast_lt_omega0 _).le A
  · exact mul_le_mul_left hlo ω

private theorem empty_total_lt_eps {α y : O} (hαE : IsEps α) (hαH : α ≤ towerID 1)
    (hyα : y < α) : (trackingPair [] y).total < α := by
  have hyI : y < infOp 1 := hyα.trans (eps_first_sector_bho_inf hαH)
  have hcap : y ≤ (Stack.unit : Stack primaryBlock).cap := by
    change y ≤ infOp primaryBlock.floor; rw [primary_floor]; exact hyI.le
  have hins : y < infOp (Stack.unit : Stack primaryBlock).base := by
    change y < infOp primaryBlock.floor; rw [primary_floor]; exact hyI
  let U : State primaryBlock := ⟨.unit, y, trivial, hcap, hins⟩
  have hfull : U.stack.fullRefs = [] := by
    simp [U, primaryBlock, Stack.fullRefs, Stack.refs, segPrefix]
  have hp : trackingPair [] y = localCountableFix U := by
    have H := public_pair_from_any_state U; rwa [hfull] at H
  have hF : U.stack.base < α := by
    change primaryBlock.floor < α; rw [primary_floor]; exact one_lt_of_eps hαE
  obtain ⟨hκ, hdp⟩ :=
    DotWilkenBridgeDepthCone.local_kappa_depth_below primary_floor hαE hαH U hyα hF
  rw [hp]
  exact (principal_of_eps hαE) hκ hdp

/-- For every epsilon ordinal `α < Γ₀`, the repaired-Wilken wall satisfies
`(trackingPair [] α).total * ω = (α * muBase 1 α) * ω`. -/
theorem gamma0_eps_repaired_wall_mul_omega {α : O} (hαΓ : α < Γ₀) (hαE : IsEps α) :
    (trackingPair [] α).total * ω = (α * muBase 1 α) * ω := by
  obtain ⟨γ, hγΓ, hγpos, t, hαeq, hM, _, hwall⟩ :=
    WilkenBridgeAllEpsBelowGamma0Walls.all_eps_below_gamma0_repaired_global_wall hαΓ hαE
  have hαH : α ≤ towerID 1 := hαΓ.le.trans gamma0_le_towerID_one
  have hαpos : 0 < α := (one_lt_of_eps hαE).pos
  have hMpos : 0 < muBase 1 α := hM ▸ opow_pos γ omega0_pos
  have hlo : α * muBase 1 α ≤ (trackingPair [] α).total := by
    rw [hwall, hM]
    exact le_self_add.trans (le_self_add.trans le_self_add)
  have hγα : γ < α := by
    rw [hαeq]
    exact (HeightThetaGammaZero.lt_veblen_zero_of_lt_gamma0 hγΓ).trans_le
      (veblen_le_veblen_iff_right.2 zero_le)
  have hlast_lt : lastExp γ < α := (lastExp_le_self γ).trans_lt hγα
  have hzeta_lt : zetaDeg stdΩ α < α :=
    (WilkenBridgeAllEpsBelowGamma0Walls.zetaDeg_lt_shifted_veblen hγpos hγΓ (hαeq ▸ hαΓ)).2 |>
      fun h => hαeq.symm ▸ h
  have hTlast : (trackingPair [] (lastExp γ)).total < α :=
    global_trackingPair_total_lt_eps hαE hαH hlast_lt
  have hTzeta : (trackingPair [] (zetaDeg stdΩ α)).total < α :=
    global_trackingPair_total_lt_eps hαE hαH hzeta_lt
  have hM_gt1 : (1 : O) < (ω : O) ^ γ := by
    rw [← opow_zero (ω : O)]; exact (isNormal_opow one_lt_omega0).strictMono hγpos
  have hα_lt_αM : α < α * (ω : O) ^ γ := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hM_gt1 hαpos
  have hαγ_le : α * γ ≤ α * (ω : O) ^ γ :=
    mul_le_mul_right (right_le_opow γ one_lt_omega0) α
  have hhi : (trackingPair [] α).total < (α * muBase 1 α) * ω := by
    rw [hwall, hM]
    have hP : IsPrincipal (· + ·) (α * (ω : O) ^ γ) := by
      have : (ω : O) ^ (α + γ) = α * (ω : O) ^ γ := by rw [opow_add, hαE]
      exact this ▸ isPrincipal_add_omega0_opow _
    have htail : (trackingPair [] (lastExp γ)).total + (trackingPair [] (zetaDeg stdΩ α)).total <
        α * (ω : O) ^ γ :=
      hP (hTlast.trans hα_lt_αM) (hTzeta.trans hα_lt_αM)
    have h1 : α * (ω : O) ^ γ + α * γ ≤ α * (ω : O) ^ γ + α * (ω : O) ^ γ :=
      add_le_add_right hαγ_le _
    calc α * (ω : O) ^ γ + α * γ + (trackingPair [] (lastExp γ)).total +
            (trackingPair [] (zetaDeg stdΩ α)).total
        = α * (ω : O) ^ γ + α * γ +
            ((trackingPair [] (lastExp γ)).total + (trackingPair [] (zetaDeg stdΩ α)).total) := by
          rw [add_assoc]
      _ < α * (ω : O) ^ γ + α * γ + α * (ω : O) ^ γ := (add_lt_add_iff_left _).2 htail
      _ ≤ α * (ω : O) ^ γ + α * (ω : O) ^ γ + α * (ω : O) ^ γ := add_le_add_left h1 _
      _ = (α * (ω : O) ^ γ) * (3 : ℕ) := by
          rw [show ((3 : ℕ) : O) = 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_one]
      _ < (α * (ω : O) ^ γ) * ω :=
          mul_lt_mul_of_pos_left (natCast_lt_omega0 3) (mul_pos hαpos (opow_pos γ omega0_pos))
  exact mul_omega_eq_of_sandwiched (mul_pos hαpos hMpos) hlo hhi

private theorem muBase_lt_self_of_lt_gamma0 {R : Rows} (hR : presents (· ≤ 2) false R)
    {γ : O} (hγΓ : γ < Γ₀) (hγE : IsEps γ) : muBase 1 γ < γ :=
  let H := all_eps_below_gamma0_bridge hR hγΓ hγE
  H.2.2.1.trans_lt H.2.2.2.1

/-- For every non-epsilon ordinal `x < Γ₀`, if `ExactWall y` holds for all `y < x`, then
`ExactWall x` and `kappaVal R x = fixedOps.kappa [] x` hold as well. -/
theorem nonEps_step_below_gamma0 {R : Rows} (hR : presents (· ≤ 2) false R)
    {x : O} (hxΓ : x < Γ₀) (hNE : ¬ IsEps x)
    (hprev : ∀ y < x, ExactWall y)
    (hprevK : ∀ y < x, kappaVal R y = fixedOps.kappa [] y) :
    kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x := by
  have hxH : x < towerID 1 := hxΓ.trans_le gamma0_le_towerID_one
  have hxA : x < A := hxH.trans towerID_one_lt_A
  have hxI : x < infOp 1 := eps_first_sector_bho_inf hxH.le
  have hxω₁ : x < ω₁ := lt_omega1_of_lt_infOp_one hxI
  by_cases hx0 : x < ε₀
  · exact below_eps0_exactWall_and_kappa hR hx0
  push Not at hx0
  have hz : x ≠ 0 := (zero_lt_one.trans (one_lt_omega0.trans (omega0_lt_epsilon 0))).trans_le hx0 |>.ne'
  by_cases hP : IsAddPrincipal x
  · -- `ε₀ ≤ x < Γ₀`, `IsAddPrincipal x`, `¬ IsEps x`.
    -- Let `α = sSup {e | IsEps e ∧ e < x}`; since `¬ IsEps x`, `α` is an epsilon `< x` and `x < nextEps α`.
    let S : Set O := {e : O | IsEps e ∧ e < x}
    have hS_ne : S.Nonempty := by
      refine ⟨ε₀, omega0_opow_epsilon 0, hx0.lt_of_ne ?_⟩
      intro heq
      exact hNE (heq ▸ omega0_opow_epsilon 0)
    have hS_bdd : BddAbove S := ⟨x, fun _ h => h.2.le⟩
    let α : O := sSup S
    have hα_le : α ≤ x := csSup_le hS_ne fun _ h => h.2.le
    have hαE : IsEps α := by
      -- Supremum of a nonempty set of epsilon ordinals is an epsilon ordinal!
      apply le_antisymm _ (right_le_opow α one_lt_omega0)
      by_cases hlim : IsSuccLimit α
      · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
        refine Ordinal.iSup_le fun z => ?_
        obtain ⟨e, heS, hze⟩ := (lt_csSup_iff hS_bdd hS_ne).1 z.2
        exact (((isNormal_opow one_lt_omega0).strictMono hze).trans_eq heS.1).le.trans
          (le_csSup hS_bdd heS)
      · -- If `α` is not a limit, `α ∈ S` directly since every element of `S` is a limit!
        have hα_pos : 0 < α :=
          (one_lt_of_eps (omega0_opow_epsilon 0)).pos.trans_le
            (le_csSup hS_bdd ⟨omega0_opow_epsilon 0, hx0.lt_of_ne fun heq =>
              hNE (heq ▸ omega0_opow_epsilon 0)⟩)
        rw [Ordinal.isSuccLimit_iff, Order.IsSuccPrelimit] at hlim
        push Not at hlim
        obtain ⟨β, hβcov⟩ := hlim hα_pos.ne'
        obtain ⟨e, heS, hβe⟩ := (lt_csSup_iff hS_bdd hS_ne).1 hβcov.lt
        have he_eq : e = α := le_antisymm (le_csSup hS_bdd heS) (hβcov.ge_of_gt hβe)
        exact he_eq ▸ heS.1.le
    have hαx : α < x := hα_le.lt_of_ne fun e => hNE (e ▸ hαE)
    have hxE : x < nextEps α := by
      by_contra hge
      push Not at hge
      have hne_eq : nextEps α ≠ x := fun e => hNE (e ▸ nextEps_isEps α)
      have hlt : nextEps α < x := hge.lt_of_ne hne_eq
      exact (lt_nextEps α).not_ge (le_csSup hS_bdd ⟨nextEps_isEps α, hlt⟩)
    have hαΓ : α < Γ₀ := hαx.trans hxΓ
    have hαH : α ≤ towerID 1 := hαΓ.le.trans gamma0_le_towerID_one
    obtain ⟨β, hβ⟩ := principal_eq_opow hP.1 hP.2
    have hαβ : α < β := by
      have : (ω : O) ^ α < (ω : O) ^ β := by rw [hαE, hβ]; exact hαx
      exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 this
    let δ : O := β - α
    have hδ0 : 0 < δ := pos_iff_ne_zero.2 fun e => hαβ.not_ge (Ordinal.sub_eq_zero_iff_le.1 e)
    have hαd : α + δ = β := Ordinal.add_sub_cancel_of_le hαβ.le
    have hβx : β < x := by
      have hle : β ≤ x := hβ ▸ right_le_opow β one_lt_omega0
      exact hle.lt_of_ne fun e => hNE (by unfold IsEps; exact e ▸ hβ)
    have hδE : δ < nextEps α := (Ordinal.sub_le_self β α).trans_lt (hβx.trans hxE)
    have hx_eq : α * (ω : O) ^ δ = x := by rw [← hαE, ← opow_add, hαd, hβ]
    have hM_lt : muBase 1 α < α ^ ω :=
      (muBase_lt_self_of_lt_gamma0 hR hαΓ hαE).trans
        (by simpa only [opow_one] using (isNormal_opow (one_lt_of_eps hαE)).strictMono one_lt_omega0)
    have hprior : ∀ γ < α, IsEps γ → muBase 1 γ ≤ α := fun γ hγα hγE =>
      (muBase_lt_self_of_lt_gamma0 hR (hγα.trans hαΓ) hγE).le.trans hγα.le
    have hwall_mul : lhVal α * ω = (α * muBase 1 α) * ω := by
      rw [hprev α hαx]
      exact gamma0_eps_repaired_wall_mul_omega hαΓ hαE
    have hband := band_exactWall_and_kappa_of_base hR hαE hαH hM_lt hprior hwall_mul hδ0 hδE
    rw [hx_eq, hαd] at hband
    exact ⟨hband.1, hband.2.2 (hprev β hβx)⟩
  · -- Decomposable `x = a + z`
    let a : O := (ω : O) ^ log ω x
    let z : O := x - a
    have haP : IsAddPrincipal a := ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
    have hax_le : a ≤ x := opow_log_le_self ω hz
    have hax : a < x := hax_le.lt_of_ne fun e => hP (e ▸ haP)
    have hzpos : 0 < z := pos_iff_ne_zero.2 fun e => hax.not_ge (Ordinal.sub_eq_zero_iff_le.1 e)
    have hsum : a + z = x := Ordinal.add_sub_cancel_of_le hax_le
    have hupper : a + z < a * ω := by
      rw [hsum]
      change x < (ω : O) ^ log ω x * ω
      simpa only [opow_succ] using lt_opow_succ_log_self one_lt_omega0 x
    have hzx : z < x := by
      have hle : z ≤ x := hsum ▸ le_add_self
      exact hle.lt_of_ne fun e =>
        (hsum ▸ hupper).not_ge (Ordinal.add_eq_right_iff_mul_omega0_le.1 (e ▸ hsum))
    have htr := trackingPair_empty_add_principal_band haP hzpos hupper (hsum.symm ▸ hxω₁)
    have hwall : ExactWall x := by
      unfold ExactWall
      rw [← hsum, lhVal_add (hax.trans hxA) (hzx.trans hxA), htr.2, hprev a hax, hprev z hzx]
    have hkap : kappaVal R x = fixedOps.kappa [] x := by
      have hnk : kappaVal R (a + z) = lhVal a + kappaVal R z :=
        kappaVal_add hR (hax.trans hxA) (hzx.trans hxA) hzpos
      have hfk : fixedOps.kappa [] (a + z) = (trackingPair [] a).total + fixedOps.kappa [] z :=
        congrArg Prod.fst htr.1
      rw [← hsum, hnk, hfk, hprev a hax, hprevK z hzx]
    exact ⟨hkap, hwall⟩

/-- **Global reduction below `Γ₀` to limit epsilon ordinals**:
for any `b ≤ Γ₀`, `ExactWall x` and `kappaVal R x = fixedOps.kappa [] x` hold for ALL ordinals
`x < b` if and only if `ExactWall α` holds for every LIMIT epsilon ordinal `α < b`
(neither non-epsilon ordinals nor successor epsilon ordinals need to be checked). -/
theorem all_walls_below_gamma0_iff_limit_eps {R : Rows} (hR : presents (· ≤ 2) false R)
    {b : O} (hbΓ : b ≤ Γ₀) :
    (∀ x < b, kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x) ↔
    (∀ α < b, IsEps α → (∀ c, α ≠ nextEps c) → ExactWall α) := by
  constructor
  · intro H α hα _ _
    exact (H α hα).2
  · intro H x
    induction x using Ordinal.lt_wf.induction with
    | h x ih =>
      intro hxb
      have hxΓ : x < Γ₀ := hxb.trans_le hbΓ
      by_cases hE : IsEps x
      · by_cases hsucc : ∃ c, x = nextEps c
        · obtain ⟨c, rfl⟩ := hsucc
          have hcH : c < towerID 1 :=
            (lt_nextEps c).trans (hxΓ.trans_le gamma0_le_towerID_one)
          have hcmp := nextEps_full_repaired_comparison hR hcH
          exact ⟨hcmp.1, hcmp.2.2.2.2.2.1⟩
        · push Not at hsucc
          have hK := (all_eps_below_gamma0_bridge hR hxΓ hE).1
          exact ⟨hK, H x hxb hE hsucc⟩
      · exact nonEps_step_below_gamma0 hR hxΓ hE
          (fun y hy => (ih y hy (hy.trans hxb)).2)
          (fun y hy => (ih y hy (hy.trans hxb)).1)

/-- **Unconditional full-segment agreement below `ε_ω`**:
for EVERY ordinal `x < ε_ ω` (every principal and non-principal ordinal alike),
`kappaVal R x = fixedOps.kappa [] x` and `ExactWall x` (`lhVal x = (trackingPair [] x).total`). -/
theorem below_eps_omega_unconditional {R : Rows} (hR : presents (· ≤ 2) false R)
    {x : O} (hx : x < ε_ ω) :
    kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x := by
  have hεωΓ : (ε_ ω : O) ≤ Γ₀ := by
    rw [show (ε_ ω : O) = veblen 1 ω from (HeightThetaGammaZero.veblen_one_eq_epsilon ω).symm]
    exact (HeightThetaGammaZero.veblen_lt_gamma0_of_lt
      (one_lt_omega0.trans omega0_lt_gamma0_local) omega0_lt_gamma0_local).le
  refine (all_walls_below_gamma0_iff_limit_eps hR hεωΓ).2 (fun α hα hαE hnot_succ => ?_) x hx
  exfalso
  obtain ⟨ξ, hξ⟩ : ∃ ξ, α = veblen 1 ξ := by
    have hm : α ∈ Set.range (veblen 1) := by
      rw [mem_range_veblen one_ne_zero]
      intro b hb
      have eb : b = 0 := Order.lt_one_iff.mp hb
      subst b
      simpa [veblen_zero] using (show (ω : O) ^ α = α from hαE)
    obtain ⟨ξ, hξ⟩ := hm
    exact ⟨ξ, hξ.symm⟩
  have hξω : ξ < ω := by
    rw [hξ, ← HeightThetaGammaZero.veblen_one_eq_epsilon] at hα
    exact (isNormal_veblen 1).strictMono.lt_iff_lt.1 hα
  obtain ⟨n, rfl⟩ := lt_omega0.1 hξω
  cases n with
  | zero =>
    exact hnot_succ 0 (hξ.trans ((HeightThetaGammaZero.veblen_one_eq_epsilon 0).trans
      (by simpa using eps0_eq_nextEps_zero)))
  | succ m =>
    apply hnot_succ (veblen 1 (m : O))
    rw [hξ]
    apply le_antisymm
    · have hm_lt : veblen 1 (m : O) < nextEps (veblen 1 (m : O)) := lt_nextEps _
      have hne_mem : nextEps (veblen 1 (m : O)) ∈ Set.range (veblen 1) := by
        rw [mem_range_veblen one_ne_zero]
        intro b hb
        have eb : b = 0 := Order.lt_one_iff.mp hb
        subst b
        simpa [veblen_zero] using nextEps_isEps (veblen 1 (m : O))
      obtain ⟨ζ, hζ⟩ := hne_mem
      have hmζ : (m : O) < ζ := (isNormal_veblen 1).strictMono.lt_iff_lt.1 (hζ.symm ▸ hm_lt)
      have hsucc_le : ((m + 1 : ℕ) : O) ≤ ζ := by
        rw [Nat.cast_succ]
        exact Order.add_one_le_iff.2 hmζ
      rw [← hζ]
      exact (isNormal_veblen 1).monotone hsucc_le
    · exact nextEps_le_of_lt_eps
        ((isNormal_veblen 1).strictMono (by rw [Nat.cast_succ]; exact lt_add_one (m : O)))
        (by rw [HeightThetaGammaZero.veblen_one_eq_epsilon]; exact omega0_opow_epsilon _)

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaMul2 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 2 .zero, by decide⟩
private def nOmegaMul2End : NONote := ⟨.oadd (.oadd .zero 1 .zero) 2 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaSq : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 .zero, by decide⟩
private def nOmegaSqEnd : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero), by decide⟩
private def nPowOmega : NONote := ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 .zero, by decide⟩
private def nPowOmegaEnd : NONote :=
  ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 (.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero)),
    by decide⟩
private def nPowOmegaSq : NONote := ⟨.oadd (.oadd (.oadd .zero 2 .zero) 1 .zero) 1 .zero, by decide⟩
private def nPowOmegaSqEnd : NONote :=
  ⟨.oadd (.oadd (.oadd .zero 2 .zero) 1 .zero) 1 (.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero)),
    by decide⟩

/-- `< ε₀` kernel check: `endpoint (ω * 2) = ω * 2 + 1` (additive band split: `lhVal ω + lhVal ω`). -/
theorem r1_omega_mul_2 :
    endpoint nOmegaMul2.val = nOmegaMul2End.val ∧
    intervalCheck nOmegaMul2 nOmegaMul2End = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω ^ 2) = ω ^ 2 + 2`. -/
theorem r1_omega_sq :
    endpoint nOmegaSq.val = nOmegaSqEnd.val ∧
    intervalCheck nOmegaSq nOmegaSqEnd = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω ^ ω) = ω ^ ω + ω + 1`. -/
theorem r1_pow_omega :
    endpoint nPowOmega.val = nPowOmegaEnd.val ∧
    intervalCheck nPowOmega nPowOmegaEnd = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω ^ (ω ^ 2)) = ω ^ (ω ^ 2) + ω ^ 2 + 2`. -/
theorem r1_pow_omega_sq :
    endpoint nPowOmegaSq.val = nPowOmegaSqEnd.val ∧
    intervalCheck nPowOmegaSq nPowOmegaSqEnd = true := by decide

end R1CalculatorChecks

end
end LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction

#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.trackingPair_empty_add_principal_band
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.trackingPair_empty_nonEps_principal
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.exactWall_and_kappa_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.eval_singleton_below_eps0
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.below_eps0_exactWall_and_kappa
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.truncMNF_mul_eq
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.truncMNF_props
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.tsBase_one_single_of_muBase_lt
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.eval_band_power_law
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.band_exactWall_and_kappa_of_base
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.gamma0_eps_repaired_wall_mul_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.nonEps_step_below_gamma0
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.all_walls_below_gamma0_iff_limit_eps
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.below_eps_omega_unconditional
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.r1_omega_mul_2
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.r1_omega_sq
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.r1_pow_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgeNonEpsWallReduction.r1_pow_omega_sq
