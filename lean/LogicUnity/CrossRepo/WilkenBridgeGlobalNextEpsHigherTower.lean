import LogicUnity.CrossRepo.HeightChainUpperExact
import LogicUnity.CrossRepo.HeightWilkenTraceHeight
import LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
import LogicUnity.CrossRepo.HeightAllLevelTowerBridge
import LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall
import LogicUnity.CrossRepo.DotWilkenBridgeBHOKappaJump
import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand
import LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu
import R1Calculator

/-!
# WILKEN-BRIDGE: Global Successor-Epsilon `μ`/`ν`/`λ` Bridge Across the Entire Pure-`R₂` Core `A = C = W = oneInf stdΩ` and Higher-Tower `towerID (n + 2)` `nextEps`-Orbit Separation

Advances `ROADMAP.md` Queue (`WILKEN-BRIDGE`) globally across the entire pure-`R₂` core
`oneInf stdΩ = A = coreBound` (combining `HeightChainUpper.answer` and
`HeightWilkenTrace.C_eq_W` with Wilken's `muOp`/`argD` normal form and repaired-Wilken `fixedOps`):

1. **Global Relative Base-`τ` Successor-Epsilon `argD`, `muBase`, and `lambdaOp` (`∀ τ ∈ E₁`):**
   - `nextEps_lt_oneInf_baseΩ`: for every Wilken base `τ ∈ E₁` and every `α < oneInf (baseΩ τ)`,
     `nextEps α < oneInf (baseΩ τ)`.
   - `argD_baseΩ_nextEps`: for every `τ ∈ E₁` and every `α < oneInf (baseΩ τ)` with
     `τ < nextEps α`, `argD (baseΩ τ) (nextEps α) = baseΩ τ 1`.
   - `muBase_nextEps_eq_omega`: for every `τ ∈ E₁` and every `α < oneInf (baseΩ τ)` with
     `τ < nextEps α`, `muBase τ (nextEps α) = ω`.
   - `lambdaOp_nextEps_eq`: for every `τ ∈ E₁` and every `α < oneInf (baseΩ τ)` with
     `τ < nextEps α`, `iotaT (baseΩ τ) (baseΩ (nextEps α)) (argD (baseΩ τ) (nextEps α)) = nextEps α`
     and `lambdaOp (baseΩ τ) (baseΩ (nextEps α)) (nextEps α) = nextEps α + zetaDeg (baseΩ τ) (nextEps α)`.

2. **Global Base-1 Successor-Epsilon `μ`-Bridge Across the Entire Pure-`R₂` Core `A = C = W = oneInf stdΩ`:**
   - `global_nextEps_mu_bridge`: for every `R` presenting `(· ≤ 2)` and every `α < oneInf stdΩ`,
     `nextEps α < oneInf stdΩ`, `muVal R (nextEps α) = ω`, `muBase 1 (nextEps α) = ω`, and
     `muVal R (nextEps α) = muBase 1 (nextEps α)`.
   - `global_nextEps_eps_kappa_log_lt_W`: for every epsilon `α < oneInf stdΩ`,
     `kappaVal R (nextEps α) = (nextEps α) ^ (Ordinal.log (nextEps α) (lhVal α) + 1)` and
     `Ordinal.log (nextEps α) (lhVal α) < oneInf stdΩ`.

3. **Global Native & Repaired-Wilken `ν`-Evaluation on `[0, ω]` for EVERY Successor Epsilon Below `oneInf stdΩ`:**
   - `native_nuVal_nextEps_nat` & `native_nuVal_nextEps_omega`: for every `α < oneInf stdΩ`,
     `nuVal R (nextEps α) (m : ℕ) = kappaVal R (nextEps α) * ((m + 1 : ℕ) : O)` and
     `nuVal R (nextEps α) ω = kappaVal R (nextEps α) * ω`.
   - `fixedOps_nu_eps_nat` & `fixedOps_nu_eps_omega`: for every `IsEps e` with `e < infOp 1`,
     `fixedOps.nu [e] (m : ℕ) = fixedOps.kappa [] e * ((m + 1 : ℕ) : O)` and
     `fixedOps.nu [e] ω = fixedOps.kappa [] e * ω`.
   - `global_nextEps_nu_iff_kappa`: for every `α < oneInf stdΩ`,
     `(∀ ξ ≤ ω, nuVal R (nextEps α) ξ = fixedOps.nu [nextEps α] ξ) ↔ kappaVal R (nextEps α) = fixedOps.kappa [] (nextEps α)`.

4. **All-Level Tower `towerID n` (`n : ℕ`) Unconditional Bridge and Higher-Tower `towerID (n + 2)` `nextEps`-Orbit Separation:**
   - `towerID_all_level_unconditional_bridge`: cofinal in `oneInf stdΩ = A = coreBound`,
     collecting exact `lhVal (towerID n) = chainValue (n + 2)`, `muVal R (towerID (n + 1))`,
     `muBase 1 (towerID (n + 1))`, `kappaVal R (nextEps (towerID n))`, and cofinal supremum.
   - `higher_tower_nextEps_orbit_mu_agrees_kappa_jumps`: for every `n, k : ℕ`, at
     `a := towerID (n + 2)` and `e := nextEps^[k + 1] a`, `e < muVal R a`, `e < muBase 1 a`,
     `e < chainValue (n + 4) < kappaVal R e`, and `e * e ≤ kappaVal R e` (so `kappaVal R`
     stays strictly above the identity on the entire finite `nextEps`-orbit, contrasting with
     `BHO = towerID 1`), while `muVal R e = ω = muBase 1 e` still holds unconditionally.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeGlobalNextEpsHigherTower

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight (towerID nativeChainIndex nativeChainIndex_lt_A towerID_lt_W towerID_eq_thetaSup)
open DotLinkSixCanonicalChains (firstIndex native_mu_eq_first_relative_index)
open HeightChainUpper (index answer)
open HeightWilkenTrace (C_eq_W A_eq_C chain_lt_W)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightStopsUniformNextEpsLaw
  (kappaVal_nextEps_unconditional kappaVal_nextEps_quadratic_gap
   kappaVal_nextEps_nativeChainIndex_eq answer_eq_coreBound_iff_forall_eps_log_lt
   iSup_nextEps_nativeChainIndex_opow_eq_coreBound)
open HeightAllLevelTowerBridge
  (addIndec_of_isE1 nativeChainIndex_succ_gt_finite_epsilon_ladder)
open HeightRelBaseWilkenMuTower (relTowerID relTowerID_one_eq_towerID muBase_relTowerID_succ)
open HeightWilkenRelativeTowerBridge (isEpsLimit_thetaSup_baseΩ_succ)
open HeightRichWilkenMuTowerExact (muBase_one_towerID_succ)
open HeightTowerLocChains (isEps_thetaSup)
open AnswerCoreChainFixed (lhVal_nativeChainIndex)
open DotWilkenBridgeNativeMu (pureMu_eq_omega_at_nextEps)
open DotWilkenBridgeRepairedLowRho (fixed_singleton_fullNu)
open DotWilkenBridgePrincipalGridBound (first_sector_fixed_kappa_eval)
open RnKappaRecursion (kappaVal lhVal lhVal_lt_kappaVal_of_lt kappaVal_lt_coreBound)
open RnCarlsonRow2Recurrence
  (muVal nuVal lh2 nuVal_zero lh2_nuVal_zero nuVal_succ_eq_lh2_add_kappa
   lh2_nuVal_succ_eq_self nuVal_isLimit_eq_iSup nuVal_mem_nuSet nuVal_lt_nuVal_iff)
open RnChainVeblenCube (chainValue)
open Wilken2021W22Witness (theta0_data)
open Wilken2021W26PrincipalComponents (eval nuPrincipal nu_fiber first_segment_image)
open Wilken2021W29FirstLocalNu (nuFinite nuFinite_eq)
open Wilken2021W37FullLocalNu (fullNu fullNu_zero fullNu_successor fullNu_principal queried depthOffset dualAt)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps)

noncomputable section

/-! ### 1. Global Relative Base-`τ` Successor-Epsilon `argD`, `muBase`, and `lambdaOp` (`∀ τ ∈ E₁`) -/

section RelativeNextEps

private theorem Omega1_term {Ω : ℕ → O} (L : Ladder Ω) : TLim Ω 1 (Ω 1) := by
  rw [← thetaLim_zero L 1]
  exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))

private theorem Omega1_term0 {Ω : ℕ → O} (L : Ladder Ω) : TLim Ω 0 (Ω 1) := by
  rw [← thetaLim_zero L 1]
  exact .high (by decide) (L.pos 3) (.lowΩ (L.pos 0))

private theorem nextEps_le_thetaLim_Omega1_add {Ω : ℕ → O} (L : Ladder Ω) {α : O}
    (hα : α < oneInf Ω) :
    let z := thetaLim Ω 0 (Ω 1 + α)
    Ω 1 + α < thetaLimSup Ω 1 ∧ IsEps z ∧ α < z ∧ z < oneInf Ω ∧ nextEps α ≤ z := by
  have hα1 : α < Ω 1 := hα.trans (oneInf_lt L)
  have hαT : TLim Ω 0 α := (TLim_zero_iff_lt_oneInf L hα1).2 hα
  have hdom : Ω 1 + α < thetaLimSup Ω 1 :=
    dom_add L (Omega1_term L) hα1 (L.principal 2 (L.lt_succ 1) (hα1.trans (L.lt_succ 1)))
  have hT_sum : TLim Ω 0 (Ω 1 + α) :=
    TLim.add (Omega1_term0 L) hαT
  have hdata := theta0_data L hdom hT_sum
  have hzeps : IsEps (thetaLim Ω 0 (Ω 1 + α)) := ((thetaLim_epsilon_iff L hdom).2 le_self_add).1
  have hα_lt : α < thetaLim Ω 0 (Ω 1 + α) := lt_thetaLim_add L (dvd_refl (Ω 1)) hα1 hdom
  exact ⟨hdom, hzeps, hα_lt, hdata.2, nextEps_le_of_lt_eps hα_lt hzeps⟩

/-- For every Wilken base `τ ∈ E₁`, `oneInf (baseΩ τ)` is closed under `nextEps`. -/
theorem nextEps_lt_oneInf_baseΩ {τ : O} (hτ : IsE1 τ) {α : O}
    (hα : α < oneInf (baseΩ τ)) : nextEps α < oneInf (baseΩ τ) := by
  have h := nextEps_le_thetaLim_Omega1_add (baseLadder hτ) hα
  exact h.2.2.2.2.trans_lt h.2.2.2.1

/-- For every Wilken base `τ ∈ E₁` and every `α < oneInf (baseΩ τ)` with `τ < nextEps α`,
`argD (baseΩ τ) (nextEps α) = baseΩ τ 1`. -/
theorem argD_baseΩ_nextEps {τ : O} (hτ : IsE1 τ) {α : O}
    (hα : α < oneInf (baseΩ τ)) (hlo : τ < nextEps α) :
    argD (baseΩ τ) (nextEps α) = baseΩ τ 1 := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  let e := nextEps α
  have hstep := nextEps_le_thetaLim_Omega1_add L hα
  have heI : e < oneInf Ω := hstep.2.2.2.2.trans_lt hstep.2.2.2.1
  have he1 : e < Ω 1 := heI.trans (oneInf_lt L)
  have heEps : IsEps e := nextEps_isEps α
  have hlo' : Ω 0 < e := by change baseΩ τ 0 < e; rw [baseΩ_zero]; exact hlo
  have heTheta : IsTheta0 Ω e :=
    ⟨(TLim_zero_iff_lt_oneInf L he1).2 heI, principal_of_eps heEps, hlo'.le, he1⟩
  obtain ⟨harg0_dom, -, he_eq⟩ := heTheta.spec L
  have hge_Ω1 : Ω 1 ≤ arg0 Ω e :=
    (thetaLim_epsilon_iff L harg0_dom).1 ⟨he_eq.symm ▸ heEps, he_eq.symm ▸ hlo'⟩
  have hlt_2Ω1 : arg0 Ω e < Ω 1 * 2 := by
    by_contra hge
    push Not at hge
    have hα1 : α < Ω 1 := hα.trans (oneInf_lt L)
    have hsum_lt : Ω 1 + α < arg0 Ω e := by
      calc Ω 1 + α < Ω 1 + Ω 1 := (add_lt_add_iff_left (Ω 1)).2 hα1
        _ = Ω 1 * 2 := by rw [← one_add_one_eq_two, mul_add, mul_one]
        _ ≤ arg0 Ω e := hge
    have hstar : starLim Ω 0 (Ω 1 + α) < e := by
      have hs := starLim_add_low L (Omega1_term L) hα1
      rw [starLim_Omega1 L, zero_max] at hs
      exact hs.trans_lt (lt_nextEps α)
    have hlt_e : thetaLim Ω 0 (Ω 1 + α) < e := by
      rw [← he_eq]
      exact thetaLim_lt_of_lt L hstep.1 harg0_dom hsum_lt (he_eq.symm ▸ hstar)
    exact hlt_e.not_ge hstep.2.2.2.2
  have hdvd : Ω 1 ∣ argD Ω e := lvl_dvd 0 (arg0 Ω e)
  have hargD_le : argD Ω e ≤ arg0 Ω e := by
    rw [← argD_add_argE (Ω := Ω) e]
    exact le_self_add
  have hargD_ge : Ω 1 ≤ argD Ω e := by
    obtain ⟨q, hq⟩ := hdvd
    by_contra hlt
    push Not at hlt
    have hq0 : q = 0 := by
      by_contra hne
      have h1 : (1 : O) ≤ q := Order.one_le_iff_ne_zero.2 hne
      have hge1 : Ω 1 ≤ argD Ω e := by
        calc Ω 1 = Ω 1 * 1 := (mul_one _).symm
          _ ≤ Ω 1 * q := (Ordinal.isNormal_mul_right (L.pos 1)).monotone h1
          _ = argD Ω e := hq.symm
      exact hlt.not_ge hge1
    have hd0 : argD Ω e = 0 := by rw [hq, hq0, mul_zero]
    have hrem : arg0 Ω e < Ω 1 := by
      rw [← argD_add_argE (Ω := Ω) e, hd0, zero_add]
      exact Ordinal.mod_lt _ (L.pos 1).ne'
    exact hrem.not_ge hge_Ω1
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : (1 : O) ≤ q := by
    by_contra hlt
    have hq0 : q = 0 := Order.lt_one_iff.1 (not_le.1 hlt)
    rw [hq0, mul_zero] at hq
    exact (L.pos 1).not_ge (hq ▸ hargD_ge)
  have hq_lt2 : q < 2 := by
    by_contra hge
    push Not at hge
    have h2 : Ω 1 * 2 ≤ argD Ω e := by
      rw [hq]; exact (Ordinal.isNormal_mul_right (L.pos 1)).monotone hge
    exact hlt_2Ω1.not_ge (h2.trans hargD_le)
  have hq_eq1 : q = 1 := le_antisymm (Order.lt_succ_iff.1 (by simpa using hq_lt2)) hq1
  rw [hq, hq_eq1, mul_one]

/-- **Global Relative Successor-Epsilon `muBase` Theorem (`∀ τ ∈ E₁`):**
for every Wilken base `τ ∈ E₁` and every `α < oneInf (baseΩ τ)` with `τ < nextEps α`,
`muBase τ (nextEps α) = ω`. -/
theorem muBase_nextEps_eq_omega {τ : O} (hτ : IsE1 τ) {α : O}
    (hα : α < oneInf (baseΩ τ)) (hlo : τ < nextEps α) :
    muBase τ (nextEps α) = ω := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  let e := nextEps α
  let AΩ := baseΩ e
  have M : Ladder AΩ := baseLadder (.inr (nextEps_isEps α))
  have heI : e < oneInf Ω := nextEps_lt_oneInf_baseΩ hτ hα
  have har : argD Ω e = Ω 1 * (0 + ((1 : ℕ) : O)) := by
    have h := argD_baseΩ_nextEps hτ hα hlo
    simpa [Ω, e] using h
  have hit : iotaT Ω AΩ 0 = 0 := iotaT_eq L M (by simpa only [AΩ, baseΩ_zero] using heI) (IT.zero M)
  change muOp Ω AΩ e = ω
  rw [muOp_eq L (dvd_zero ω) har, hit, chi_of_lt (M.pos 0)]
  simp [opow_one]

/-- Exact `iotaT (argD)` and `lambdaOp` at every successor epsilon below `oneInf (baseΩ τ)`. -/
theorem lambdaOp_nextEps_eq {τ : O} (hτ : IsE1 τ) {α : O}
    (hα : α < oneInf (baseΩ τ)) (hlo : τ < nextEps α) :
    iotaT (baseΩ τ) (baseΩ (nextEps α)) (argD (baseΩ τ) (nextEps α)) = nextEps α ∧
    lambdaOp (baseΩ τ) (baseΩ (nextEps α)) (nextEps α) =
      nextEps α + zetaDeg (baseΩ τ) (nextEps α) := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  let e := nextEps α
  let AΩ := baseΩ e
  have M : Ladder AΩ := baseLadder (.inr (nextEps_isEps α))
  have heI : e < oneInf Ω := nextEps_lt_oneInf_baseΩ hτ hα
  have he1 : e < Ω 1 := heI.trans (oneInf_lt L)
  have hlo' : Ω 0 < e := by change baseΩ τ 0 < e; rw [baseΩ_zero]; exact hlo
  have heTheta : IsTheta0 Ω e :=
    ⟨(TLim_zero_iff_lt_oneInf L he1).2 heI, principal_of_eps (nextEps_isEps α), hlo'.le, he1⟩
  have hd_ne : argD Ω e ≠ 0 := by
    rw [argD_baseΩ_nextEps hτ hα hlo]
    exact (L.pos 1).ne'
  have h314 := lemma_3_14a L M (baseΩ_zero e) heTheta hd_ne
  have hmu : muOp Ω AΩ e = ω := muBase_nextEps_eq_omega hτ hα hlo
  have hrho : rhoOp AΩ ω = e := by
    have hlog : logend (ω : O) = 0 + ((1 : ℕ) : O) := by
      simpa [opow_one] using mu_log_pow 1
    rw [rhoOp_eq (dvd_zero ω) hlog, chi_of_lt (M.pos 0)]
    dsimp only [AΩ]
    rw [baseΩ_zero]
    simp
  rw [hmu, hrho] at h314
  exact h314

end RelativeNextEps

/-! ### 2. Global Base-1 Successor-Epsilon `μ`-Bridge Across the Entire Pure-`R₂` Core `A = C = W = oneInf stdΩ` -/

section GlobalBaseOneBridge

/-- **Global Successor-Epsilon `WILKEN-BRIDGE` (`∀ α < oneInf stdΩ = A = coreBound`):**
for every `R` presenting `(· ≤ 2)` and every ordinal `α < oneInf stdΩ`,
`muVal R (nextEps α) = ω = muBase 1 (nextEps α)` unconditionally. -/
theorem global_nextEps_mu_bridge {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < oneInf stdΩ) :
    nextEps α < oneInf stdΩ ∧
    argD stdΩ (nextEps α) = stdΩ 1 ∧
    muVal R (nextEps α) = ω ∧
    muBase 1 (nextEps α) = ω ∧
    muVal R (nextEps α) = muBase 1 (nextEps α) := by
  have hα1 : α < oneInf (baseΩ 1) := by simpa only [baseΩ_one] using hα
  have hlo : (1 : O) < nextEps α := one_lt_of_eps (nextEps_isEps α)
  have hαA : α < A := answer.symm ▸ hα
  have hnext : nextEps α < oneInf stdΩ := by
    simpa only [baseΩ_one] using nextEps_lt_oneInf_baseΩ (.inl rfl) hα1
  have hargD : argD stdΩ (nextEps α) = stdΩ 1 := by
    simpa only [baseΩ_one] using argD_baseΩ_nextEps (.inl rfl) hα1 hlo
  have hnat : muVal R (nextEps α) = ω := pureMu_eq_omega_at_nextEps hR hαA
  have hwilk : muBase 1 (nextEps α) = ω := muBase_nextEps_eq_omega (.inl rfl) hα1 hlo
  exact ⟨hnext, hargD, hnat, hwilk, hnat.trans hwilk.symm⟩

/-- For every epsilon ordinal `α < oneInf stdΩ = A = coreBound`, `kappaVal R (nextEps α)` is
unconditionally given by the exact `Ordinal.log`-power law with exponent `< oneInf stdΩ`. -/
theorem global_nextEps_eps_kappa_log_lt_W {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < oneInf stdΩ) (hep : (ω : O) ^ α = α) :
    kappaVal R (nextEps α) = (nextEps α) ^ (Ordinal.log (nextEps α) (lhVal α) + 1) ∧
    Ordinal.log (nextEps α) (lhVal α) < oneInf stdΩ := by
  have hαA : α < A := answer.symm ▸ hα
  have hpow := (kappaVal_nextEps_unconditional hR hαA hep).2.1
  have hlogA : Ordinal.log (nextEps α) (lhVal α) < A :=
    (answer_eq_coreBound_iff_forall_eps_log_lt hR).1 A_eq_C α hαA hep
  exact ⟨hpow, answer ▸ hlogA⟩

end GlobalBaseOneBridge

/-! ### 3. Global Native & Repaired-Wilken `ν`-Evaluation on `[0, ω]` for EVERY Successor Epsilon Below `oneInf stdΩ` -/

section GlobalNuEvaluation

/-- For every `α < oneInf stdΩ`, native `nuVal R (nextEps α)` at every finite index `m : ℕ`
equals `kappaVal R (nextEps α) * (m + 1)`. -/
theorem native_nuVal_nextEps_nat {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < oneInf stdΩ) (m : ℕ) :
    nuVal R (nextEps α) (m : O) = kappaVal R (nextEps α) * ((m + 1 : ℕ) : O) := by
  let e := nextEps α
  have hB := global_nextEps_mu_bridge hR hα
  have heA : e < A := answer.symm ▸ hB.1
  obtain ⟨he1, heInd⟩ := admissible_epsilon (nextEps_isEps α)
  have hmu : muVal R e = ω := hB.2.2.1
  induction m with
  | zero =>
    simp [nuVal_zero hR he1 heA heInd]
  | succ m ih =>
    have hm_lt : (m : O) < muVal R e := hmu.symm ▸ natCast_lt_omega0 m
    have hsucc : nuVal R e ((m : O) + 1) = lh2 R (nuVal R e (m : O)) + kappaVal R e :=
      nuVal_succ_eq_lh2_add_kappa hR he1 heA heInd hm_lt
    have hlh2 : lh2 R (nuVal R e (m : O)) = nuVal R e (m : O) := by
      cases m with
      | zero =>
        rw [Nat.cast_zero, lh2_nuVal_zero hR he1 heA heInd, nuVal_zero hR he1 heA heInd]
      | succ k =>
        have hk_lt : (k : O) < muVal R e := hmu.symm ▸ natCast_lt_omega0 k
        simpa [Nat.cast_succ] using lh2_nuVal_succ_eq_self hR he1 heA heInd hk_lt
    rw [Nat.cast_succ, hsucc, hlh2, ih]
    simpa [Nat.cast_add, Nat.cast_one] using (mul_add_one (kappaVal R e) ((m + 1 : ℕ) : O)).symm

/-- For every `α < oneInf stdΩ`, native `nuVal R (nextEps α) ω = kappaVal R (nextEps α) * ω`. -/
theorem native_nuVal_nextEps_omega {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < oneInf stdΩ) :
    nuVal R (nextEps α) ω = kappaVal R (nextEps α) * ω := by
  let e := nextEps α
  have hB := global_nextEps_mu_bridge hR hα
  have heA : e < A := answer.symm ▸ hB.1
  obtain ⟨he1, heInd⟩ := admissible_epsilon (nextEps_isEps α)
  have hmu : muVal R e = ω := hB.2.2.1
  rw [nuVal_isLimit_eq_iSup hR he1 heA heInd isSuccLimit_omega0 hmu.ge]
  apply le_antisymm
  · refine Ordinal.iSup_le fun ⟨ξ, hξ⟩ => ?_
    obtain ⟨m, rfl⟩ := lt_omega0.1 hξ
    rw [native_nuVal_nextEps_nat hR hα m]
    exact mul_le_mul_right (natCast_lt_omega0 (m + 1)).le (kappaVal R e)
  · rw [← iSup_mul_natCast (kappaVal R e)]
    refine Ordinal.iSup_le fun m => ?_
    have h1 : kappaVal R e * (m : O) ≤ nuVal R e (m : O) := by
      rw [native_nuVal_nextEps_nat hR hα m]
      exact mul_le_mul_right (Nat.cast_le.2 (Nat.le_succ m)) (kappaVal R e)
    exact h1.trans (Ordinal.le_iSup
      (fun q : Set.Iio (ω : O) => nuVal R e q.1) ⟨(m : O), natCast_lt_omega0 m⟩)

private theorem fixedOps_kappa_eq_eval_of_eps {e : O} (he : IsEps e) (heI : e < infOp 1) :
    fixedOps.kappa [] e = eval [e] :=
  first_sector_fixed_kappa_eval (epsP₁₉ he) heI

private theorem omega0_lt_of_eps' {e : O} (he : IsEps e) : (ω : O) < e := by
  have h := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps he)
  rwa [opow_one, he] at h

private theorem omega_le_muBase_one_of_eps {e : O} (he : IsEps e) (heI : e < infOp 1) :
    (ω : O) ≤ muBase 1 e := by
  have L := baseLadder (.inl rfl : IsE1 (1 : O))
  have M := baseLadder (.inr he : IsE1 e)
  have heW : e < oneInf (baseΩ 1) := by simpa [baseΩ_one, infOp_one] using heI
  have he1 : e < baseΩ 1 1 := heW.trans (oneInf_lt L)
  have hT : IsTheta0 (baseΩ 1) e :=
    ⟨(TLim_zero_iff_lt_oneInf L he1).2 heW, principal_of_eps he,
      by rw [baseΩ_zero]; exact (one_lt_of_eps he).le, he1⟩
  have hd_ne : argD (baseΩ 1) e ≠ 0 := by
    intro h0
    have harg_lt : arg0 (baseΩ 1) e < baseΩ 1 1 := by
      rw [← argD_add_argE (Ω := baseΩ 1) e, h0, zero_add]
      exact Ordinal.mod_lt _ (L.pos 1).ne'
    obtain ⟨hdom, -, heq⟩ := hT.spec L
    have hge := (thetaLim_epsilon_iff L hdom).1
      ⟨heq.symm ▸ he, heq.symm ▸ (by rw [baseΩ_zero]; exact one_lt_of_eps he)⟩
    exact harg_lt.not_ge hge
  exact omega_le_muOp L M (baseΩ_zero e) hT hd_ne

private theorem trackingPair_zero (r : List O) :
    Wilken2021W98RecursiveEmptyScopeKappa.trackingPair r 0 = (0, 0) := by
  unfold Wilken2021W98RecursiveEmptyScopeKappa.trackingPair
  split_ifs with hr hω hS
  · rw [Wilken2021W98RecursiveEmptyScopeKappa.globalFix.eq_def, dif_pos rfl]
  · rfl
  · unfold Wilken2021W98RecursiveEmptyScopeKappa.scopeFix
    split_ifs with h1 h2
    · rw [Wilken2021W98RecursiveEmptyScopeKappa.localCountableFix,
        Wilken2021W98RecursiveEmptyScopeKappa.localFix_unfold,
        Wilken2021W98RecursiveEmptyScopeKappa.repairedBody,
        Wilken2021W82CountableBlockKappaDepth.body]
      have h0 : ¬ IsAddPrincipal (0 : O) := fun h => h.2 rfl
      simp [Wilken2021W98RecursiveEmptyScopeKappa.first,
        Wilken2021W82CountableBlockKappaDepth.selectPlan, h0]
    · simp
    · rfl
  · rfl

/-- For every epsilon `e < infOp 1` (`= oneInf stdΩ`), repaired-Wilken `fixedOps.nu [e]`
at every finite index `m : ℕ` equals `fixedOps.kappa [] e * (m + 1)`. -/
theorem fixedOps_nu_eps_nat {e : O} (he : IsEps e) (heI : e < infOp 1) (m : ℕ) :
    fixedOps.nu [e] (m : O) = fixedOps.kappa [] e * ((m + 1 : ℕ) : O) := by
  have hω_le_mu : (ω : O) ≤ muBase 1 e := omega_le_muBase_one_of_eps he heI
  have hm_le : (m : O) ≤ muBase 1 e := (natCast_lt_omega0 m).le.trans hω_le_mu
  rw [fixed_singleton_fullNu he heI hm_le, fixedOps_kappa_eq_eval_of_eps he heI]
  have h0p : Wilken2021W98RecursiveEmptyScopeKappa.trackingPair [e] 0 = (0, 0) :=
    trackingPair_zero [e]
  induction m with
  | zero =>
    simp [fullNu_zero]
  | succ m ih =>
    have hm_le' : (m : O) ≤ muBase 1 e := (natCast_lt_omega0 m).le.trans hω_le_mu
    rw [Nat.cast_succ, fullNu_successor, ih hm_le']
    have hlog : logend (m : O) = 0 := by
      cases m with
      | zero => simp [logend]
      | succ k => rw [Nat.cast_succ, logend_add_one]
    have hm_lt_e : (m : O) < e := (natCast_lt_omega0 m).trans_le (omega0_le_of_opow_self he)
    have hmu_lt_inf : muBase 1 e < oneInf (baseΩ e) :=
      (evalMuBounds (.inl rfl : IsE1 (1 : O)) he (one_lt_of_eps he) heI).2
    have hm_lt_inf : (m : O) < oneInf (baseΩ e) :=
      ((natCast_lt_omega0 m).trans_le hω_le_mu).trans hmu_lt_inf
    have hq0 : queried e (m : O) = 0 := by
      unfold queried rhoExt
      rw [if_neg hm_lt_inf.ne]
      exact rhoOp_of_logend_eq_zero hlog
    have hchi0 : chiExt (baseΩ e) (m : O) = 0 := by
      unfold chiExt
      rw [if_neg hm_lt_inf.ne]
      exact chi_of_lt (by rw [baseΩ_zero]; exact hm_lt_e)
    have hdo0 : depthOffset e (fun y => (Wilken2021W98RecursiveEmptyScopeKappa.trackingPair [e] y).1)
        (fun y => (Wilken2021W98RecursiveEmptyScopeKappa.trackingPair [e] y).2) (m : O) = 0 := by
      unfold depthOffset
      rw [hq0]
      dsimp only
      rw [h0p]
      simp
    have hdual : dualAt e (m : O) = 1 := by
      unfold dualAt
      rw [hchi0]
    rw [hdo0, hdual, add_zero, Nat.cast_one, one_mul]
    simpa [Nat.cast_add, Nat.cast_one] using (mul_add_one (eval [e]) ((m + 1 : ℕ) : O)).symm

/-- For every epsilon `e < infOp 1` (`= oneInf stdΩ`), repaired-Wilken
`fixedOps.nu [e] ω = fixedOps.kappa [] e * ω`. -/
theorem fixedOps_nu_eps_omega {e : O} (he : IsEps e) (heI : e < infOp 1) :
    fixedOps.nu [e] ω = fixedOps.kappa [] e * ω := by
  have hω_le_mu : (ω : O) ≤ muBase 1 e := omega_le_muBase_one_of_eps he heI
  rw [fixed_singleton_fullNu he heI hω_le_mu,
    fullNu_principal _ _ _ _ ⟨isPrincipal_add_omega0, omega0_ne_zero⟩ one_lt_omega0,
    fixedOps_kappa_eq_eval_of_eps he heI]
  -- Show `tsExt (eval [e] * ω) = [e, ω]` via `tsBase_mul_factor` and `nu_fiber`.
  let k := eval [e]
  have h0_lt_e : (0 : O) < e := (one_lt_of_eps he).pos
  have hlo : upsilon (0 + (0 : O)) < e := by simpa [upsilon_zero] using h0_lt_e
  have hhi : e ≤ upsilon (0 + (0 : O) + 1) := by simpa [upsilon_one] using heI.le
  have hk_eq : k = Wilken2021W26PrincipalComponents.kappaPrincipal e := by
    simpa [segPrefix] using
      (Wilken2021W26PrincipalComponents.kappa_equals_segment_eval (m := 0) (.inl rfl)
        (epsP₁₉ he) hlo hhi).symm
  have hk_ts : tsExt k = [e] := by
    rw [hk_eq]
    exact first_segment_image (epsP₁₉ he) heI.le
  have hk_mem : IsExtTS [e] :=
    ⟨0, by simpa [segPrefix] using
      Wilken2021W26PrincipalComponents.principal_segment_ts (m := 0) (.inl rfl) (epsP₁₉ he) hlo hhi⟩
  have hk_prin : IsAddPrincipal k := Wilken2021W25Evaluator.evalO_isAddPrincipal [e]
  have hk_lt_inf : k < infOp 1 := by
    have hlt_ups := Wilken2021W26PrincipalComponents.kappa_segment_compare (m := 0) (.inl rfl)
      (epsP₁₉ he) (epsP₁₉ (opow_infOp (.inl rfl)))
      hlo hhi
      (by simpa [upsilon_zero] using (one_lt_of_eps (opow_infOp (.inl rfl))).pos)
      (by simp [upsilon_one])
    rw [← hk_eq, ← upsilon_one, Wilken2021W26PrincipalComponents.kappa_fixes_upsilon] at hlt_ups
    rw [← upsilon_one]
    exact hlt_ups.2 (by simpa [upsilon_one] using heI)
  have h1_lt_k : (1 : O) < k := by
    have hω_lt_inf : (ω : O) < infOp 1 := omega0_lt_of_eps' (opow_infOp (.inl rfl))
    have hlt := Wilken2021W26PrincipalComponents.kappa_segment_compare (m := 0) (.inl rfl)
      ⟨isPrincipal_add_omega0, omega0_ne_zero⟩ (epsP₁₉ he)
      (by simp [upsilon_zero, omega0_pos])
      (by simpa [upsilon_one] using hω_lt_inf.le)
      hlo hhi
    rw [← hk_eq] at hlt
    have hω_lt_e : (ω : O) < e := omega0_lt_of_eps' he
    have hkω_eq : Wilken2021W26PrincipalComponents.kappaPrincipal ω = eval [ω] := by
      simpa [segPrefix] using
        Wilken2021W26PrincipalComponents.kappa_equals_segment_eval (m := 0) (.inl rfl)
          ⟨isPrincipal_add_omega0, omega0_ne_zero⟩
          (by simp [upsilon_zero, omega0_pos])
          (by simpa [upsilon_one] using hω_lt_inf.le)
    have hkω_prin : IsAddPrincipal (Wilken2021W26PrincipalComponents.kappaPrincipal ω) := by
      rw [hkω_eq]
      exact Wilken2021W25Evaluator.evalO_isAddPrincipal [ω]
    have hkω_pos : (1 : O) ≤ Wilken2021W26PrincipalComponents.kappaPrincipal ω :=
      Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hkω_prin.2)
    exact hkω_pos.trans_lt (hlt.2 hω_lt_e)
  have hkw_lt_inf : k * ω < infOp 1 :=
    (epsMult₁₉ (opow_infOp (.inl rfl))).1 hk_lt_inf (omega0_lt_of_eps' (opow_infOp (.inl rfl)))
  have hkw_prin : IsAddPrincipal (k * ω) :=
    eval_mul_principal hk_prin ⟨isPrincipal_add_omega0, omega0_ne_zero⟩
  have hZ_k := upsilonSeg_eq_zero_iff.2 (hk_lt_inf.trans_eq upsilon_one.symm)
  have hZ_kw := upsilonSeg_eq_zero_iff.2 (hkw_lt_inf.trans_eq upsilon_one.symm)
  have hts1_k : tsBase 1 k = [e] := by
    have h0 : tsBase 0 k = tsBase 1 k := by simp [tsBase]
    simpa [tsExt, hZ_k, upsilon_zero, h0] using hk_ts
  have hmul_ts : tsBase 1 (k * ω) = [e, ω] := by
    have hW := tsBase_mul_factor (.inl rfl : IsE1 (1 : O)) hk_prin h1_lt_k
      isPrincipal_add_one one_ne_zero
      (one_dvd (log ω k)) (by simpa [opow_one] using hkw_lt_inf)
    rw [opow_one, hts1_k] at hW
    rw [hW]
    exact tsJoin_pos (r := []) rfl ⟨he, by simp [one_lt_of_eps he], hω_le_mu⟩
  have hts_kw : tsExt (k * ω) = [e, ω] := by
    have h0 : tsBase 0 (k * ω) = tsBase 1 (k * ω) := by simp [tsBase]
    simpa [tsExt, hZ_kw, upsilon_zero, h0] using hmul_ts
  exact ((nu_fiber (r := [e]) (b := ω) hkw_prin).1 hts_kw).2.symm

/-- **Global Exact `ν`-Agreement Criterion Across the Entire Pure-`R₂` Core:**
for every `α < oneInf stdΩ = A = coreBound`, setting `e := nextEps α`, native `nuVal R e`
agrees with repaired-Wilken `fixedOps.nu [e]` on the entire common domain `[0, ω]` if and only
if `kappaVal R e = fixedOps.kappa [] e`. -/
theorem global_nextEps_nu_iff_kappa {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < oneInf stdΩ) :
    (∀ ξ ≤ ω, nuVal R (nextEps α) ξ = fixedOps.nu [nextEps α] ξ) ↔
      kappaVal R (nextEps α) = fixedOps.kappa [] (nextEps α) := by
  let e := nextEps α
  have hB := global_nextEps_mu_bridge hR hα
  have heI : e < infOp 1 := infOp_one.symm ▸ hB.1
  constructor
  · intro h
    have h0 := h 0 zero_le
    have hn0 : nuVal R e 0 = kappaVal R e := by
      simpa using native_nuVal_nextEps_nat hR hα 0
    have hw0 : fixedOps.nu [e] 0 = fixedOps.kappa [] e := by
      simpa using fixedOps_nu_eps_nat (nextEps_isEps α) heI 0
    rw [hn0, hw0] at h0
    exact h0
  · intro hK ξ hξ
    rcases hξ.lt_or_eq with hlt | rfl
    · obtain ⟨m, rfl⟩ := lt_omega0.1 hlt
      rw [native_nuVal_nextEps_nat hR hα m, fixedOps_nu_eps_nat (nextEps_isEps α) heI m, hK]
    · rw [native_nuVal_nextEps_omega hR hα, fixedOps_nu_eps_omega (nextEps_isEps α) heI, hK]

end GlobalNuEvaluation

/-! ### 4. All-Level Tower `towerID n` (`n : ℕ`) Unconditional Bridge and Higher-Tower `towerID (n + 2)` `nextEps`-Orbit Separation -/

section AllLevelTowerAndHigherOrbit

private theorem isEps_towerID (n : ℕ) : IsEps (towerID n) := by
  rw [towerID_eq_thetaSup]
  exact isEps_thetaSup n

/-- **All-Level Unconditional Tower Summary (`∀ n : ℕ`, Cofinal in `oneInf stdΩ = A = coreBound`):**
combines `HeightChainUpper.index`, `HeightWilkenTrace.C_eq_W`, `DotLinkSixCanonicalChains`,
`HeightRichWilkenMuTowerExact`, and `HeightStopsUniformNextEpsLaw` at every level `n : ℕ`. -/
theorem towerID_all_level_unconditional_bridge {R : Rows} (hR : presents (· ≤ 2) false R) :
    (∀ n : ℕ, nativeChainIndex n = towerID n) ∧
    (∀ n : ℕ, lhVal (towerID n) = chainValue (n + 2) ∧ chainValue (n + 2) < oneInf stdΩ) ∧
    (∀ n : ℕ, muVal R (towerID (n + 1)) =
      firstIndex (towerID (n + 1)) (addIndec_of_isE1 (.inr (isEps_towerID (n + 1)))) n) ∧
    (∀ n : ℕ, muBase 1 (towerID (n + 1)) = relTowerID (towerID (n + 1)) n) ∧
    (∀ n : ℕ, kappaVal R (nextEps (towerID n)) =
      (nextEps (towerID n)) ^ (Ordinal.log (nextEps (towerID n)) (chainValue (n + 2)) + 1)) ∧
    (⨆ n : ℕ, kappaVal R (nextEps (towerID n))) = oneInf stdΩ := by
  refine ⟨index, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, chain_lt_W n⟩
    rw [← index n]
    exact lhVal_nativeChainIndex n
  · intro n
    have hm := native_mu_eq_first_relative_index hR n
    dsimp only at hm
    have hidx := index (n + 1)
    have hpi := HeightAllLevelTowerBridge.firstIndex_proof_irrel
      (addIndec_of_isE1 (.inr (DotWilkenHeight.terminal_data_for_native_chain hR n).1))
      (addIndec_of_isE1 (.inr (hidx.symm ▸ isEps_towerID (n + 1)))) n
    simpa only [hidx] using hm.trans hpi
  · intro n
    rw [← relTowerID_one_eq_towerID (n + 1), muBase_relTowerID_succ (.inl rfl) n]
  · intro n
    have h := (kappaVal_nextEps_nativeChainIndex_eq hR n).2.1
    simpa only [index n] using h
  · have hsup := iSup_nextEps_nativeChainIndex_opow_eq_coreBound hR
    rw [C_eq_W] at hsup
    rw [← hsup]
    refine congrArg iSup (funext fun n => ?_)
    have h := (kappaVal_nextEps_nativeChainIndex_eq hR n).2.1
    simpa only [index n] using h

private theorem nextEps_iter_isEps (a : O) (k : ℕ) : IsEps (nextEps^[k + 1] a) := by
  rw [Function.iterate_succ_apply']
  exact nextEps_isEps _

private theorem lt_nextEps_iter (a : O) (k : ℕ) : a < nextEps^[k + 1] a := by
  induction k with
  | zero => simpa using lt_nextEps a
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_nextEps _)

private theorem nextEps_iter_lt_oneInf {a : O} (ha : a < oneInf stdΩ) (k : ℕ) :
    nextEps^[k] a < oneInf stdΩ := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (global_nextEps_mu_bridge RnWilken313.presents_rows ih).1

private theorem nextEps_mono' {x y : O} (h : x ≤ y) : nextEps x ≤ nextEps y :=
  nextEps_le_of_lt_eps (h.trans_lt (lt_nextEps y)) (nextEps_isEps y)

private theorem nextEps_iter_mono {x y : O} (h : x ≤ y) (k : ℕ) :
    nextEps^[k] x ≤ nextEps^[k] y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact nextEps_mono' ih

private theorem le_nuVal_self {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (haEps : IsEps a) (haA : a < A) :
    ∀ ξ, ξ ≤ muVal R a → ξ ≤ nuVal R a ξ := by
  obtain ⟨ha1, haInd⟩ := admissible_epsilon haEps
  intro ξ
  induction ξ using Ordinal.lt_wf.induction with
  | _ ξ ih =>
    intro hξ
    by_contra hlt
    push Not at hlt
    have hle := ih (nuVal R a ξ) hlt (hlt.le.trans hξ)
    exact ((nuVal_lt_nuVal_iff hR ha1 haA haInd (hlt.le.trans hξ) hξ).2 hlt).not_ge hle

/-- **Higher-Tower `nextEps`-Orbit Separation (`towerID (n + 2)`, `∀ n, k : ℕ`):**
at every higher tower level `a := towerID (n + 2)` (`n : ℕ`, strictly above `BHO = towerID 1`)
and every finite iterate `e := nextEps^[k + 1] a`:
1. `e < muVal R a`, `e < muBase 1 a`, and `e < chainValue (n + 4) = lhVal a`;
2. `e < chainValue (n + 4) < kappaVal R e` and `e * e ≤ kappaVal R e` — so `kappaVal R` is
   strictly above the identity on the **entire** finite `nextEps`-orbit (in contrast to
   `BHO = towerID 1`, where `kappaVal R` returns to the identity at `k = 1`);
3. `muVal R e = ω = muBase 1 e` still holds unconditionally on that entire orbit;
4. `nuVal R e (m : ℕ) = kappaVal R e * (m + 1)` and `nuVal R e ω = kappaVal R e * ω`. -/
theorem higher_tower_nextEps_orbit_mu_agrees_kappa_jumps {R : Rows}
    (hR : presents (· ≤ 2) false R) (n k : ℕ) :
    let a := towerID (n + 2)
    let e := nextEps^[k + 1] a
    e < muVal R a ∧
    e < muBase 1 a ∧
    e < chainValue (n + 4) ∧
    chainValue (n + 4) < kappaVal R e ∧
    e * e ≤ kappaVal R e ∧
    muVal R e = ω ∧
    muBase 1 e = ω ∧
    muVal R e = muBase 1 e ∧
    (∀ m : ℕ, nuVal R e (m : O) = kappaVal R e * ((m + 1 : ℕ) : O)) ∧
    nuVal R e ω = kappaVal R e * ω := by
  intro a e
  have haW : a < oneInf stdΩ := towerID_lt_W (n + 2)
  have haA : a < A := answer.symm ▸ haW
  have haEps : IsEps a := isEps_towerID (n + 2)
  have hprevW : nextEps^[k] a < oneInf stdΩ := nextEps_iter_lt_oneInf haW k
  have heW : e < oneInf stdΩ := nextEps_iter_lt_oneInf haW (k + 1)
  have heA : e < A := answer.symm ▸ heW
  have ha_lt_e : a < e := lt_nextEps_iter a k
  -- 1. `e < muVal R a` via `firstIndex_succ_gt_finite_epsilon_ladder`
  have he_lt_muVal : e < muVal R a := by
    have hmu := (towerID_all_level_unconditional_bridge hR).2.2.1 (n + 1)
    rw [hmu]
    have hfi := DotLinkSixLimitHosts.firstIndex_succ_gt_finite_epsilon_ladder
      (addIndec_of_isE1 (.inr haEps)) n (k + 1)
    have hfi0 : firstIndex a (addIndec_of_isE1 (.inr haEps)) 0 = nextEps a :=
      HeightAllLevelTowerBridge.firstIndex_zero_of_eps haEps _
    have hstep : nextEps^[k + 1] a ≤ nextEps^[k + 1] (firstIndex a (addIndec_of_isE1 (.inr haEps)) n) := by
      have h0n : firstIndex a (addIndec_of_isE1 (.inr haEps)) 0 ≤
          firstIndex a (addIndec_of_isE1 (.inr haEps)) n :=
        (DotLinkSixCanonicalChains.firstIndex_strictMono a _).monotone (Nat.zero_le n)
      have ha_le_fi : a ≤ firstIndex a (addIndec_of_isE1 (.inr haEps)) n := by
        calc a ≤ nextEps a := (lt_nextEps a).le
          _ = firstIndex a (addIndec_of_isE1 (.inr haEps)) 0 := hfi0.symm
          _ ≤ firstIndex a (addIndec_of_isE1 (.inr haEps)) n := h0n
      exact nextEps_iter_mono ha_le_fi (k + 1)
    exact hstep.trans_lt hfi
  -- 2. `e < muBase 1 a` via `isEpsLimit_thetaSup_baseΩ_succ`
  have he_lt_muBase : e < muBase 1 a := by
    rw [muBase_one_towerID_succ (n + 1)]
    have hlim := isEpsLimit_thetaSup_baseΩ_succ (.inr haEps) n
    have ha_lt : a < thetaSup (baseΩ a) (n + 2) 0 := by
      have h0 : a < nextEps a := lt_nextEps a
      rw [← HeightRichWilkenMuTowerExact.thetaSup_baseΩ_one_eq_nextEps haEps] at h0
      exact h0.trans_le (thetaSup_mono (baseLadder (.inr haEps)) (Nat.zero_lt_succ 0) (Nat.le_add_left 1 (n + 1)))
    have hiter : ∀ j : ℕ, nextEps^[j] a < thetaSup (baseΩ a) (n + 2) 0 := by
      intro j
      induction j with
      | zero => simpa using ha_lt
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact hlim.2 _ ih
    exact hiter (k + 1)
  -- 3. `e < chainValue (n + 4) = lhVal a < kappaVal R e`
  have hlh_a : lhVal a = chainValue (n + 4) := (towerID_all_level_unconditional_bridge hR).2.1 (n + 2) |>.1
  have he_lt_cv : e < chainValue (n + 4) := by
    rw [← hlh_a]
    obtain ⟨ha1, haInd⟩ := admissible_epsilon haEps
    have hmu_le_nu : muVal R a ≤ nuVal R a (muVal R a) :=
      le_nuVal_self hR haEps haA (muVal R a) le_rfl
    have hnu_le_lh : nuVal R a (muVal R a) ≤ lhVal a :=
      (nuVal_mem_nuSet hR ha1 haA haInd le_rfl).1.2
    exact he_lt_muVal.trans_le (hmu_le_nu.trans hnu_le_lh)
  have hcv_lt_kappa : chainValue (n + 4) < kappaVal R e := by
    rw [← hlh_a]
    exact lhVal_lt_kappaVal_of_lt hR ha_lt_e heA
  -- 4. `e * e ≤ kappaVal R e` via `kappaVal_nextEps_quadratic_gap`
  have hee_le_kappa : e * e ≤ kappaVal R e := by
    have he_eq : e = nextEps (nextEps^[k] a) := Function.iterate_succ_apply' nextEps k a
    have hprev_eps : IsEps (nextEps^[k] a) := by
      cases k with
      | zero => simpa using haEps
      | succ j => exact nextEps_iter_isEps a j
    have hprevA : nextEps^[k] a < A := answer.symm ▸ hprevW
    have hlt_k : e < kappaVal R e := he_lt_cv.trans hcv_lt_kappa
    rw [he_eq] at hlt_k ⊢
    have hG := kappaVal_nextEps_quadratic_gap hR hprevA hprev_eps
    exact hG.2.2.1 (hG.2.1.1 (hG.1.1 hlt_k))
  -- 5. Global `μ` and `ν` at `e = nextEps (nextEps^[k] a)`
  have he_eq : e = nextEps (nextEps^[k] a) := Function.iterate_succ_apply' nextEps k a
  have hB := global_nextEps_mu_bridge hR hprevW
  rw [← he_eq] at hB
  refine ⟨he_lt_muVal, he_lt_muBase, he_lt_cv, hcv_lt_kappa, hee_le_kappa,
    hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2, ?_, ?_⟩
  · intro m
    rw [he_eq]
    exact native_nuVal_nextEps_nat hR hprevW m
  · rw [he_eq]
    exact native_nuVal_nextEps_omega hR hprevW

end AllLevelTowerAndHigherOrbit

/-! ### 5. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaTwo : NONote := ⟨.oadd nOne.val 2 .zero, by decide⟩
private def nOmegaTwoEnd : NONote := ⟨.oadd nOne.val 2 nOne.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.val 1 .zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩

/-- Below `ε₀`: `endpoint ω = ω + 1`, `endpoint (ω * 2) = ω * 2 + 1`, and
`endpoint (ω^ω) = ω^ω + ω + 1` (checked directly in the kernel via `by decide`). -/
theorem r1calc_omega_endpoint :
    endpoint nOmega.val = (.oadd nOne.val 1 nOne.val) ∧
    intervalCheck nOmega ⟨.oadd nOne.val 1 nOne.val, by decide⟩ = true := by decide

theorem r1calc_omega_two_endpoint :
    endpoint nOmegaTwo.val = nOmegaTwoEnd.val ∧
    intervalCheck nOmegaTwo nOmegaTwoEnd = true := by decide

theorem r1calc_omega_pow_omega_endpoint :
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val ∧
    intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by decide

end R1CalculatorChecks

end

#print axioms nextEps_lt_oneInf_baseΩ
#print axioms argD_baseΩ_nextEps
#print axioms muBase_nextEps_eq_omega
#print axioms lambdaOp_nextEps_eq
#print axioms global_nextEps_mu_bridge
#print axioms global_nextEps_eps_kappa_log_lt_W
#print axioms native_nuVal_nextEps_nat
#print axioms native_nuVal_nextEps_omega
#print axioms fixedOps_nu_eps_nat
#print axioms fixedOps_nu_eps_omega
#print axioms global_nextEps_nu_iff_kappa
#print axioms towerID_all_level_unconditional_bridge
#print axioms higher_tower_nextEps_orbit_mu_agrees_kappa_jumps
#print axioms r1calc_omega_endpoint
#print axioms r1calc_omega_two_endpoint
#print axioms r1calc_omega_pow_omega_endpoint

end LogicUnity.CrossRepo.WilkenBridgeGlobalNextEpsHigherTower
