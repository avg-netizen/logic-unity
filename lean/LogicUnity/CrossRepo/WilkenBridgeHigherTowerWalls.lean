import LogicUnity.CrossRepo.HeightChainUpperExact
import LogicUnity.CrossRepo.HeightWilkenTraceHeight
import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall
import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand
import R1Calculator

/-!
# WILKEN-BRIDGE: Exact Repaired-Wilken `κ`/`μ`/`λ`/`eval`/`trackingPair` and Global Wall Closed Form Along the Entire Cofinal Wilken Tower `towerID n` (`n : ℕ`)

Advances `ROADMAP.md` Queue #2 (**WILKEN-BRIDGE**) from `BHO = towerID 1` to the **entire
cofinal Wilken tower** `towerID n = thetaSup stdΩ (n + 1) 0` (`n : ℕ`, cofinal in
`A = C = W = oneInf stdΩ`):

1. **All-base trivial localization and global repaired-Wilken `κ` fixed points on the entire tower:**
   - `locLen_thetaSup_eq_one_of_ladder`: for any `L : Ladder Ω` and `k : ℕ`,
     `locLen Ω (thetaSup Ω (k + 1) 0) = 1`.
   - `tsBase_nest_eq_singleton`: for every `τ ∈ E₁` and `k : ℕ`,
     `tsBase τ (nest (baseΩ τ) (k + 1) 0) = [nest (baseΩ τ) (k + 1) 0]`.
   - `fixedOps_kappa_towerID`, `fixedOps_kappa_alphaPlus_towerID`: for every `n : ℕ`,
     `fixedOps.kappa [] (towerID n) = towerID n` and
     `fixedOps.kappa [] (alphaPlus stdΩ (towerID n)) = alphaPlus stdΩ (towerID n)`.

2. **All-base exact `muBase` and `lambdaOp` along every descent tower (`τ ∈ E₁`, `k : ℕ`):**
   - `muBase_nest_one`, `lambdaOp_nest_one`: at `k = 0`, `muBase τ a = ω` and
     `lambdaOp (baseΩ τ) (baseΩ a) a = a`.
   - `muBase_nest_succ_succ`, `lambdaOp_nest_succ_succ`: at `k + 1`,
     `muBase τ a = nest (baseΩ a) (k + 1) 0` and `lambdaOp (baseΩ τ) (baseΩ a) a = muBase τ a`.

3. **Exact `eval` and `tsExt` along every prefix of `muTowerReference 1 (n + 1)` and at the tip `towerTip 1 n`:**
   - `eval_muTowerReference_prefix`: for every `n : ℕ` and every non-empty prefix `p ++ [b]`
     of `muTowerReference 1 (n + 1)`, `eval (p ++ [b]) = b` and `tsExt b = p ++ [b]`.
   - `eval_muTowerReference_eq_towerTip`: `eval (muTowerReference 1 (n + 1)) = towerTip 1 n`.
   - `eval_muTowerReference_omega`: `eval (muTowerReference 1 (n + 1) ++ [ω]) = towerTip 1 n * ω`.

4. **Exact closed-form repaired-Wilken global wall `(trackingPair [] (towerID n)).total` for all `n : ℕ`:**
   - `repaired_tower_global_wall_exact`:
     `(trackingPair [] (towerID n)).total = towerTip 1 n * ω + towerTip 1 n = towerTip 1 n * (ω + 1)`.
   - `repaired_tower_global_wall_in_band`:
     `towerID n < (trackingPair [] (towerID n)).total < alphaPlus stdΩ (towerID n) < towerID (n + 1) < oneInf stdΩ`.

5. **Native cofinal tower comparison & honest open boundary at `n ≥ 2`:**
   - `cofinal_tower_native_vs_repaired`, `cofinal_tower_succ_terminal_host`,
     `tower_wall_exact_zero`, `tower_wall_exact_one`.
   - Explicitly: for `n ≥ 2`, native `kappaVal R (towerID n) = towerID n`,
     `muVal R (towerID n) = muBase 1 (towerID n)`, and `lhVal (towerID n) = (trackingPair [] (towerID n)).total`
     (i.e. `chainValue (n + 2) = towerTip 1 n * (ω + 1)`) remain **open**.

6. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls

open Ordinal OriginalProblems.Patterns Set Wilken2021
open scoped Classical Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A)
open DotWilkenHeight (towerID nativeChainIndex towerID_eq_thetaSup towerID_lt_W
  RelativeChainTop terminal_data_for_native_chain native_chain_first_terminal_host)
open DotWilkenHeightTowerDescent (muTowerReference muTowerReference_length muTowerReference_valid
  nest_epsilon_generic mu_nest_descends)
open HeightRichTowerBands (alphaPlus_towerID_lt_succ alphaPlus_towerID_lt_oneInf
  isEps_alphaPlus_towerID tsExt_towerID eval_singleton_towerID
  tsExt_alphaPlus_towerID eval_singleton_alphaPlus_towerID
  eval_muTowerReference_take_in_band towerID_lt_alphaPlus_towerID)
open HeightRichWilkenMuTowerExact (thetaSup_baseΩ_one_eq_nextEps nest_baseΩ_one_eq_nextEps
  muBase_one_towerID_zero muBase_one_towerID_succ muBase_one_towerID_one
  towerID_succ_isLeast_muBase)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightChainUpper (index)
open HeightWilkenTrace (tower_chain C_eq_W A_eq_C)
open RnKappaRecursion (kappaVal lhVal)
open RnCarlsonRow2Recurrence (muVal nuVal lh2)
open RnChainVeblenCube (chainValue)
open DotWilkenBridgePrincipalGridBound (first_sector_fixed_kappa_eval)
open DotWilkenBridgeGlobalWall (global_epsilon_wall_formula BHO_global_wilken_wall_exact)
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor singletonScope)
open DotWilkenBridgeArithmetic (muBase_one_nextEps)
open Wilken2021W22Witness (theta0_argD)
open Wilken2021W24Case42 (repairedFourth)
open Wilken2021W25Evaluator (repaired_thm336)
open Wilken2021W26PrincipalComponents (eval nuPrincipal)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W84CorrectedGlobalKappaDepth (rootState blockOf)
open Wilken2021W89PrincipalGridRecognition (tracking_prefix_ts)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair globalFix globalFix_unfold
  localCountableFix localFix_unfold repairedBody fixed_epsilon)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W162PrincipalKappaPruning (activeCut evalCut repaired_principal_cut)
open Wilken2021W177CriticalKappaEvaluation (local_kappa_at_stack_base tracking_pair_from_state)

noncomputable section
set_option maxHeartbeats 1800000

/-! ### Section 1: All-Base Tower Localization and Global Repaired-Wilken `κ` on the Entire Tower -/

section AllBaseLocalization

variable {Ω : ℕ → O} (L : Ladder Ω)
include L

theorem Omega_le_nest_of_ladder {n m : ℕ} : Ω m ≤ nest Ω n m := by
  rw [nest]
  split_ifs with h
  · exact Omega_le_thetaLim L m _
  · exact Omega_le_thetaLim L m 0

theorem nest_isPrincipal_of_ladder {n m : ℕ} : IsPrincipal (· + ·) (nest Ω n m) := by
  rw [nest]
  split_ifs with h
  · exact thetaLim_principal L m _
  · exact thetaLim_principal L m 0

theorem nest_lt_thetaLimSup_of_ladder {n m : ℕ} (hmn : m ≤ n) :
    nest Ω n m < thetaLimSup Ω m := by
  have h1 : nest Ω n m = bigTheta Ω (n + 1) 1 m := nest_eq L hmn
  have h2 : bigTheta Ω (n + 1) 1 m < thetaSup Ω (n + 1) m :=
    lt_thetaSup L (Nat.lt_succ_of_le hmn) 1
  have h3 : thetaSup Ω (n + 1) m ≤ thetaLimSup Ω m := by
    unfold thetaLimSup
    have hidx : (n - m) + m + 1 = n + 1 := by omega
    have := Ordinal.le_iSup (fun d : ℕ => thetaSup Ω (d + m + 1) m) (n - m)
    simpa only [hidx] using this
  exact (h1 ▸ h2).trans_le h3

theorem thetaSup_eq_thetaLim_nest_of_ladder (n : ℕ) :
    thetaSup Ω (n + 1) 0 = thetaLim Ω 0 (nest Ω (n + 1) 1) := by
  rw [thetaSup_eq_nest L (Nat.succ_pos n), nest, if_pos (Nat.succ_pos n)]

theorem thetaSup_lt_oneInf_of_ladder (n : ℕ) : thetaSup Ω (n + 1) 0 < oneInf Ω :=
  (thetaSup_lt_succ L (Nat.succ_pos n)).trans_le
    (Ordinal.le_iSup (fun k => thetaSup Ω (k + 1) 0) (n + 1))

theorem thetaSup_isTheta0_of_ladder (n : ℕ) : IsTheta0 Ω (thetaSup Ω (n + 1) 0) := by
  have hlt1 : thetaSup Ω (n + 1) 0 < Ω 1 := thetaSup_lt L (Nat.succ_pos n)
  have hT : TLim Ω 0 (thetaSup Ω (n + 1) 0) :=
    (TLim_zero_iff_lt_oneInf L hlt1).2 (thetaSup_lt_oneInf_of_ladder L n)
  have hP : IsPrincipal (· + ·) (thetaSup Ω (n + 1) 0) := by
    rw [thetaSup_eq_thetaLim_nest_of_ladder L]
    exact thetaLim_principal L 0 _
  have hge : Ω 0 ≤ thetaSup Ω (n + 1) 0 := by
    rw [thetaSup_eq_thetaLim_nest_of_ladder L]
    exact Omega_le_thetaLim L 0 _
  exact ⟨hT, hP, hge, hlt1⟩

theorem arg0_thetaSup_of_ladder (n : ℕ) :
    arg0 Ω (thetaSup Ω (n + 1) 0) = nest Ω (n + 1) 1 := by
  rw [thetaSup_eq_thetaLim_nest_of_ladder L]
  exact arg0_thetaLim L (nest_lt_thetaLimSup_of_ladder L (by omega))

theorem Omega_one_dvd_nest_one_of_ladder (n : ℕ) : Ω 1 ∣ nest Ω (n + 1) 1 := by
  have hle : Ω 1 ≤ nest Ω (n + 1) 1 := Omega_le_nest_of_ladder L
  exact principal_dvd_of_le (L.principal 1) (L.pos 1).ne'
    (nest_isPrincipal_of_ladder L) ((L.pos 1).trans_le hle).ne' hle

theorem argD_thetaSup_of_ladder (n : ℕ) :
    argD Ω (thetaSup Ω (n + 1) 0) = nest Ω (n + 1) 1 := by
  unfold argD
  rw [arg0_thetaSup_of_ladder L]
  have h := (lvl_split L (m := 0) (Δ := nest Ω (n + 1) 1) (η := 0)
    (Omega_one_dvd_nest_one_of_ladder L n) (L.pos 1)).1
  simpa using h

theorem argE_thetaSup_of_ladder (n : ℕ) :
    argE Ω (thetaSup Ω (n + 1) 0) = 0 := by
  unfold argE
  rw [arg0_thetaSup_of_ladder L]
  exact Ordinal.mod_eq_zero_of_dvd (Omega_one_dvd_nest_one_of_ladder L n)

theorem argD_thetaSup_ne_zero_of_ladder (n : ℕ) :
    argD Ω (thetaSup Ω (n + 1) 0) ≠ 0 := by
  rw [argD_thetaSup_of_ladder L]
  exact ((L.pos 1).trans_le (Omega_le_nest_of_ladder L)).ne'

theorem isEps_thetaSup_of_ladder (n : ℕ) : IsEps (thetaSup Ω (n + 1) 0) :=
  (eps_of_argD_ne_zero L (thetaSup_isTheta0_of_ladder L n) (argD_thetaSup_ne_zero_of_ladder L n)).1

theorem Omega0_lt_thetaSup_of_ladder (n : ℕ) : Ω 0 < thetaSup Ω (n + 1) 0 :=
  (eps_of_argD_ne_zero L (thetaSup_isTheta0_of_ladder L n) (argD_thetaSup_ne_zero_of_ladder L n)).2

private theorem not_sub_zero_of_pos_of_ladder {γ : O} (hγ : 0 < γ) : ¬ Wilken2021.Sub Ω 0 γ 0 := by
  intro h
  have hle : ∀ x, Wilken2021.Sub Ω 0 γ x → x = 0 → γ ≤ 0 := by
    intro x hs
    induction hs with
    | refl => intro hx; exact hx.le
    | summand he _ _ _ =>
      intro hx; subst hx
      exact absurd (summand_le he) (not_le.2 (Ordinal.opow_pos _ omega0_pos))
    | app _ _ _ _ =>
      intro hx; exact absurd hx (thetaLim_pos L _ _).ne'
  exact hγ.not_ge (hle 0 h rfl)

theorem not_sub_nest_of_lt_Omega_one_of_ladder {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {γ : O} (hpos : 0 < γ) (hlt : γ < Ω 1) : ¬ Wilken2021.Sub Ω 0 γ (nest Ω n m) := by
  suffices H : ∀ d m, 1 ≤ m → m + d = n → ¬ Wilken2021.Sub Ω 0 γ (nest Ω n m) from
    H (n - m) m hm (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm' hmd hsub
    have heq : nest Ω n m = thetaLim Ω m 0 := by rw [nest, if_neg (by omega)]
    rw [heq] at hsub
    have h0dom : (0 : O) < thetaLimSup Ω (m + 1) :=
      (L.pos (m + 1)).trans (Omega_lt_thetaLimSup L m)
    rcases Sub.app_cases L hsub h0dom with rfl | ⟨_, hs0⟩
    · have hge : Ω 1 ≤ thetaLim Ω m 0 :=
        (L.strictMono.monotone hm').trans (Omega_le_thetaLim L m 0)
      exact hlt.not_ge hge
    · exact not_sub_zero_of_pos_of_ladder L hpos hs0
  | succ d ih =>
    intro m hm' hmd hsub
    have heq : nest Ω n m = thetaLim Ω m (nest Ω n (m + 1)) := by rw [nest, if_pos (by omega)]
    rw [heq] at hsub
    have hdom : nest Ω n (m + 1) < thetaLimSup Ω (m + 1) :=
      nest_lt_thetaLimSup_of_ladder L (by omega)
    rcases Sub.app_cases L hsub hdom with rfl | ⟨_, hs'⟩
    · have hge : Ω 1 ≤ thetaLim Ω m (nest Ω n (m + 1)) :=
        (L.strictMono.monotone hm').trans (Omega_le_thetaLim L m _)
      exact hlt.not_ge hge
    · exact ih (m + 1) (by omega) (by omega) hs'

theorem PSet_thetaSup_eq_singleton_of_ladder (n : ℕ) :
    PSet Ω 0 0 (thetaSup Ω (n + 1) 0) = {thetaSup Ω (n + 1) 0} := by
  ext γ
  constructor
  · rintro ⟨hsub, _, h0, hlt1⟩
    rw [thetaSup_eq_thetaLim_nest_of_ladder L] at hsub ⊢
    rcases Sub.app_cases L hsub (nest_lt_thetaLimSup_of_ladder L (by omega)) with rfl | ⟨_, hs'⟩
    · rfl
    · exfalso
      have hpos : 0 < γ := (L.pos 0).trans_le h0
      exact not_sub_nest_of_lt_Omega_one_of_ladder L (by omega) (by omega) hpos hlt1 hs'
  · rintro rfl
    exact (thetaSup_isTheta0_of_ladder L n).self_mem

theorem loc_thetaSup_one_of_ladder (n : ℕ) :
    loc Ω (thetaSup Ω (n + 1) 0) 1 = thetaSup Ω (n + 1) 0 := by
  have h0lt : loc Ω (thetaSup Ω (n + 1) 0) 0 < thetaSup Ω (n + 1) 0 := by
    rw [loc_zero]; exact Omega0_lt_thetaSup_of_ladder L n
  rw [loc_succ_of_lt h0lt]
  have hmem := (locNext_spec L (thetaSup_isTheta0_of_ladder L n) h0lt).1
  rw [PSet_thetaSup_eq_singleton_of_ladder L] at hmem
  exact mem_singleton_iff.1 hmem

/-- **All-base trivial localization:** for any ladder `L : Ladder Ω` and any `n : ℕ`,
`locLen Ω (thetaSup Ω (n + 1) 0) = 1`. -/
theorem locLen_thetaSup_eq_one_of_ladder (n : ℕ) :
    locLen Ω (thetaSup Ω (n + 1) 0) = 1 := by
  unfold locLen
  have h1 : 1 ∈ {i | loc Ω (thetaSup Ω (n + 1) 0) i = thetaSup Ω (n + 1) 0} :=
    loc_thetaSup_one_of_ladder L n
  have h0 : 0 ∉ {i | loc Ω (thetaSup Ω (n + 1) 0) i = thetaSup Ω (n + 1) 0} := by
    change loc Ω (thetaSup Ω (n + 1) 0) 0 ≠ thetaSup Ω (n + 1) 0
    rw [loc_zero]; exact (Omega0_lt_thetaSup_of_ladder L n).ne
  have hle : sInf {i | loc Ω (thetaSup Ω (n + 1) 0) i = thetaSup Ω (n + 1) 0} ≤ 1 := Nat.sInf_le h1
  have hmem := Nat.sInf_mem (⟨1, h1⟩ : Set.Nonempty _)
  have hne : sInf {i | loc Ω (thetaSup Ω (n + 1) 0) i = thetaSup Ω (n + 1) 0} ≠ 0 := by
    intro heq
    rw [heq] at hmem
    exact h0 hmem
  omega

end AllBaseLocalization

/-- For every `τ ∈ E₁` and `k : ℕ`, `nest (baseΩ τ) (k + 1) 0 < infOp τ`. -/
theorem nest_lt_infOp {τ : O} (hτ : IsE1 τ) (k : ℕ) :
    nest (baseΩ τ) (k + 1) 0 < infOp τ := by
  let L := baseLadder hτ
  rw [← thetaSup_eq_nest L (Nat.succ_pos k), ← baseΩ_zero τ,
    infOp_eq_oneInf L (by simpa only [baseΩ_zero] using hτ)]
  exact thetaSup_lt_oneInf_of_ladder L k

/-- For every `τ ∈ E₁` and `n : ℕ`, `tsBase τ (nest (baseΩ τ) (n + 1) 0) = [nest (baseΩ τ) (n + 1) 0]`. -/
theorem tsBase_nest_eq_singleton {τ : O} (hτ : IsE1 τ) (n : ℕ) :
    tsBase τ (nest (baseΩ τ) (n + 1) 0) = [nest (baseΩ τ) (n + 1) 0] := by
  let L := baseLadder hτ
  have heq : nest (baseΩ τ) (n + 1) 0 = thetaSup (baseΩ τ) (n + 1) 0 :=
    (thetaSup_eq_nest L (Nat.succ_pos n)).symm
  rw [heq]
  have ep := isEps_thetaSup_of_ladder L n
  have lo : τ < thetaSup (baseΩ τ) (n + 1) 0 := by
    simpa only [baseΩ_zero] using Omega0_lt_thetaSup_of_ladder L n
  have hi : thetaSup (baseΩ τ) (n + 1) 0 < infOp τ := by
    rw [← baseΩ_zero τ, infOp_eq_oneInf L (by simpa only [baseΩ_zero] using hτ)]
    exact thetaSup_lt_oneInf_of_ladder L n
  rw [tsBase_mult hτ (epsMult₁₉ ep) lo hi, tsMult]
  have ix : tsIndex τ (thetaSup (baseΩ τ) (n + 1) 0) = 0 := by
    unfold tsIndex
    rw [locLen_thetaSup_eq_one_of_ladder L n]
    simp [Nat.findGreatest]
  exact dif_neg (by simp [ix])

/-- **Global repaired-Wilken `κ` fixed point on the entire cofinal tower (`n : ℕ`):**
`fixedOps.kappa [] (towerID n) = towerID n`. -/
theorem fixedOps_kappa_towerID (n : ℕ) :
    fixedOps.kappa [] (towerID n) = towerID n := by
  have ep : IsEps (towerID n) := by
    rw [towerID_eq_thetaSup]; exact HeightTowerLocChains.isEps_thetaSup n
  have hi : towerID n < infOp 1 := infOp_one.symm ▸ towerID_lt_W n
  rw [first_sector_fixed_kappa_eval (epsP₁₉ ep) hi]
  exact eval_singleton_towerID n

/-- **Global repaired-Wilken `κ` fixed point on every `alphaPlus stdΩ (towerID n)` (`n : ℕ`):**
`fixedOps.kappa [] (alphaPlus stdΩ (towerID n)) = alphaPlus stdΩ (towerID n)`. -/
theorem fixedOps_kappa_alphaPlus_towerID (n : ℕ) :
    fixedOps.kappa [] (alphaPlus stdΩ (towerID n)) = alphaPlus stdΩ (towerID n) := by
  have ep : IsEps (alphaPlus stdΩ (towerID n)) := isEps_alphaPlus_towerID n
  have hi : alphaPlus stdΩ (towerID n) < infOp 1 :=
    infOp_one.symm ▸ alphaPlus_towerID_lt_oneInf n
  rw [first_sector_fixed_kappa_eval (epsP₁₉ ep) hi]
  exact eval_singleton_alphaPlus_towerID n

/-! ### Section 2: All-Base Exact `muBase` and `lambdaOp` Along Every Descent Tower -/

section AllBaseMuLambda

theorem zetaDeg_nest_of_base {τ : O} (hτ : IsE1 τ) (k : ℕ) :
    zetaDeg (baseΩ τ) (nest (baseΩ τ) (k + 1) 0) = 0 := by
  let L := baseLadder hτ
  rw [← thetaSup_eq_nest L (Nat.succ_pos k)]
  apply zetaDeg_eq_zero_iff.2
  right; left
  exact argE_thetaSup_of_ladder L k

/-- At `k = 0`, `nest (baseΩ τ) 1 0 = thetaLim (baseΩ τ) 0 (baseΩ τ 1)` has `muBase τ = ω`. -/
theorem nest_one_eq_thetaLim_Omega1 {τ : O} (hτ : IsE1 τ) :
    nest (baseΩ τ) 1 0 = thetaLim (baseΩ τ) 0 (baseΩ τ 1) := by
  let L := baseLadder hτ
  rw [← thetaSup_eq_nest L (Nat.succ_pos 0), thetaSup_eq_thetaLim_nest_of_ladder L 0]
  have h11 : nest (baseΩ τ) 1 1 = baseΩ τ 1 := by
    rw [nest, if_neg (lt_irrefl _)]
    exact thetaLim_zero L 1
  rw [h11]

theorem muBase_nest_one {τ : O} (hτ : IsE1 τ) :
    muBase τ (nest (baseΩ τ) 1 0) = ω := by
  rw [nest_one_eq_thetaLim_Omega1 hτ]
  exact Wilken2021W28FirstEpsilonBand.first_theta_mu τ hτ

/-- At `k = 0`, `lambdaOp (baseΩ τ) (baseΩ a) a = a` where `a = nest (baseΩ τ) 1 0`. -/
theorem lambdaOp_nest_one {τ : O} (hτ : IsE1 τ) :
    let a := nest (baseΩ τ) 1 0
    lambdaOp (baseΩ τ) (baseΩ a) a = a := by
  intro a
  let L := baseLadder hτ
  have ha_eq : a = thetaSup (baseΩ τ) 1 0 := (thetaSup_eq_nest L (Nat.succ_pos 0)).symm
  have ha_eps : IsEps a := ha_eq ▸ isEps_thetaSup_of_ladder L 0
  let M := baseLadder (.inr ha_eps)
  have hT0 : IsTheta0 (baseΩ τ) a := ha_eq ▸ thetaSup_isTheta0_of_ladder L 0
  have hD : argD (baseΩ τ) a ≠ 0 := ha_eq ▸ argD_thetaSup_ne_zero_of_ladder L 0
  have hz : zetaDeg (baseΩ τ) a = 0 := zetaDeg_nest_of_base hτ 0
  have hlogw : logend (ω : O) = 1 := by
    have E := opow_logend_of_principal isPrincipal_add_omega0 omega0_ne_zero
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective (E.trans (opow_one ω).symm)
  have hch : chi (baseΩ a) (limPart (logend (ω : O))) = 0 := by
    rw [hlogw]
    have hp : limPart (1 : O) = 0 := by
      unfold limPart
      rw [Ordinal.div_eq_zero_of_lt one_lt_omega0, mul_zero]
    rw [hp]
    exact chi_of_lt (M.pos 0)
  have h314 := (lemma_3_14a L M (baseΩ_zero a) hT0 hD).2
  have hmu : muOp (baseΩ τ) (baseΩ a) a = ω := muBase_nest_one hτ
  rw [hmu, rhoOp_of_chi_zero hch, hlogw, baseΩ_zero, mul_one, hz, add_zero] at h314
  exact h314

/-- At `k + 1`, `muBase τ (nest (baseΩ τ) (k + 2) 0) = nest (baseΩ a) (k + 1) 0`. -/
theorem muBase_nest_succ_succ {τ : O} (hτ : IsE1 τ) (k : ℕ) :
    let a := nest (baseΩ τ) (k + 2) 0
    muBase τ a = nest (baseΩ a) (k + 1) 0 := by
  intro a
  let L := baseLadder hτ
  have ha_eq : a = thetaSup (baseΩ τ) (k + 2) 0 := (thetaSup_eq_nest L (Nat.succ_pos (k + 1))).symm
  have ha_eps : IsEps a := ha_eq ▸ isEps_thetaSup_of_ladder L (k + 1)
  have ha_inf : a < oneInf (baseΩ τ) := ha_eq ▸ thetaSup_lt_oneInf_of_ladder L (k + 1)
  have hM := baseLadder (.inr ha_eps)
  have hdesc := mu_nest_descends L hM (k + 2) (by omega) (baseΩ_zero a)
    (by simpa only [baseΩ_zero] using ha_inf)
  change muOp (baseΩ τ) (baseΩ a) (nest (baseΩ τ) (k + 2) 0) = nest (baseΩ a) (k + 1) 0
  simpa only [show k + 2 - 1 = k + 1 from rfl] using hdesc

private theorem rhoOp_of_eps_gt {a μ : O} (ha : IsEps a) (hμ : IsEps μ) (hlt : a < μ) :
    rhoOp (baseΩ a) μ = μ := by
  have hl : logend μ = μ := by
    have E := opow_logend_of_principal (principal_of_eps hμ) (one_lt_of_eps hμ).pos.ne'
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective (E.trans hμ.symm)
  have hw : (ω : O) ≤ μ := omega0_le_of_opow_self hμ
  have hdvd : (ω : O) ∣ μ := principal_dvd_of_le isPrincipal_add_omega0 omega0_ne_zero
    (principal_of_eps hμ) (one_lt_of_eps hμ).pos.ne' hw
  rw [rhoOp_of_mod_zero (by rw [hl]; exact Ordinal.mod_eq_zero_of_dvd hdvd), baseΩ_zero, hl]
  exact mul_absorb (epsMult₁₉ hμ) (one_lt_of_eps ha).pos hlt

/-- At `k + 1`, `lambdaOp (baseΩ τ) (baseΩ a) a = muBase τ a = nest (baseΩ a) (k + 1) 0`. -/
theorem lambdaOp_nest_succ_succ {τ : O} (hτ : IsE1 τ) (k : ℕ) :
    let a := nest (baseΩ τ) (k + 2) 0
    lambdaOp (baseΩ τ) (baseΩ a) a = muBase τ a := by
  intro a
  let L := baseLadder hτ
  have ha_eq : a = thetaSup (baseΩ τ) (k + 2) 0 := (thetaSup_eq_nest L (Nat.succ_pos (k + 1))).symm
  have ha_eps : IsEps a := ha_eq ▸ isEps_thetaSup_of_ladder L (k + 1)
  let M := baseLadder (.inr ha_eps)
  have hT0 : IsTheta0 (baseΩ τ) a := ha_eq ▸ thetaSup_isTheta0_of_ladder L (k + 1)
  have hD : argD (baseΩ τ) a ≠ 0 := ha_eq ▸ argD_thetaSup_ne_zero_of_ladder L (k + 1)
  have hz : zetaDeg (baseΩ τ) a = 0 := zetaDeg_nest_of_base hτ (k + 1)
  have hmu_eq : muBase τ a = nest (baseΩ a) (k + 1) 0 := muBase_nest_succ_succ hτ k
  have hμ_eps : IsEps (muBase τ a) := by
    rw [hmu_eq, ← thetaSup_eq_nest M (Nat.succ_pos k)]
    exact isEps_thetaSup_of_ladder M k
  have hμ_gt : a < muBase τ a := by
    rw [hmu_eq, ← thetaSup_eq_nest M (Nat.succ_pos k)]
    simpa only [baseΩ_zero] using Omega0_lt_thetaSup_of_ladder M k
  have h314 := (lemma_3_14a L M (baseΩ_zero a) hT0 hD).2
  change lambdaOp (baseΩ τ) (baseΩ a) a = rhoOp (baseΩ a) (muBase τ a) + zetaDeg (baseΩ τ) a at h314
  rw [h314, rhoOp_of_eps_gt ha_eps hμ_eps hμ_gt, hz, add_zero]

/-- Specialization at `τ = 1`, `n = 0` (`towerID 0 = ε₀`): `lambdaOp stdΩ (baseΩ ε₀) ε₀ = ε₀`. -/
theorem lambdaOp_towerID_zero :
    lambdaOp stdΩ (baseΩ (towerID 0)) (towerID 0) = towerID 0 := by
  have h0 : towerID 0 = nest stdΩ 1 0 := by
    rw [towerID_eq_thetaSup, thetaSup_eq_nest stdLadder (Nat.succ_pos 0)]
  have h := lambdaOp_nest_one (.inl rfl : IsE1 (1 : O))
  simpa only [baseΩ_one, ← h0] using h

/-- Specialization at `τ = 1`, `n + 1` (`towerID (n + 1)`):
`lambdaOp stdΩ (baseΩ (towerID (n + 1))) (towerID (n + 1)) = muBase 1 (towerID (n + 1))`. -/
theorem lambdaOp_towerID_succ (n : ℕ) :
    lambdaOp stdΩ (baseΩ (towerID (n + 1))) (towerID (n + 1)) = muBase 1 (towerID (n + 1)) := by
  have hn : towerID (n + 1) = nest stdΩ (n + 2) 0 := by
    rw [towerID_eq_thetaSup, thetaSup_eq_nest stdLadder (Nat.succ_pos (n + 1))]
  have h := lambdaOp_nest_succ_succ (.inl rfl : IsE1 (1 : O)) n
  simpa only [baseΩ_one, ← hn] using h

end AllBaseMuLambda

/-! ### Section 3: Exact `eval` and `tsExt` Along Every Prefix of `muTowerReference 1 (n + 1)` -/

section TowerChainEval

/-- The bottom tip (last entry) of `muTowerReference τ (n + 1)`. -/
def towerTip (τ : O) : ℕ → O
  | 0 => nest (baseΩ τ) 1 0
  | n + 1 => towerTip (nest (baseΩ τ) (n + 2) 0) n

theorem towerTip_one_zero : towerTip 1 0 = towerID 0 := by
  rw [towerTip, baseΩ_one, towerID_eq_thetaSup, thetaSup_eq_nest stdLadder (Nat.succ_pos 0)]

theorem towerTip_one_one : towerTip 1 1 = nextEps (towerID 1) := by
  rw [towerTip, towerTip, baseΩ_one]
  have h1 : nest stdΩ 2 0 = towerID 1 := by
    rw [towerID_eq_thetaSup, thetaSup_eq_nest stdLadder (Nat.succ_pos 1)]
  rw [h1]
  have heps : IsEps (towerID 1) := by
    rw [towerID_eq_thetaSup]; exact HeightTowerLocChains.isEps_thetaSup 1
  exact nest_baseΩ_one_eq_nextEps heps

theorem muTowerReference_ne_nil (τ : O) (n : ℕ) : muTowerReference τ (n + 1) ≠ [] := by
  rw [muTowerReference]; simp

theorem muTowerReference_getLast (τ : O) (n : ℕ) :
    (muTowerReference τ (n + 1)).getLast (muTowerReference_ne_nil τ n) = towerTip τ n := by
  induction n generalizing τ with
  | zero => simp [muTowerReference, towerTip]
  | succ n ih =>
    have hdef : muTowerReference τ (n + 2) =
        nest (baseΩ τ) (n + 2) 0 :: muTowerReference (nest (baseΩ τ) (n + 2) 0) (n + 1) := by
      rw [muTowerReference]
    simp only [hdef, List.getLast_cons (muTowerReference_ne_nil _ n), towerTip]
    exact ih _

private abbrev PrincipalValue := {b : O // IsAddPrincipal b}

private def multiplier (s : List O) : O :=
  if IsAddPrincipal (Wilken2021W25Evaluator.evalStep s).2 then
    (Wilken2021W25Evaluator.evalStep s).2
  else 1

private theorem multiplier_principal (s : List O) : IsAddPrincipal (multiplier s) := by
  unfold multiplier; split
  · assumption
  · exact ⟨isPrincipal_add_one, one_ne_zero⟩

private def valueBody (s : List O) (rec : ∀ r, Wilken2021W25Evaluator.EvalCall r s → PrincipalValue) :
    PrincipalValue :=
  let b := multiplier s
  if e : ∃ r, Wilken2021W25Evaluator.EvalCall r s then
    let v := rec e.choose e.choose_spec
    ⟨v.val * b, eval_mul_principal v.property (multiplier_principal s)⟩
  else ⟨b, multiplier_principal s⟩

private def valueAcc (s : List O) (h : Acc Wilken2021W25Evaluator.EvalCall s) : PrincipalValue :=
  Acc.rec (motive := fun _ _ => PrincipalValue) (fun x _ ih => valueBody x ih) h

private theorem valueAcc_eq (s : List O) (h : Acc Wilken2021W25Evaluator.EvalCall s) :
    valueAcc s h = valueBody s (fun r e => valueAcc r (h.inv e)) := by cases h; rfl

private theorem eval_stop {s : List O} {b : O} (P : IsAddPrincipal b)
    (E : Wilken2021W25Evaluator.evalStep s = (none, b)) : eval s = b := by
  have no : ¬ ∃ r, Wilken2021W25Evaluator.EvalCall r s := by
    simp [Wilken2021W25Evaluator.EvalCall, E]
  have acc : Acc Wilken2021W25Evaluator.EvalCall s := .intro _ fun r R => (no ⟨r, R⟩).elim
  change (if h : Acc Wilken2021W25Evaluator.EvalCall s then (valueAcc s h).val else 1) = b
  rw [dif_pos acc, valueAcc_eq, valueBody, dif_neg no]
  simp [multiplier, E, P]

private theorem evalRoot_first_sector {x : O} (hx : x < infOp 1) : evalRoot x = 0 := by
  have Z := upsilonSeg_eq_zero_iff.2 (hx.trans_eq upsilon_one.symm)
  simp [evalRoot, Z, upsilon_zero]

private theorem evalBase_first_sector {x : O} (hx : x < infOp 1) : evalBase x = 1 := by
  have Z := upsilonSeg_eq_zero_iff.2 (hx.trans_eq upsilon_one.symm)
  simp [evalBase, evalRoot, Z, upsilon_zero]

/-- **Generic singleton-block evaluation:** for any strictly increasing list `p ++ [b]` of
epsilon numbers `< infOp 1` whose initial `tsBase 1` and every adjacent `tsBase` are singletons,
`eval (p ++ [b]) = b`. -/
theorem eval_singleton_chain {p : List O} {b : O}
    (hall_eps : ∀ x ∈ p ++ [b], IsEps x)
    (hall_inf : ∀ x ∈ p ++ [b], x < infOp 1)
    (hinc : List.Pairwise (· < ·) (p ++ [b]))
    (hts : ∀ i (hi : i < (p ++ [b]).length),
      let a := (p ++ [b])[i]
      let prev := if _ : i = 0 then (1 : O) else (p ++ [b])[i - 1]'(by omega)
      tsBase prev a = [a]) :
    eval (p ++ [b]) = b := by
  have hb_eps : IsEps b := hall_eps b (by simp)
  have hb_P : IsAddPrincipal b := epsP₁₉ hb_eps
  have hb_M : IsMultPrincipal b := epsMult₁₉ hb_eps
  have hmnf : mnfFactors b = [b] := mnf_single hb_M hb_P
  have hhead : mnfHead b = b := by unfold mnfHead; rw [hmnf]; rfl
  have hprev_eq : evalPrev p b =
      if h0 : p.length = 0 then (1 : O) else p[p.length - 1]'(by omega) := by
    unfold evalPrev
    cases hp : p with
    | nil =>
      simp only [List.getLast?_nil, List.headD_nil, Option.getD_none, List.length_nil, ↓reduceDIte]
      exact evalBase_first_sector (hall_inf b (by simp))
    | cons x xs =>
      have hne : (x :: xs) ≠ [] := by simp
      have hlen : (x :: xs).length ≠ 0 := by simp
      rw [dif_neg hlen, List.getLast?_eq_some_getLast hne, Option.getD_some,
        List.getLast_eq_getElem]
  have hprev_lt : evalPrev p b < b := by
    rw [hprev_eq]
    split_ifs with h0
    · exact one_lt_of_eps hb_eps
    · have hlt : p.length - 1 < p.length := by omega
      have hmem : p[p.length - 1]'hlt ∈ p := List.getElem_mem hlt
      exact (List.pairwise_append.1 hinc).2.2 _ hmem b (by simp)
  have hn2 : ¬ EvalC2 p b := by
    intro h
    rw [EvalC2, hhead] at h
    exact hprev_lt.not_ge h.2
  have hn3 : ¬ EvalC3 p b := by
    intro h
    have hk := h.2.2.1
    rw [hmnf] at hk
    simp at hk
  have hfinal : evalFinalBlock p b = [b] := by
    rw [evalFinalBlock, if_neg hprev_lt.not_ge, if_neg hn3, hhead]
    have hi : p.length < (p ++ [b]).length := by simp
    have hts_b := hts p.length hi
    dsimp only at hts_b
    have ha_eq : (p ++ [b])[p.length]'hi = b := by simp
    rw [ha_eq] at hts_b
    rw [hprev_eq]
    split_ifs at hts_b ⊢ with h0
    · exact hts_b
    · have hlt : p.length - 1 < p.length := by omega
      have hp_eq : (p ++ [b])[p.length - 1]'(by omega) = p[p.length - 1]'hlt :=
        List.getElem_append_left hlt
      rwa [hp_eq] at hts_b
  have hdrop : p.dropWhile (fun a => decide (a = evalRoot a)) = p := by
    cases hp : p with
    | nil => rfl
    | cons x xs =>
      rw [List.dropWhile_cons]
      have hx_eps : IsEps x := hall_eps x (by simp [hp])
      have hx_inf : x < infOp 1 := hall_inf x (by simp [hp])
      have hne : x ≠ evalRoot x := by
        rw [evalRoot_first_sector hx_inf]
        exact (zero_lt_one.trans (one_lt_of_eps hx_eps)).ne'
      simp [hne]
  have hpivot : evalPivot p b = none := by
    unfold evalPivot
    suffices hfil : ((evalBlocks p b).filter fun z => decide (1 < z.2.length)) = [] by
      rw [hfil]; rfl
    rw [List.filter_eq_nil_iff]
    intro z hz
    simp only [decide_eq_true_eq, not_lt]
    unfold evalBlocks at hz
    rw [hdrop] at hz
    dsimp only at hz
    rw [Nat.sub_self] at hz
    rcases List.mem_append.1 hz with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1
      rw [List.mem_range] at hi
      dsimp only
      have ha_eq : p[i]?.getD 1 = p[i]'hi := by rw [List.getElem?_eq_getElem hi]; rfl
      rw [Nat.zero_add, ha_eq]
      have hi' : i < (p ++ [b]).length := by simp; omega
      have hts_i := hts i hi'
      dsimp only at hts_i
      have hget : (p ++ [b])[i]'hi' = p[i]'hi := List.getElem_append_left hi
      rw [hget] at hts_i
      have hprev_i : evalPrev (p.take i) (p[i]'hi) =
          if h0 : i = 0 then (1 : O) else (p ++ [b])[i - 1]'(by omega) := by
        unfold evalPrev
        split_ifs with h0
        · subst h0
          simp only [List.take_zero, List.getLast?_nil, List.headD_nil, Option.getD_none]
          exact evalBase_first_sector (hall_inf (p[0]'hi) (List.mem_append_left _ (List.getElem_mem hi)))
        · have hne : p.take i ≠ [] := by
            apply List.ne_nil_of_length_pos
            rw [List.length_take, Nat.min_eq_left hi.le]
            omega
          rw [List.getLast?_eq_some_getLast hne, Option.getD_some, List.getLast_eq_getElem]
          have hlen_t : (p.take i).length = i := by rw [List.length_take, Nat.min_eq_left hi.le]
          have hlt1 : i - 1 < p.length := by omega
          have hlt2 : i - 1 < (p.take i).length := by omega
          calc (p.take i)[(p.take i).length - 1] = (p.take i)[i - 1]'hlt2 := by congr 1; omega
            _ = p[i - 1]'hlt1 := List.getElem_take
            _ = (p ++ [b])[i - 1]'(by omega) := (List.getElem_append_left hlt1).symm
      rw [hprev_i, hts_i]
      simp
    · rw [List.mem_singleton] at h2
      subst h2
      dsimp only
      rw [hfinal]
      simp
  have hstep : Wilken2021W25Evaluator.evalStep (p ++ [b]) = (none, b) := by
    change Wilken2021W25Evaluator.evalPlan (p ++ [b]).dropLast (evalLast (p ++ [b])) = (none, b)
    have hdl : (p ++ [b]).dropLast = p := List.dropLast_concat
    have hlast : evalLast (p ++ [b]) = b := by unfold evalLast; simp
    rw [hdl, hlast, Wilken2021W25Evaluator.evalPlan, if_neg hn2, if_neg hn3]
    simp [repairedFourth, hpivot]
  exact eval_stop hb_P hstep

/-- Structural invariants of `muTowerReference τ (n + 1)` for any `τ ∈ E₁`. -/
theorem muTowerReference_props {τ : O} (hτ : IsE1 τ) (n : ℕ) :
    let s := muTowerReference τ (n + 1)
    (∀ x ∈ s, τ < x ∧ IsEps x ∧ x < infOp τ) ∧
    List.Pairwise (· < ·) s ∧
    (∀ i (hi : i < s.length),
      let prev := if _ : i = 0 then τ else s[i - 1]'(by omega)
      tsBase prev (s[i]'hi) = [s[i]'hi]) := by
  induction n generalizing τ with
  | zero =>
    have hdef : muTowerReference τ 1 = [nest (baseΩ τ) 1 0] := by simp [muTowerReference]
    simp only [hdef]
    let L := baseLadder hτ
    set a := nest (baseΩ τ) 1 0
    have ha_eq : a = thetaSup (baseΩ τ) 1 0 := (thetaSup_eq_nest L (Nat.succ_pos 0)).symm
    have hlo : τ < a := ha_eq ▸ (by simpa only [baseΩ_zero] using Omega0_lt_thetaSup_of_ladder L 0)
    have hep : IsEps a := ha_eq ▸ isEps_thetaSup_of_ladder L 0
    have hhi : a < infOp τ := nest_lt_infOp hτ 0
    refine ⟨by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨hlo, hep, hhi⟩,
      List.pairwise_singleton _ _, ?_⟩
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa only [↓reduceDIte, List.getElem_cons_zero] using tsBase_nest_eq_singleton hτ 0
  | succ n ih =>
    have hdef : muTowerReference τ (n + 2) =
        nest (baseΩ τ) (n + 2) 0 :: muTowerReference (nest (baseΩ τ) (n + 2) 0) (n + 1) := by
      rw [muTowerReference]
    simp only [hdef]
    let L := baseLadder hτ
    set a := nest (baseΩ τ) (n + 2) 0
    have ha_eq : a = thetaSup (baseΩ τ) (n + 2) 0 :=
      (thetaSup_eq_nest L (Nat.succ_pos (n + 1))).symm
    have hlo : τ < a := ha_eq ▸ (by simpa only [baseΩ_zero] using Omega0_lt_thetaSup_of_ladder L (n + 1))
    have hep : IsEps a := ha_eq ▸ isEps_thetaSup_of_ladder L (n + 1)
    have hhi : a < infOp τ := nest_lt_infOp hτ (n + 1)
    have hinf_eq : infOp a = infOp τ := infOp_eq_of_mem_Ico hτ (.inr hep) hlo.le hhi
    obtain ⟨htl_mem, htl_pw, htl_ts⟩ := ih (.inr hep)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ⟨hlo, hep, hhi⟩
      · obtain ⟨hax, hx_eps, hx_inf⟩ := htl_mem x hx'
        exact ⟨hlo.trans hax, hx_eps, hinf_eq ▸ hx_inf⟩
    · rw [List.pairwise_cons]
      exact ⟨fun x hx => (htl_mem x hx).1, htl_pw⟩
    · intro i hi
      cases i with
      | zero =>
        simpa only [↓reduceDIte, List.getElem_cons_zero] using tsBase_nest_eq_singleton hτ (n + 1)
      | succ j =>
        have hj : j < (muTowerReference a (n + 1)).length := by simpa using hi
        have hts_j := htl_ts j hj
        cases j with
        | zero =>
          simpa only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, List.getElem_cons_zero,
            List.getElem_cons_succ] using hts_j
        | succ k =>
          simpa only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
            List.getElem_cons_succ] using hts_j

/-- **Exact `eval` and `tsExt` along every non-empty prefix of `muTowerReference 1 (n + 1)`:**
for every `n : ℕ` and `1 ≤ k ≤ n + 1`, letting `t := (muTowerReference 1 (n + 1)).take k` and
`b := t.getLast _`, we have `eval t = b` and `tsExt b = t`. -/
theorem eval_muTowerReference_take_eq_last (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    let s := muTowerReference 1 (n + 1)
    let t := s.take k
    have hne : t ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [List.length_take, muTowerReference_length, Nat.min_eq_left hkn]
      omega
    eval t = t.getLast hne ∧ tsExt (t.getLast hne) = t := by
  intro s t hne
  obtain ⟨hmem, hpw, hts⟩ := muTowerReference_props (.inl rfl : IsE1 (1 : O)) n
  have ht_eq : t = t.dropLast ++ [t.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hlen_t : t.length = k := by
    rw [List.length_take, muTowerReference_length, Nat.min_eq_left hkn]
  have hsub : ∀ x ∈ t, x ∈ s := fun x hx => List.mem_of_mem_take hx
  have hev : eval t = t.getLast hne := by
    conv_lhs => rw [ht_eq]
    refine eval_singleton_chain
      (fun x hx => (hmem x (hsub x (ht_eq.symm ▸ hx))).2.1)
      (fun x hx => (hmem x (hsub x (ht_eq.symm ▸ hx))).2.2)
      (ht_eq ▸ hpw.take) ?_
    intro i hi
    have hi_t : i < t.length := by rwa [← ht_eq] at hi
    have hi_s : i < s.length := hi_t.trans_le (by rw [hlen_t, muTowerReference_length]; exact hkn)
    have hts_i := hts i hi_s
    have hget1 : (t.dropLast ++ [t.getLast hne])[i]'hi = s[i]'hi_s := by
      simp only [← ht_eq]; exact List.getElem_take
    rw [hget1]
    split_ifs at hts_i ⊢ with h0
    · exact hts_i
    · have hlt1 : i - 1 < t.length := by omega
      have hget0 : (t.dropLast ++ [t.getLast hne])[i - 1]'(by omega) = s[i - 1]'(by omega) := by
        simp only [← ht_eq]; exact List.getElem_take
      rwa [hget0]
  have hband := eval_muTowerReference_take_in_band n hk1 hkn
  have hts_ext : tsExt (t.getLast hne) = t := by
    rw [← hev]
    exact hband.2.2.2.2.2
  exact ⟨hev, hts_ext⟩

/-- Exact evaluation of the full descent chain `muTowerReference 1 (n + 1)`:
`eval (muTowerReference 1 (n + 1)) = towerTip 1 n` and `tsExt (towerTip 1 n) = muTowerReference 1 (n + 1)`. -/
theorem eval_muTowerReference_eq_towerTip (n : ℕ) :
    eval (muTowerReference 1 (n + 1)) = towerTip 1 n ∧
    tsExt (towerTip 1 n) = muTowerReference 1 (n + 1) := by
  have h := eval_muTowerReference_take_eq_last n (k := n + 1) (Nat.succ_pos n) le_rfl
  have htake : (muTowerReference 1 (n + 1)).take (n + 1) = muTowerReference 1 (n + 1) :=
    List.take_of_length_le (muTowerReference_length 1 (n + 1)).le
  have hne : (muTowerReference 1 (n + 1)).take (n + 1) ≠ [] := by
    rw [htake]; exact muTowerReference_ne_nil 1 n
  have hlast : ((muTowerReference 1 (n + 1)).take (n + 1)).getLast hne = towerTip 1 n := by
    simpa only [htake] using muTowerReference_getLast 1 n
  exact ⟨by rw [← htake, ← hlast]; exact h.1, by rw [← htake, ← hlast]; exact h.2⟩

theorem towerTip_isEps {τ : O} (hτ : IsE1 τ) (n : ℕ) : IsEps (towerTip τ n) := by
  have hmem := (muTowerReference_props hτ n).1 (towerTip τ n)
    (muTowerReference_getLast τ n ▸ List.getLast_mem (muTowerReference_ne_nil τ n))
  exact hmem.2.1

theorem towerTip_lt_infOp {τ : O} (hτ : IsE1 τ) (n : ℕ) : towerTip τ n < infOp τ := by
  have hmem := (muTowerReference_props hτ n).1 (towerTip τ n)
    (muTowerReference_getLast τ n ▸ List.getLast_mem (muTowerReference_ne_nil τ n))
  exact hmem.2.2

theorem towerTip_gt_base {τ : O} (hτ : IsE1 τ) (n : ℕ) : τ < towerTip τ n := by
  have hmem := (muTowerReference_props hτ n).1 (towerTip τ n)
    (muTowerReference_getLast τ n ▸ List.getLast_mem (muTowerReference_ne_nil τ n))
  exact hmem.1

/-- `muBase 1 (towerTip 1 n) = ω` for every `n : ℕ`: at `n = 0`, `towerTip 1 0 = ε₀`,
and at `n ≥ 1`, `towerTip 1 n = nextEps (penultimate)`. -/
theorem muBase_one_towerTip (n : ℕ) : muBase 1 (towerTip 1 n) = ω := by
  cases n with
  | zero =>
    rw [towerTip_one_zero]
    exact muBase_one_towerID_zero
  | succ n =>
    have hprev : ∀ {τ : O} (hτ : IsE1 τ) (k : ℕ),
        ∃ u : O, IsEps u ∧ u < infOp τ ∧ towerTip τ (k + 1) = nextEps u := by
      intro τ hτ k
      induction k generalizing τ with
      | zero =>
        let L := baseLadder hτ
        set a := nest (baseΩ τ) 2 0
        have ha_eq : a = thetaSup (baseΩ τ) 2 0 := (thetaSup_eq_nest L (Nat.succ_pos 1)).symm
        have ha_eps : IsEps a := ha_eq ▸ isEps_thetaSup_of_ladder L 1
        have ha_inf : a < infOp τ := nest_lt_infOp hτ 1
        exact ⟨a, ha_eps, ha_inf, nest_baseΩ_one_eq_nextEps ha_eps⟩
      | succ k ih =>
        let L := baseLadder hτ
        set a := nest (baseΩ τ) (k + 3) 0
        have ha_eq : a = thetaSup (baseΩ τ) (k + 3) 0 :=
          (thetaSup_eq_nest L (Nat.succ_pos (k + 2))).symm
        have ha_eps : IsEps a := ha_eq ▸ isEps_thetaSup_of_ladder L (k + 2)
        have ha_lo : τ < a := ha_eq ▸ (by simpa only [baseΩ_zero] using Omega0_lt_thetaSup_of_ladder L (k + 2))
        have ha_inf : a < infOp τ := nest_lt_infOp hτ (k + 2)
        obtain ⟨u, hu_eps, hu_inf, hu_eq⟩ := ih (.inr ha_eps)
        exact ⟨u, hu_eps, infOp_eq_of_mem_Ico hτ (.inr ha_eps) ha_lo.le ha_inf ▸ hu_inf, hu_eq⟩
    obtain ⟨u, _, hu_inf, hu_eq⟩ := hprev (.inl rfl : IsE1 (1 : O)) n
    rw [hu_eq]
    exact muBase_one_nextEps hu_inf

/-- **Exact evaluation of `muTowerReference 1 (n + 1) ++ [ω]`:**
`eval (muTowerReference 1 (n + 1) ++ [ω]) = towerTip 1 n * ω` for every `n : ℕ`. -/
theorem eval_muTowerReference_omega (n : ℕ) :
    eval (muTowerReference 1 (n + 1) ++ [ω]) = towerTip 1 n * ω := by
  set z := towerTip 1 n
  set s := muTowerReference 1 (n + 1)
  have hze : IsEps z := towerTip_isEps (.inl rfl) n
  have hzI : z < infOp 1 := towerTip_lt_infOp (.inl rfl) n
  have hts_ext : tsExt z = s := (eval_muTowerReference_eq_towerTip n).2
  have hseg : upsilonSeg z = (0, 0) := upsilonSeg_eq_zero_iff.2 (hzI.trans_eq upsilon_one.symm)
  have hts : tsBase 1 z = s := by simpa [tsExt, hseg, upsilon_zero, tsBase] using hts_ext
  have hs_ne : s ≠ [] := muTowerReference_ne_nil 1 n
  have hs_eq : s = s.dropLast ++ [z] := by
    change s = s.dropLast ++ [towerTip 1 n]
    rw [← muTowerReference_getLast 1 n]
    exact (List.dropLast_append_getLast hs_ne).symm
  have hts_split : tsBase 1 z = s.dropLast ++ [z] := hts.trans hs_eq
  have hprev_lt : s.dropLast.reverse.headD 1 < z := by
    cases hdl : s.dropLast.reverse with
    | nil => exact one_lt_of_eps hze
    | cons u us =>
      have hu_mem : u ∈ s.dropLast := by
        have : u ∈ s.dropLast.reverse := by rw [hdl]; simp
        exact List.mem_reverse.1 this
      have hpw : List.Pairwise (· < ·) s := (muTowerReference_props (.inl rfl : IsE1 (1 : O)) n).2.1
      rw [hs_eq] at hpw
      exact (List.pairwise_append.1 hpw).2.2 u hu_mem z (by simp)
  have hjoin := case2_join_base (.inl rfl : IsE1 (1 : O)) (epsP₁₉ hze)
    (one_lt_of_eps hze) hzI (c := s.dropLast) hts_split hze hprev_lt
    (one_lt_of_eps hze) hzI [ω] (by simp)
    (show InMNF [ω] from ⟨by simp, by
      intro x hx; simp at hx; subst hx
      exact ⟨multPrincipal_edges.2, ⟨isPrincipal_add_omega0, omega0_ne_zero⟩⟩⟩)
    (by intro x hx; simp at hx; subst hx; exact omega0_le_of_opow_self hze)
    (by simp only [List.prod_singleton, show z = towerTip 1 n from rfl, muBase_one_towerTip n]; exact le_rfl)
  rw [hts] at hjoin
  have hzwI : z * ω < infOp 1 :=
    (epsMult₁₉ (opow_infOp (.inl rfl))).1 hzI ((omega0_le_of_opow_self hze).trans_lt hzI)
  have hseg2 : upsilonSeg (z * ω) = (0, 0) :=
    upsilonSeg_eq_zero_iff.2 (hzwI.trans_eq upsilon_one.symm)
  have he : tsExt (z * ω) = s ++ [ω] := by
    simpa [tsExt, hseg2, upsilon_zero, tsBase] using hjoin
  exact he ▸ (repaired_thm336.2.2.1 (z * ω)
    (eval_mul_principal (epsP₁₉ hze) ⟨isPrincipal_add_omega0, omega0_ne_zero⟩))

end TowerChainEval

/-! ### Section 4: Exact Closed-Form Repaired-Wilken `trackingPair` and Global Wall for All `towerID n` -/

section RepairedTowerWalls

private theorem primaryBlock_fullRefs (st : Stack primaryBlock) :
    st.fullRefs = st.refs := by
  unfold Stack.fullRefs
  simp [primaryBlock, segPrefix]

private theorem add_absorb_mul_omega {x z : O} (hz : IsEps z) (hxz : x ≤ z) :
    x + (z * ω + z) = z * ω + z := by
  have hz0 : 0 < z := (one_lt_of_eps hz).pos
  have hzω : z < z * ω := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 hz0
  have hp : IsAddPrincipal (z * ω) :=
    eval_mul_principal (epsP₁₉ hz) ⟨isPrincipal_add_omega0, omega0_ne_zero⟩
  rw [← add_assoc, hp.1.add_eq_right (hxz.trans_lt hzω)]

/-- **Core downward recursion along `muTowerReference 1 (n + 1)`:**
at every legal stack prefix `st` of `muTowerReference 1 (n + 1)` with remaining depth `k`
and next entry `a := nest (baseΩ st.base) (k + 1) 0`, the repaired Wilken fixed point
evaluates to `(a, towerTip 1 n * ω + towerTip 1 n)`. -/
theorem localCountableFix_muTowerReference (n : ℕ) :
    ∀ (k : ℕ) (st : Stack primaryBlock) (hL : st.Legal)
      (_ : st.refs ++ muTowerReference st.base (k + 1) = muTowerReference 1 (n + 1))
      (hcap : nest (baseΩ st.base) (k + 1) 0 ≤ st.cap),
      let a := nest (baseΩ st.base) (k + 1) 0
      have ha_inf : a < infOp st.base := nest_lt_infOp (st.baseE hL) k
      localCountableFix (⟨st, a, hL, hcap, ha_inf⟩ : State primaryBlock) =
        (a, towerTip 1 n * ω + towerTip 1 n) := by
  intro k
  induction k with
  | zero =>
    intro st hL hchain hcap a ha_inf
    let L := baseLadder (st.baseE hL)
    set z := towerTip 1 n
    let s : State primaryBlock := ⟨st, a, hL, hcap, ha_inf⟩
    have ha_eq : a = thetaSup (baseΩ st.base) 1 0 := (thetaSup_eq_nest L (Nat.succ_pos 0)).symm
    have ha_eps : IsEps a := ha_eq ▸ isEps_thetaSup_of_ladder L 0
    have hup : st.base < a := ha_eq ▸ (by simpa only [baseΩ_zero] using Omega0_lt_thetaSup_of_ladder L 0)
    have hfull_eq : st.refs ++ [a] = muTowerReference 1 (n + 1) := by
      simpa only [muTowerReference] using hchain
    have haz : a = z := by
      have hlast1 : (st.refs ++ [a]).getLast (by simp) = a := List.getLast_concat
      have hlast2 : (muTowerReference 1 (n + 1)).getLast (muTowerReference_ne_nil 1 n) = z :=
        muTowerReference_getLast 1 n
      calc a = (st.refs ++ [a]).getLast (by simp) := hlast1.symm
        _ = (muTowerReference 1 (n + 1)).getLast (muTowerReference_ne_nil 1 n) := by
              congr 1
        _ = z := hlast2
    have hev_full : eval (st.refs ++ [a]) = a := by
      rw [hfull_eq, (eval_muTowerReference_eq_towerTip n).1, haz]
    have hpw := (muTowerReference_props (.inl rfl : IsE1 (1 : O)) n).2.1
    rw [← hfull_eq] at hpw
    have hall_lt : ∀ b ∈ st.refs, b < a := fun b hb =>
      (List.pairwise_append.1 hpw).2.2 b hb a (by simp)
    have hsk : (localCountableFix s).1 = a := by
      have hcut : activeCut st a = st.refs := by
        unfold activeCut
        have hflo : primaryBlock.floor < a := by
          rw [primary_floor]; exact one_lt_of_eps ha_eps
        rw [if_pos hflo, primaryBlock_fullRefs]
        exact List.filter_eq_self.2 (fun b hb => decide_eq_true (hall_lt b hb))
      rw [repaired_principal_cut s (epsP₁₉ ha_eps), hcut, evalCut]
      have hmn : mnfFactors a = [a] := mnf_single (epsMult₁₉ ha_eps) (epsP₁₉ ha_eps)
      rw [hmn]
      simpa using hev_full
    let v := (epsilonCall s ha_eps hup).dst
    have hshape := epsilonCall_shape s ha_eps hup
    have hvx : v.x = a := by
      change (epsilonCall s ha_eps hup).dst.x = a
      rw [hshape.2]
      exact lambdaOp_nest_one (st.baseE hL)
    have hvb : v.stack.base = a := by
      change (epsilonCall s ha_eps hup).dst.stack.base = a
      rw [hshape.1]; rfl
    have hve : v.stack.fullRefs = st.refs ++ [a] := by
      change (epsilonCall s ha_eps hup).dst.stack.fullRefs = st.refs ++ [a]
      rw [hshape.1, primaryBlock_fullRefs]; rfl
    have hvtot : (localCountableFix v).total = a := by
      let u : State primaryBlock :=
        ⟨v.stack, v.stack.base, v.legal, stack_base_cap v.legal, lt_infOp (v.stack.baseE v.legal)⟩
      have hvu : v = u := by
        have hb : v.x = v.stack.base := hvx.trans hvb.symm
        obtain ⟨stack, x, leg, cap, inside⟩ := v
        change x = stack.base at hb
        subst x; rfl
      have hV := local_kappa_at_stack_base v.stack v.legal (by rw [hve]; simp) (hvb.symm ▸ ha_eps)
      change (localCountableFix u).1 = eval v.stack.fullRefs at hV
      rw [← hvu, hve, hev_full] at hV
      have hz2 : (localCountableFix v).2 = 0 := by
        rw [localCountableFix, localFix_unfold, repairedBody, body]
        simp [selectPlan, hvx, hvb, epsP₁₉ ha_eps, (one_lt_of_eps ha_eps).pos.ne']
      simp [Pair.total, hV, hz2]
    refine Prod.ext hsk ?_
    rw [localCountableFix, fixed_epsilon _ s ha_eps hup]
    change nuPrincipal s.enter.fullRefs s.enter.μ + (localCountableFix v).total = z * ω + z
    have hM : s.enter.μ = ω := muBase_nest_one (st.baseE hL)
    have href : s.enter.fullRefs = muTowerReference 1 (n + 1) := by
      change st.fullRefs ++ [a] = _
      rw [primaryBlock_fullRefs, hfull_eq]
    rw [hM, href, hvtot, haz]
    exact congrArg (· + z) (eval_muTowerReference_omega n)
  | succ k ih =>
    intro st hL hchain hcap a ha_inf
    let L := baseLadder (st.baseE hL)
    set z := towerTip 1 n
    let s : State primaryBlock := ⟨st, a, hL, hcap, ha_inf⟩
    have ha_eq : a = thetaSup (baseΩ st.base) (k + 2) 0 :=
      (thetaSup_eq_nest L (Nat.succ_pos (k + 1))).symm
    have ha_eps : IsEps a := ha_eq ▸ isEps_thetaSup_of_ladder L (k + 1)
    have hup : st.base < a :=
      ha_eq ▸ (by simpa only [baseΩ_zero] using Omega0_lt_thetaSup_of_ladder L (k + 1))
    set b := nest (baseΩ a) (k + 1) 0
    have hchain_split : (st.refs ++ [a]) ++ muTowerReference a (k + 1) = muTowerReference 1 (n + 1) := by
      simpa only [muTowerReference, List.append_assoc, List.singleton_append] using hchain
    have htake_a : (muTowerReference 1 (n + 1)).take (st.refs.length + 1) = st.refs ++ [a] := by
      rw [← hchain_split, List.take_left' (by simp)]
    have hlen_a : st.refs.length + 1 ≤ n + 1 := by
      have h := congrArg List.length hchain_split
      rw [List.length_append, List.length_append, List.length_singleton,
        muTowerReference_length, muTowerReference_length] at h
      omega
    have hev_a : eval (st.refs ++ [a]) = a := by
      have h := (eval_muTowerReference_take_eq_last n (k := st.refs.length + 1) (by omega) hlen_a).1
      have hne_a : (muTowerReference 1 (n + 1)).take (st.refs.length + 1) ≠ [] := by
        rw [htake_a]; simp
      have hlast : ((muTowerReference 1 (n + 1)).take (st.refs.length + 1)).getLast hne_a = a := by
        simp only [htake_a, List.getLast_concat]
      rw [← htake_a, ← hlast]
      exact h
    have hpw := (muTowerReference_props (.inl rfl : IsE1 (1 : O)) n).2.1
    rw [← hchain_split] at hpw
    have hall_lt : ∀ u ∈ st.refs, u < a := fun u hu => by
      have h1 := (List.pairwise_append.1 hpw).1
      exact (List.pairwise_append.1 h1).2.2 u hu a (by simp)
    have hsk : (localCountableFix s).1 = a := by
      have hcut : activeCut st a = st.refs := by
        unfold activeCut
        have hflo : primaryBlock.floor < a := by
          rw [primary_floor]; exact one_lt_of_eps ha_eps
        rw [if_pos hflo, primaryBlock_fullRefs]
        exact List.filter_eq_self.2 (fun u hu => decide_eq_true (hall_lt u hu))
      rw [repaired_principal_cut s (epsP₁₉ ha_eps), hcut, evalCut]
      have hmn : mnfFactors a = [a] := mnf_single (epsMult₁₉ ha_eps) (epsP₁₉ ha_eps)
      rw [hmn]
      simpa using hev_a
    let v := (epsilonCall s ha_eps hup).dst
    have hshape := epsilonCall_shape s ha_eps hup
    have hmu_eq : muBase st.base a = b := muBase_nest_succ_succ (st.baseE hL) k
    have hlam_eq : lambdaOp (baseΩ st.base) (baseΩ a) a = b :=
      (lambdaOp_nest_succ_succ (st.baseE hL) k).trans hmu_eq
    have hv_st : v.stack = Stack.push st a := hshape.1
    have hv_x : v.x = b := hshape.2.trans hlam_eq
    have hv_cap : b ≤ (Stack.push st a).cap := hlam_eq.ge
    have hv_rec := ih (Stack.push st a) (hv_st ▸ v.legal) hchain_split hv_cap
    have hv_eq : v = ⟨Stack.push st a, b, hv_st ▸ v.legal, hv_cap,
        nest_lt_infOp (.inr ha_eps) k⟩ := by
      have hmk : ∀ (u w : State primaryBlock), u.stack = w.stack → u.x = w.x → u = w := by
        rintro ⟨s1, x1, _, _, _⟩ ⟨s2, x2, _, _, _⟩ rfl rfl
        rfl
      exact hmk v _ hv_st hv_x
    have hfix_v : localCountableFix v = (b, z * ω + z) := by
      rw [hv_eq]; exact hv_rec
    have hbz : b ≤ z := by
      have hmem_b : b ∈ muTowerReference a (k + 1) := by
        cases k with
        | zero => simp [muTowerReference, b]
        | succ k' => simp [muTowerReference, b]
      have hmem_s : b ∈ muTowerReference 1 (n + 1) := by
        rw [← hchain_split]; exact List.mem_append_right _ hmem_b
      have hlast_eq : (muTowerReference 1 (n + 1)).getLast (muTowerReference_ne_nil 1 n) = z :=
        muTowerReference_getLast 1 n
      have hs_eq : muTowerReference 1 (n + 1) = (muTowerReference 1 (n + 1)).dropLast ++ [z] := by
        rw [← hlast_eq]; exact (List.dropLast_append_getLast _).symm
      rw [hs_eq] at hmem_s
      rcases List.mem_append.1 hmem_s with hdl | hsing
      · have hpw2 := (muTowerReference_props (.inl rfl : IsE1 (1 : O)) n).2.1
        rw [hs_eq] at hpw2
        exact ((List.pairwise_append.1 hpw2).2.2 b hdl z (by simp)).le
      · simp only [List.mem_singleton] at hsing; exact hsing.le
    have hze : IsEps z := towerTip_isEps (.inl rfl) n
    have hvtot : (localCountableFix v).total = z * ω + z := by
      rw [hfix_v]
      exact add_absorb_mul_omega hze hbz
    have htake_b : (muTowerReference 1 (n + 1)).take (st.refs.length + 2) = (st.refs ++ [a]) ++ [b] := by
      have hmt : muTowerReference a (k + 1) = b :: (muTowerReference a (k + 1)).tail := by
        cases k with
        | zero => simp [muTowerReference, b]
        | succ k' => simp [muTowerReference, b]
      rw [← hchain_split, hmt]
      have hrew : (st.refs ++ [a]) ++ b :: (muTowerReference a (k + 1)).tail =
          ((st.refs ++ [a]) ++ [b]) ++ (muTowerReference a (k + 1)).tail := by simp
      rw [hrew, List.take_left' (by simp)]
    have hlen_b : st.refs.length + 2 ≤ n + 1 := by
      have h := congrArg List.length hchain_split
      rw [List.length_append, List.length_append, List.length_singleton,
        muTowerReference_length, muTowerReference_length] at h
      omega
    have hev_b : eval ((st.refs ++ [a]) ++ [b]) = b := by
      have h := (eval_muTowerReference_take_eq_last n (k := st.refs.length + 2) (by omega) hlen_b).1
      have hne_b : (muTowerReference 1 (n + 1)).take (st.refs.length + 2) ≠ [] := by
        rw [htake_b]; simp
      have hlast : ((muTowerReference 1 (n + 1)).take (st.refs.length + 2)).getLast hne_b = b := by
        simp only [htake_b, List.getLast_concat]
      rw [← htake_b, ← hlast]
      exact h
    refine Prod.ext hsk ?_
    rw [localCountableFix, fixed_epsilon _ s ha_eps hup]
    change nuPrincipal s.enter.fullRefs s.enter.μ + (localCountableFix v).total = z * ω + z
    have href : s.enter.fullRefs = st.refs ++ [a] := by
      change st.fullRefs ++ [a] = _
      rw [primaryBlock_fullRefs]
    have hM : s.enter.μ = b := hmu_eq
    rw [hM, href, hvtot, nuPrincipal, hev_b]
    exact add_absorb_mul_omega hze hbz

/-- **Exact repaired-Wilken `trackingPair [] (towerID n)` for every `n : ℕ`:**
`trackingPair [] (towerID n) = (towerID n, towerTip 1 n * ω + towerTip 1 n)`. -/
theorem repaired_tower_trackingPair_exact (n : ℕ) :
    trackingPair [] (towerID n) = (towerID n, towerTip 1 n * ω + towerTip 1 n) := by
  have ha_eq : towerID n = nest (baseΩ 1) (n + 1) 0 := by
    rw [towerID_eq_thetaSup, baseΩ_one, thetaSup_eq_nest stdLadder (Nat.succ_pos n)]
  have ha_inf : towerID n < infOp 1 := infOp_one.symm ▸ towerID_lt_W n
  have ha_eps : IsEps (towerID n) := by
    rw [towerID_eq_thetaSup]; exact HeightTowerLocChains.isEps_thetaSup n
  have hb : towerID n < ω₁ :=
    ha_inf.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  have hseg : upsilonSeg (towerID n) = (0, 0) :=
    upsilonSeg_eq_zero_iff.2 (ha_inf.trans_eq upsilon_one.symm)
  have hGp : trackingPair [] (towerID n) = localCountableFix (rootState (towerID n) hb) := by
    rw [trackingPair, if_pos rfl, dif_pos hb,
      globalFix_unfold hb (zero_lt_one.trans (one_lt_of_eps ha_eps)).ne']
  have hblk : blockOf (towerID n) hb = primaryBlock := by
    unfold blockOf primaryBlock
    simp [hseg]
  have hrec := localCountableFix_muTowerReference n n Stack.unit trivial
    (by simp [Stack.refs, Stack.base, primary_floor])
    (by change nest (baseΩ primaryBlock.floor) (n + 1) 0 ≤ infOp primaryBlock.floor
        rw [primary_floor, ← ha_eq]; exact ha_inf.le)
  let s0 : State primaryBlock :=
    ⟨Stack.unit, nest (baseΩ Stack.unit.base) (n + 1) 0, trivial,
      by change nest (baseΩ primaryBlock.floor) (n + 1) 0 ≤ infOp primaryBlock.floor
         rw [primary_floor, ← ha_eq]; exact ha_inf.le,
      nest_lt_infOp (Stack.unit.baseE trivial) n⟩
  have hfix_eq : localCountableFix (rootState (towerID n) hb) = localCountableFix s0 := by
    have hgen : ∀ (B : Block) (hB : B = primaryBlock) (s : State B),
        s.stack.refs = [] → s.x = s0.x →
        localCountableFix s = localCountableFix s0 := by
      intro B hB s hrefs hx
      subst hB
      have hs : s = s0 := by
        cases s with
        | mk st x leg cap ins =>
          dsimp only at hrefs hx
          have hst : st = Stack.unit := by
            cases st with
            | unit => rfl
            | push _ _ => simp [Stack.refs] at hrefs
          subst hst hx; rfl
      rw [hs]
    exact hgen (blockOf (towerID n) hb) hblk (rootState (towerID n) hb) rfl
      (by change towerID n = nest (baseΩ Stack.unit.base) (n + 1) 0
          simp [Stack.base, primary_floor, ← ha_eq])
  rw [hGp, hfix_eq, hrec]
  simp only [Stack.base, primary_floor, ← ha_eq]

/-- **Exact closed-form repaired-Wilken global wall at every Wilken tower level `towerID n` (`n : ℕ`):**
`(trackingPair [] (towerID n)).total = towerTip 1 n * ω + towerTip 1 n = towerTip 1 n * (ω + 1)`. -/
theorem repaired_tower_global_wall_exact (n : ℕ) :
    (trackingPair [] (towerID n)).total = towerTip 1 n * ω + towerTip 1 n ∧
    (trackingPair [] (towerID n)).total = towerTip 1 n * (ω + 1) := by
  have hle : towerID n ≤ towerTip 1 n := by
    have hband := eval_muTowerReference_take_in_band n (k := n + 1) (Nat.succ_pos n) le_rfl
    have htake : (muTowerReference 1 (n + 1)).take (n + 1) = muTowerReference 1 (n + 1) :=
      List.take_of_length_le (muTowerReference_length 1 (n + 1)).le
    dsimp only at hband
    rw [htake, (eval_muTowerReference_eq_towerTip n).1] at hband
    exact hband.2.1
  have hze : IsEps (towerTip 1 n) := towerTip_isEps (.inl rfl) n
  have h1 : (trackingPair [] (towerID n)).total = towerTip 1 n * ω + towerTip 1 n := by
    rw [repaired_tower_trackingPair_exact n]
    exact add_absorb_mul_omega hze hle
  exact ⟨h1, h1.trans (by rw [mul_add_one])⟩

/-- **Exact band confinement of the repaired-Wilken global wall at every `towerID n` (`n : ℕ`):**
`towerID n < (trackingPair [] (towerID n)).total < alphaPlus stdΩ (towerID n) < towerID (n + 1) < oneInf stdΩ`. -/
theorem repaired_tower_global_wall_in_band (n : ℕ) :
    towerID n < (trackingPair [] (towerID n)).total ∧
    (trackingPair [] (towerID n)).total < alphaPlus stdΩ (towerID n) ∧
    (trackingPair [] (towerID n)).total < towerID (n + 1) ∧
    (trackingPair [] (towerID n)).total < oneInf stdΩ := by
  set z := towerTip 1 n
  have hband := eval_muTowerReference_take_in_band n (k := n + 1) (Nat.succ_pos n) le_rfl
  have htake : (muTowerReference 1 (n + 1)).take (n + 1) = muTowerReference 1 (n + 1) :=
    List.take_of_length_le (muTowerReference_length 1 (n + 1)).le
  dsimp only at hband
  rw [htake, (eval_muTowerReference_eq_towerTip n).1] at hband
  have hle : towerID n ≤ z := hband.2.1
  have hlt_ap : z < alphaPlus stdΩ (towerID n) := hband.2.2.1
  have hze : IsEps z := towerTip_isEps (.inl rfl) n
  have hap_eps : IsEps (alphaPlus stdΩ (towerID n)) := isEps_alphaPlus_towerID n
  have hap_pos : 0 < alphaPlus stdΩ (towerID n) := (one_lt_of_eps hap_eps).pos
  have hap_lim : Order.IsSuccLimit (alphaPlus stdΩ (towerID n)) :=
    hap_eps ▸ Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hap_pos.ne'
  have hω_lt_ap : (ω : O) < alphaPlus stdΩ (towerID n) :=
    (omega0_le_of_opow_self hze).trans_lt hlt_ap
  have hω1_lt_ap : (ω : O) + 1 < alphaPlus stdΩ (towerID n) := hap_lim.add_one_lt hω_lt_ap
  have htot_eq : (trackingPair [] (towerID n)).total = z * (ω + 1) :=
    (repaired_tower_global_wall_exact n).2
  have hgt : towerID n < z * (ω + 1) :=
    hle.trans_lt (by
      simpa only [mul_one] using mul_lt_mul_of_pos_left
        (one_lt_omega0.trans (lt_add_one ω)) (one_lt_of_eps hze).pos)
  have hlt1 : z * (ω + 1) < alphaPlus stdΩ (towerID n) :=
    (epsMult₁₉ hap_eps).1 hlt_ap hω1_lt_ap
  have hlt2 : z * (ω + 1) < towerID (n + 1) := hlt1.trans (alphaPlus_towerID_lt_succ n)
  have hlt3 : z * (ω + 1) < oneInf stdΩ := hlt2.trans (towerID_lt_W (n + 1))
  rw [htot_eq]
  exact ⟨hgt, hlt1, hlt2, hlt3⟩

end RepairedTowerWalls

/-! ### Section 5: Native Cofinal Tower Comparison & Exact `n = 0, 1` Closure -/

section NativeCofinalTowerBridge

/-- **Unified cofinal tower comparison at every `towerID n` (`n : ℕ`):**
combines the settled `HEIGHT` cofinal index identification `nativeChainIndex n = towerID n`,
`A = coreBound = oneInf stdΩ`, and native wall `lhVal (towerID n) = chainValue (n + 2)`
with the exact repaired-Wilken `κ` fixed point and closed-form global wall
`(trackingPair [] (towerID n)).total = towerTip 1 n * (ω + 1)` inside `(towerID n, alphaPlus stdΩ (towerID n))`.
(For `n ≥ 2`, native `kappaVal R (towerID n) = towerID n`, `muVal R (towerID n) = muBase 1 (towerID n)`,
and `chainValue (n + 2) = towerTip 1 n * (ω + 1)` remain open.) -/
theorem cofinal_tower_native_vs_repaired (n : ℕ) :
    nativeChainIndex n = towerID n ∧
    fixedOps.kappa [] (towerID n) = towerID n ∧
    lhVal (towerID n) = chainValue (n + 2) ∧
    (trackingPair [] (towerID n)).total = towerTip 1 n * (ω + 1) ∧
    (towerID n < chainValue (n + 2) ∧ chainValue (n + 2) < oneInf stdΩ) ∧
    (towerID n < (trackingPair [] (towerID n)).total ∧
      (trackingPair [] (towerID n)).total < alphaPlus stdΩ (towerID n)) := by
  refine ⟨index n, fixedOps_kappa_towerID n, ?_, (repaired_tower_global_wall_exact n).2,
    tower_chain n, (repaired_tower_global_wall_in_band n).1,
    (repaired_tower_global_wall_in_band n).2.1⟩
  rw [← index n]
  exact AnswerCoreChainFixed.lhVal_nativeChainIndex n

/-- **Exact `n = 0` (`towerID 0 = ε₀`) unconditional wall agreement:**
`lhVal (towerID 0) = chainValue 2 = (trackingPair [] (towerID 0)).total = ε₀ * (ω + 1)`. -/
theorem tower_wall_exact_zero :
    lhVal (towerID 0) = (trackingPair [] (towerID 0)).total ∧
    (trackingPair [] (towerID 0)).total = towerID 0 * (ω + 1) := by
  have h1 : lhVal (towerID 0) = chainValue 2 := by
    rw [← index 0]; exact AnswerCoreChainFixed.lhVal_nativeChainIndex 0
  have h2 : chainValue 2 = ε_ (0 : O) * (ω + 1) := HeightTowerLocChains.chainValue_two_eq
  have h0 : towerID 0 = ε_ (0 : O) := by
    rw [towerID_eq_thetaSup, HeightTowerLocChains.thetaSup_eq_thetaLim_nest 0]
    have h11 : nest stdΩ 1 1 = stdΩ 1 := by
      rw [nest, if_neg (lt_irrefl _)]; exact thetaLim_zero stdLadder 1
    rw [h11]
    have hE := Wilken2021W28FirstEpsilonBand.theta_first_epsilon stdLadder
    have hε0 : IsEps (ε_ (0 : O)) := omega0_opow_epsilon 0
    have hle : ε_ (0 : O) ≤ thetaLim stdΩ 0 (stdΩ 1) := by
      have := nextEps_le_of_lt_eps (zero_lt_one.trans hE.1.1) hE.1.2
      exact (le_antisymm
        (nextEps_le_of_lt_eps (zero_lt_one.trans (one_lt_of_eps hε0)) hε0)
        (by
          have hmem : nextEps (0 : O) ∈ Set.range (veblen 1) := by
            rw [mem_range_veblen one_ne_zero]
            intro b hb
            rw [Order.lt_one_iff.1 hb]
            simpa [veblen_zero] using nextEps_isEps (0 : O)
          obtain ⟨ζ, hζ⟩ := hmem
          exact (veblen_le_veblen_iff_right.2 zero_le).trans_eq hζ)) ▸ this
    exact le_antisymm (hE.2 ⟨one_lt_of_eps hε0, hε0⟩) hle
  have htot : (trackingPair [] (towerID 0)).total = towerID 0 * (ω + 1) := by
    rw [(repaired_tower_global_wall_exact 0).2, towerTip_one_zero]
  exact ⟨by rw [h1, h2, ← h0, htot], htot⟩

/-- **Exact `n = 1` (`towerID 1 = BHO`) unconditional wall agreement:**
`lhVal (towerID 1) = chainValue 3 = (trackingPair [] (towerID 1)).total = nextEps (towerID 1) * (ω + 1)`. -/
theorem tower_wall_exact_one :
    lhVal (towerID 1) = (trackingPair [] (towerID 1)).total ∧
    (trackingPair [] (towerID 1)).total = nextEps (towerID 1) * (ω + 1) := by
  have h1 : lhVal (towerID 1) = chainValue 3 := by
    rw [← index 1]; exact AnswerCoreChainFixed.lhVal_nativeChainIndex 1
  have h2 : chainValue 3 = nextEps (towerID 1) * (ω + 1) := HeightChainUpper.chain
  have htot : (trackingPair [] (towerID 1)).total = nextEps (towerID 1) * (ω + 1) := by
    rw [(repaired_tower_global_wall_exact 1).2, towerTip_one_one]
  exact ⟨by rw [h1, h2, htot], htot⟩

/-- **Parallel native and Wilken `IsLeast` host characterizations at every `towerID (n + 1)` (`n : ℕ`):**
- Native side: `lh2 R (nuVal R (towerID (n + 1)) (muVal R (towerID (n + 1)))) = chainValue (n + 3)`,
  and `towerID (n + 1)` is the exact least native epsilon `< A` whose terminal chart admits a
  relative `(n + 2)`-chain.
- Wilken side: `muBase 1 (towerID (n + 1)) = thetaSup (baseΩ (towerID (n + 1))) (n + 1) 0`,
  `lambdaOp stdΩ (baseΩ (towerID (n + 1))) (towerID (n + 1)) = muBase 1 (towerID (n + 1))`,
  and `towerID (n + 1)` is the exact least epsilon `< oneInf stdΩ` with
  `thetaSup (baseΩ α) (n + 1) 0 ≤ muBase 1 α`. -/
theorem cofinal_tower_succ_terminal_host {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    lh2 R (nuVal R (towerID (n + 1)) (muVal R (towerID (n + 1)))) = chainValue (n + 3) ∧
    IsLeast {α : O | α < A ∧ (ω : O) ^ α = α ∧
      ∃ t, RelativeChainTop α n t ∧
        DotWilkenHeight.liftChart R α (nuVal R α (muVal R α)) t ≤
          lh2 R (nuVal R α (muVal R α))}
      (towerID (n + 1)) ∧
    muBase 1 (towerID (n + 1)) = thetaSup (baseΩ (towerID (n + 1))) (n + 1) 0 ∧
    lambdaOp stdΩ (baseΩ (towerID (n + 1))) (towerID (n + 1)) = muBase 1 (towerID (n + 1)) ∧
    IsLeast {α : O | α < oneInf stdΩ ∧ (ω : O) ^ α = α ∧
      thetaSup (baseΩ α) (n + 1) 0 ≤ muBase 1 α}
      (towerID (n + 1)) := by
  have htd := terminal_data_for_native_chain hR n
  have hhost := native_chain_first_terminal_host hR n
  rw [index (n + 1)] at htd hhost
  have hlh : lhVal (towerID (n + 1)) = chainValue (n + 3) := by
    rw [← index (n + 1)]; exact AnswerCoreChainFixed.lhVal_nativeChainIndex (n + 1)
  exact ⟨htd.2.1.trans hlh, hhost, muBase_one_towerID_succ n,
    lambdaOp_towerID_succ n, towerID_succ_isLeast_muBase n⟩

end NativeCofinalTowerBridge

/-! ### Section 6: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.val 1 .zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote :=
  ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩
private def nOmegaPowOmegaPast : NONote :=
  ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 (.oadd .zero 2 .zero)), by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ ω) = ω ^ ω + ω + 1` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmega :
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by
  decide

/-- Below `ε₀`: `ω ^ ω ≤₁ ω ^ ω + ω + 1` (`by decide`). -/
theorem r1calc_interval_omegaPowOmega_at_wall :
    intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by
  decide

/-- Below `ε₀`: `¬ (ω ^ ω ≤₁ ω ^ ω + ω + 2)` (`by decide`). -/
theorem r1calc_interval_omegaPowOmega_past_wall :
    intervalCheck nOmegaPowOmega nOmegaPowOmegaPast = false := by
  decide

end R1CalculatorChecks

end

#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.locLen_thetaSup_eq_one_of_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.tsBase_nest_eq_singleton
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.fixedOps_kappa_towerID
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.fixedOps_kappa_alphaPlus_towerID
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.muBase_nest_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.lambdaOp_nest_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.muBase_nest_succ_succ
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.lambdaOp_nest_succ_succ
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.lambdaOp_towerID_zero
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.lambdaOp_towerID_succ
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.eval_singleton_chain
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.eval_muTowerReference_take_eq_last
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.eval_muTowerReference_eq_towerTip
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.eval_muTowerReference_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.repaired_tower_trackingPair_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.repaired_tower_global_wall_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.repaired_tower_global_wall_in_band
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.cofinal_tower_native_vs_repaired
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.tower_wall_exact_zero
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.tower_wall_exact_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.cofinal_tower_succ_terminal_host
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.r1calc_endpoint_omegaPowOmega
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.r1calc_interval_omegaPowOmega_at_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls.r1calc_interval_omegaPowOmega_past_wall

end LogicUnity.CrossRepo.WilkenBridgeHigherTowerWalls
