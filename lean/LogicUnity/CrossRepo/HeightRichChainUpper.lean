import LogicUnity.CrossRepo.RoadmapHeight
import LogicUnity.CrossRepo.HeightWitnessSplit
import LogicUnity.CrossRepo.HeightTowerLocChains
import LogicUnity.CrossRepo.HeightThetaGammaZero
import LogicUnity.CrossRepo.HeightChainReachUpsilon
import LogicUnity.CrossRepo.DotWilkenHeightUniformChainIndex
import LogicUnity.CrossRepo.DotWilkenHeightTerminalChainRecursion
import LogicUnity.CrossRepo.DotWilkenHeightBeyondCycles
import LogicUnity.CrossRepo.DotWilkenHeightGammaStops
import LogicUnity.CrossRepo.DotWilkenHeightRichTowerCandidates
import LogicUnity.CrossRepo.RnChainSharpHigherTransfer
import R1Calculator

/-!
# HEIGHT (`Rich` direction): Base `d = 0` Exact Calibration, `FirstChartBeyondCycle` Lower Barrier for `d ≥ 1`, and Uniform Tower Reductions

Advances Queue 1 of `ROADMAP.md` (**HEIGHT**, `Rich` direction:
`RoadmapHeight.Rich R (oneInf stdΩ) ↔ ∀ d, ∃ m, chainValue (d + 2) < thetaSup stdΩ (m + 1) 0`):

1. **Exact `d = 0` calibration of both `nativeChainIndex` and `kappaVal` at `towerID 0 = ε₀`:**
   - `nativeChainIndex_zero_eq_eps0`: `nativeChainIndex 0 = ε_ 0`.
   - `nativeChainIndex_zero_eq_towerID_zero`: `nativeChainIndex 0 = towerID 0`.
   - `kappaVal_nativeChainIndex_zero_eq_towerID_zero`: `kappaVal R (nativeChainIndex 0) = towerID 0`.
   - `chainValue_two_lt_gamma0`: `chainValue 2 < bigTheta stdΩ 2 2 0` (`= Γ₀`).
   - `gridChainBelow_gamma0_zero` & `gridChainBelow_towerID_one_zero`:
     `GridChainBelow R (bigTheta stdΩ 2 2 0) 0` and `GridChainBelow R (towerID 1) 0`.

2. **Sharp `d ≥ 1` lower barrier at `FirstChartBeyondCycle R` (and `Γ₀ = bigTheta stdΩ 2 2 0`):**
   - `gamma0_le_firstNativeHighBase`: `bigTheta stdΩ 2 2 0 ≤ firstNativeHighBase`.
   - `firstNativeHighBase_lt_firstChartBeyondCycle`: `firstNativeHighBase < FirstChartBeyondCycle R`.
   - `firstChartBeyondCycle_le_nativeChainIndex_succ`:
     `∀ n, FirstChartBeyondCycle R ≤ nativeChainIndex (n + 1)`.
   - `firstChartBeyondCycle_lt_chainValue_three`:
     `bigTheta stdΩ 2 2 0 ≤ firstNativeHighBase < FirstChartBeyondCycle R ≤ kappaVal R (nativeChainIndex 1) < chainValue 3`.
   - `not_gridChainBelow_one_of_le_firstChartBeyondCycle`:
     no `GridChainBelow R L (n + 1)` exists for any `L ≤ FirstChartBeyondCycle R`
     (in particular for `L = bigTheta stdΩ 2 2 0 = Γ₀` or `L = firstNativeHighBase`).

3. **New equivalent criteria for `Rich R (oneInf stdΩ)` on Wilken's tower `towerID m = thetaSup stdΩ (m + 1) 0`:**
   - `rich_oneInf_iff_forall_exists_towerID_chainValue`:
     `Rich R (oneInf stdΩ) ↔ ∀ d, ∃ m, chainValue (d + 2) < towerID m`.
   - `rich_oneInf_iff_forall_exists_towerID_kappaRoot`:
     `Rich R (oneInf stdΩ) ↔ ∀ d, ∃ m, kappaVal R (nativeChainIndex d) < towerID m`.
   - `rich_oneInf_iff_forall_exists_towerID_gridChain`:
     `Rich R (oneInf stdΩ) ↔ ∀ d, ∃ m, GridChainBelow R (towerID m) d`.
   - `rich_oneInf_iff_terminal_relative_chains_below_towerID`:
     `Rich R (oneInf stdΩ)` iff for every `d : ℕ` there exist `m : ℕ`, an epsilon host `α < A`,
     and `t : O` with `RelativeChainTop α d t` whose terminal-chart lift lies `≤ lh2 R (nuVal R α (muVal R α))`
     and `< towerID m`.
   - `rich_oneInf_iff_answer_le_and_lhVal_closed`:
     `Rich R (oneInf stdΩ) ↔ A ≤ oneInf stdΩ ∧ ∀ d, nativeChainIndex d < oneInf stdΩ → lhVal (nativeChainIndex d) < oneInf stdΩ`.
   - `rich_oneInf_of_cofinal_tower_prefix_steps`:
     weakens `NativeTowerPrefixStep` to cofinal `N ≥ d` along `muTowerReference 1 (N + 1)`.

4. **`R1Calculator` kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightRichChainUpper

open Classical Ordinal OriginalProblems.Patterns Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.RoadmapHeight (Rich rich_iff)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight
open LogicUnity.CrossRepo.DotWilkenHeightTowerDescent
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue chainCanon)
open LogicUnity.CrossRepo.HeightWitnessSplit (thetaSup_std_one_zero_eq_eps0)
open LogicUnity.CrossRepo.HeightThetaGammaZero (bigTheta_std_two_two_zero_eq_gamma0)
open LogicUnity.CrossRepo.HeightTowerLocChains (chainValue_two_eq chainValue_two_lt_thetaSup_two)
open LogicUnity.CrossRepo.HeightChainReachUpsilon (coreBound_eq_iSup_chainValue chainValue_lt_succ
  chainValue_hardWall)
open scoped Ordinal

/-! ### 1. Exact `d = 0` calibration of `nativeChainIndex 0`, `kappaVal`, and `chainValue 2` -/

section BaseCalibration

theorem eps0_le_gamma0 : (ε_ 0 : O) ≤ Γ₀ := by
  have h0 : (0 : O) < Γ₀ :=
    zero_lt_one.trans (one_lt_omega0.trans HeightThetaGammaZero.omega0_lt_gamma0_local)
  have h1 : (1 : O) < Γ₀ :=
    one_lt_omega0.trans HeightThetaGammaZero.omega0_lt_gamma0_local
  have hfix : veblen 1 (Γ₀ : O) = Γ₀ := by
    calc veblen 1 (Γ₀ : O) = veblen 1 (veblen (Γ₀ : O) 0) :=
          congrArg (veblen 1) (veblen_gamma_zero 0).symm
      _ = veblen (Γ₀ : O) 0 := veblen_veblen_of_lt h1 0
      _ = Γ₀ := veblen_gamma_zero 0
  calc (ε_ 0 : O) = veblen 1 0 := rfl
    _ ≤ veblen 1 Γ₀ := (veblen_right_strictMono 1).monotone h0.le
    _ = Γ₀ := hfix

theorem eps0_lt_gamma0 : (ε_ 0 : O) < Γ₀ := by
  have h0 : (0 : O) < Γ₀ :=
    zero_lt_one.trans (one_lt_omega0.trans HeightThetaGammaZero.omega0_lt_gamma0_local)
  have h1 : (1 : O) < Γ₀ :=
    one_lt_omega0.trans HeightThetaGammaZero.omega0_lt_gamma0_local
  have hfix : veblen 1 (Γ₀ : O) = Γ₀ := by
    calc veblen 1 (Γ₀ : O) = veblen 1 (veblen (Γ₀ : O) 0) :=
          congrArg (veblen 1) (veblen_gamma_zero 0).symm
      _ = veblen (Γ₀ : O) 0 := veblen_veblen_of_lt h1 0
      _ = Γ₀ := veblen_gamma_zero 0
  calc (ε_ 0 : O) = veblen 1 0 := rfl
    _ < veblen 1 Γ₀ := (veblen_right_strictMono 1) h0
    _ = Γ₀ := hfix

/-- `chainValue 2 < Γ₀ = bigTheta stdΩ 2 2 0`. -/
theorem chainValue_two_lt_gamma0 : chainValue 2 < bigTheta stdΩ 2 2 0 := by
  rw [bigTheta_std_two_two_zero_eq_gamma0, chainValue_two_eq]
  have hΓ_eps : (ω : O) ^ (Γ₀ : O) = Γ₀ := RnGammaZero.omega0_opow_gamma0
  have hΓ_mul : IsPrincipal (· * ·) (Γ₀ : O) := by
    have h : (ω : O) ^ ((ω : O) ^ (Γ₀ : O)) = Γ₀ := by rw [hΓ_eps, hΓ_eps]
    exact h ▸ Ordinal.isPrincipal_mul_omega0_opow_opow Γ₀
  have hω1 : (ω + 1 : O) < Γ₀ := by
    have hΓ_lim : Order.IsSuccLimit (Γ₀ : O) :=
      hΓ_eps ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow
        (zero_lt_one.trans (one_lt_omega0.trans HeightThetaGammaZero.omega0_lt_gamma0_local))
    exact hΓ_lim.add_one_lt HeightThetaGammaZero.omega0_lt_gamma0_local
  exact hΓ_mul eps0_lt_gamma0 hω1

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

theorem lhVal_eps0_eq : lhVal (ε_ 0 : O) = ε_ 0 * (ω + 1) := by
  have hεA : (ε_ 0 : O) < A := eps0_lt_gamma0.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have hkap : kappaVal R (ε_ 0 : O) = ε_ 0 :=
    (native_epsilon_fixed_through_gamma0 hR eps0_le_gamma0 (Ordinal.omega0_opow_epsilon 0)).1
  have hspec := kappaVal_spec hR hεA
  rw [hkap] at hspec
  -- Lower bound: `ε_ 0 ≤₁ ε_ 0 * ω <₂ ε_ 0 * (ω + 1)`, so `ε_ 0 * (ω + 1) ≤ lhVal (ε_ 0)`.
  have hpair : R 2 (ε_ 0 * ω) (ε_ 0 * (ω + 1)) := by
    simpa [mul_add, mul_one] using RnFirstPairWitness.firstPair_witness_of_presents hR
  have h1_pair : R 1 (ε_ 0 * ω) (ε_ 0 * (ω + 1)) :=
    RnSerialCalibration.rows2_rows1 hR hpair
  have h1_root : R 1 (ε_ 0) (ε_ 0 * ω) := by
    have hr := RnUpperWitness.roots_epsilon_zero hR
    have h := hr.reach_omega hR (k := 1) le_rfl
    simpa only [Nat.cast_one, mul_one] using h
  have h1_full : R 1 (ε_ 0) (ε_ 0 * (ω + 1)) :=
    Proofs.N61.presented_row_trans hR (by decide) h1_root h1_pair
  have hge : ε_ 0 * (ω + 1) ≤ lhVal (ε_ 0) := hspec.2.1.2 h1_full
  -- Upper bound: `ε_ 0 * (ω + 1) = chainValue 2` is a `HardWall` in `R`.
  have hle : lhVal (ε_ 0) ≤ ε_ 0 * (ω + 1) := by
    by_contra! hgt
    have hhw : RnSerialCalibration.HardWall R (chainValue 2) :=
      RnKappaIndex.canonical_hardWall hR (chainCanon (N := 2) (by decide))
    rw [chainValue_two_eq] at hhw
    have hε_le : (ε_ 0 : O) ≤ ε_ 0 * (ω + 1) := by
      nth_rw 1 [← mul_one (ε_ 0 : O)]
      exact mul_le_mul_right (Ordinal.one_lt_omega0.le.trans le_self_add) _
    exact hhw (ε_ 0) hε_le (lhVal (ε_ 0)) hgt hspec.2.1.1
  exact le_antisymm hle hge

/-- Exact `d = 0` native chain index: `nativeChainIndex 0 = ε_ 0`. -/
theorem nativeChainIndex_zero_eq_eps0 : nativeChainIndex 0 = ε_ 0 := by
  have h0A : nativeChainIndex 0 < A := nativeChainIndex_lt_A 0
  have hεA : (ε_ 0 : O) < A := eps0_lt_gamma0.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have hEq : lhVal (nativeChainIndex 0) = lhVal (ε_ 0) := by
    change lhVal (valueIndex (chainCanon (N := 2) (by decide))) = lhVal (ε_ 0)
    rw [lhVal_valueIndex (chainCanon (N := 2) (by decide))]
    change chainValue 2 = lhVal (ε_ 0)
    rw [chainValue_two_eq, lhVal_eps0_eq hR]
  rcases lt_trichotomy (nativeChainIndex 0) (ε_ 0) with hlt | heq | hgt
  · exact ((lhVal_strictMono hlt hεA).ne hEq).elim
  · exact heq
  · exact ((lhVal_strictMono hgt h0A).ne hEq.symm).elim

/-- Exact `d = 0` Wilken tower index match: `nativeChainIndex 0 = towerID 0`. -/
theorem nativeChainIndex_zero_eq_towerID_zero : nativeChainIndex 0 = towerID 0 := by
  rw [nativeChainIndex_zero_eq_eps0 hR, towerID_eq_thetaSup, thetaSup_std_one_zero_eq_eps0]

/-- Exact `d = 0` Wilken tower root match: `kappaVal R (nativeChainIndex 0) = towerID 0`. -/
theorem kappaVal_nativeChainIndex_zero_eq_towerID_zero :
    kappaVal R (nativeChainIndex 0) = towerID 0 := by
  rw [nativeChainIndex_zero_eq_eps0 hR, towerID_eq_thetaSup, thetaSup_std_one_zero_eq_eps0]
  exact (native_epsilon_fixed_through_gamma0 hR eps0_le_gamma0 (Ordinal.omega0_opow_epsilon 0)).1

/-- Base `d = 0` grid-chain realization strictly below `Γ₀ = bigTheta stdΩ 2 2 0`. -/
theorem gridChainBelow_gamma0_zero : GridChainBelow R (bigTheta stdΩ 2 2 0) 0 :=
  (gridChain_iff_chainValue_lt hR (bigTheta stdΩ 2 2 0) 0).2 chainValue_two_lt_gamma0

/-- Base `d = 0` grid-chain realization strictly below `towerID 1 = thetaSup stdΩ 2 0`. -/
theorem gridChainBelow_towerID_one_zero : GridChainBelow R (towerID 1) 0 := by
  rw [towerID_eq_thetaSup]
  exact (gridChain_iff_chainValue_lt hR (thetaSup stdΩ 2 0) 0).2 chainValue_two_lt_thetaSup_two

end BaseCalibration

/-! ### 2. Sharp `d ≥ 1` lower barrier at `FirstChartBeyondCycle R` and `Γ₀` -/

section CycleLimitBarrier

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

theorem gamma0_le_firstNativeHighBase : bigTheta stdΩ 2 2 0 ≤ firstNativeHighBase := by
  rw [bigTheta_std_two_two_zero_eq_gamma0]
  obtain ⟨P, _, _⟩ := firstNativeHigh_exact hR
  exact gamma0_le_of_first_self_exceeding hR P.1.1 P.1.2.1 P.1.2.2
    (fun β hβ hep => le_of_not_gt fun hex => hβ.not_ge (P.2 ⟨hβ.trans P.1.1, hep, hex⟩))

theorem firstNativeHighBase_lt_firstChartBeyondCycle :
    firstNativeHighBase < FirstChartBeyondCycle R := by
  obtain ⟨P_high, hmu_high, _⟩ := firstNativeHigh_exact hR
  have P_cyc := firstChartBeyondCycle_spec hR
  obtain ⟨hβA, hβep, hβmu⟩ := P_cyc.1
  have hβ_lt_mu : FirstChartBeyondCycle R < muVal R (FirstChartBeyondCycle R) := by
    have h1 : FirstChartBeyondCycle R < FirstChartBeyondCycle R * ω := by
      have hpos : (0 : O) < FirstChartBeyondCycle R :=
        zero_lt_one.trans (admissible_epsilon hβep).1
      simpa using (mul_lt_mul_iff_right₀ hpos).2 one_lt_omega0
    have h2 : FirstChartBeyondCycle R * ω ≤ (ω : O) ^ (FirstChartBeyondCycle R * ω) :=
      Ordinal.right_le_opow _ Ordinal.one_lt_omega0
    exact h1.trans_le (h2.trans hβmu.le)
  have hle : firstNativeHighBase ≤ FirstChartBeyondCycle R :=
    P_high.2 ⟨hβA, hβep, hβ_lt_mu⟩
  refine hle.lt_of_ne fun heq => ?_
  rw [← heq, hmu_high] at hβmu
  have hα := P_high.1.2.1
  have hpos : (0 : O) < firstNativeHighBase := zero_lt_one.trans (admissible_epsilon hα).1
  have hlt : firstNativeHighBase * ω < (ω : O) ^ (firstNativeHighBase * ω) := by
    have h1 : firstNativeHighBase * ω = (ω : O) ^ (firstNativeHighBase + 1) := by
      rw [Ordinal.opow_add_one, hα]
    have h2 : firstNativeHighBase + 1 < firstNativeHighBase * ω := by
      have h2' : firstNativeHighBase + 1 < firstNativeHighBase * 2 := by
        rw [show (2 : O) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]
        exact (add_lt_add_iff_left _).2 (admissible_epsilon hα).1
      exact h2'.trans ((mul_lt_mul_iff_right₀ hpos).2 (Ordinal.natCast_lt_omega0 2))
    conv_lhs => rw [h1]
    exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h2
  exact hlt.not_gt hβmu

/-- Every `(n + 3)`-point canonical chain host `nativeChainIndex (n + 1)` lies at or above
`FirstChartBeyondCycle R` (and hence strictly above `firstNativeHighBase` and `≥ Γ₀`). -/
theorem firstChartBeyondCycle_le_nativeChainIndex_succ (n : ℕ) :
    FirstChartBeyondCycle R ≤ nativeChainIndex (n + 1) := by
  let α := nativeChainIndex (n + 1)
  have hαA : α < A := nativeChainIndex_lt_A (n + 1)
  obtain ⟨hep, hlh, ⟨f, hsm, hrel, hlast⟩⟩ := terminal_data_for_native_chain hR n
  obtain ⟨ha1, hai⟩ := admissible_epsilon hep
  have hap : (0 : O) < α := zero_lt_one.trans ha1
  have hgrid := relative_chain_positive_grid hap hsm hrel
  have hex : ∀ i : Fin (n + 2), ∃ j : O, f i = α * j := fun i => (hgrid i).2
  choose g hg using hex
  have hg_mono : StrictMono g := fun i j hij =>
    (mul_lt_mul_iff_right₀ hap).1 ((hg i).symm.trans_lt ((hsm hij).trans_eq (hg j)))
  have hB : ∀ i : Fin (n + 2),
      nuVal R α (muVal R α) + kappaVal R α * g i ≤ lh2 R (nuVal R α (muVal R α)) := by
    intro i
    have hlift : liftChart R α (nuVal R α (muVal R α)) (f i) =
        nuVal R α (muVal R α) + kappaVal R α * g i := by
      rw [hg i, ← add_zero (α * g i), lift_mul_add hap, kappaVal_zero hR, add_zero]
    rw [← hlift, hlh]
    have hle_last : f i ≤ lowerChart R α (nuVal R α (muVal R α)) (lhVal α) :=
      (hsm.monotone (nativeChain_le_last i)).trans_eq hlast
    have hvL : nuVal R α (muVal R α) ≤ lhVal α :=
      (nuVal_mem_nuSet hR ha1 hαA hai le_rfl).1.2
    exact (chart_adjunction hR hαA hep hvL).2 hle_last
  have hr : ∀ i j : Fin (n + 2), i ≤ j →
      DotAnswerCoreWall.rel2 α (α * g i) (α * g j) := fun i j hij => by
    rw [← hg i, ← hg j]
    exact hrel i j hij
  have hmu : (ω : O) ^ (α * ω) < muVal R α :=
    native_long_grid_chain_requires_beyond_cycle_limit hR hαA hep le_rfl g hg_mono hB hr
  exact (firstChartBeyondCycle_spec hR).2 ⟨hαA, hep, hmu⟩

/-- Full chain of inequalities placing `FirstChartBeyondCycle R` between `Γ₀ = bigTheta stdΩ 2 2 0`
and `chainValue 3`:
`bigTheta stdΩ 2 2 0 ≤ firstNativeHighBase < FirstChartBeyondCycle R ≤ kappaVal R (nativeChainIndex 1) < chainValue 3`. -/
theorem firstChartBeyondCycle_lt_chainValue_three :
    bigTheta stdΩ 2 2 0 ≤ firstNativeHighBase ∧
    firstNativeHighBase < FirstChartBeyondCycle R ∧
    FirstChartBeyondCycle R ≤ kappaVal R (nativeChainIndex 1) ∧
    kappaVal R (nativeChainIndex 1) < chainValue 3 := by
  have h1 := gamma0_le_firstNativeHighBase hR
  have h2 := firstNativeHighBase_lt_firstChartBeyondCycle hR
  have h3_idx : FirstChartBeyondCycle R ≤ nativeChainIndex 1 :=
    firstChartBeyondCycle_le_nativeChainIndex_succ hR 0
  have hβ_wall := firstChartBeyondCycle_is_native_wall hR
  have h3 : FirstChartBeyondCycle R ≤ kappaVal R (nativeChainIndex 1) := by
    rw [← hβ_wall.1]
    rcases h3_idx.lt_or_eq with hlt | heq
    · exact (kappaVal_strictMono hR hlt (nativeChainIndex_lt_A 1)).le
    · rw [heq]
  have h4 : kappaVal R (nativeChainIndex 1) < chainValue 3 := by
    have h1A := nativeChainIndex_lt_A 1
    have hlh : lhVal (nativeChainIndex 1) = chainValue 3 :=
      lhVal_valueIndex (chainCanon (N := 3) (by decide))
    rw [← hlh]
    obtain ⟨hep, _, _⟩ := terminal_data_for_native_chain hR 0
    have hlt_k : kappaVal R (nativeChainIndex 1) < lhVal (nativeChainIndex 1) := by
      have ha1 := (admissible_epsilon hep).1
      have hpos : (0 : O) < muVal R (nativeChainIndex 1) :=
        zero_lt_one.trans (one_lt_omega0.trans_le (omega0_le_muVal hR h1A hep))
      have hv0 := nuVal_zero hR ha1 h1A (admissible_epsilon hep).2
      have hlt_v := (nuVal_lt_nuVal_iff hR ha1 h1A (admissible_epsilon hep).2 zero_le le_rfl).2 hpos
      rw [hv0] at hlt_v
      exact hlt_v.trans_le (nuVal_mem_nuSet hR ha1 h1A (admissible_epsilon hep).2 le_rfl).1.2
    exact hlt_k
  exact ⟨h1, h2, h3, h4⟩

/-- No `(n + 3)`-point grid chain (`GridChainBelow R L (n + 1)`) can exist below any
`L ≤ FirstChartBeyondCycle R` (in particular, below `Γ₀ = bigTheta stdΩ 2 2 0` or
`firstNativeHighBase`). -/
theorem not_gridChainBelow_succ_of_le_firstChartBeyondCycle {L : O}
    (hL : L ≤ FirstChartBeyondCycle R) (n : ℕ) : ¬ GridChainBelow R L (n + 1) := by
  intro hG
  have hlt : chainValue ((n + 1) + 2) < L :=
    (gridChain_iff_chainValue_lt hR L (n + 1)).1 hG
  have h3_le : chainValue 3 ≤ chainValue ((n + 1) + 2) := by
    have hmono := HeightChainReachUpsilon.chainValue_strictMono.monotone
    exact hmono (show (1 : ℕ) ≤ n + 1 by omega)
  have hcyc_lt : FirstChartBeyondCycle R < chainValue 3 :=
    (firstChartBeyondCycle_lt_chainValue_three hR).2.2.1.trans_lt
      (firstChartBeyondCycle_lt_chainValue_three hR).2.2.2
  exact (hcyc_lt.trans_le h3_le).not_gt (hlt.trans_le hL)

theorem not_gridChainBelow_one_gamma0 : ¬ GridChainBelow R (bigTheta stdΩ 2 2 0) 1 :=
  not_gridChainBelow_succ_of_le_firstChartBeyondCycle hR
    ((gamma0_le_firstNativeHighBase hR).trans (firstNativeHighBase_lt_firstChartBeyondCycle hR).le) 0

end CycleLimitBarrier

/-! ### 3. New equivalent criteria for `HEIGHT` (`Rich` direction) on Wilken's tower -/

section RichCriteria

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

/-- `Rich R (oneInf stdΩ)` iff every `chainValue (d + 2)` lies strictly below some Wilken tower
level `towerID m = thetaSup stdΩ (m + 1) 0`. -/
theorem rich_oneInf_iff_forall_exists_towerID_chainValue :
    Rich R (oneInf stdΩ) ↔ ∀ d : ℕ, ∃ m : ℕ, chainValue (d + 2) < towerID m := by
  rw [rich_iff hR, coreBound_eq_iSup_chainValue, ← iSup_towerID]
  constructor
  · intro h d
    have hlt : chainValue (d + 2) < ⨆ m, towerID m :=
      (chainValue_lt_succ d).trans_le ((Ordinal.le_iSup (fun k => chainValue (k + 2)) (d + 1)).trans h)
    exact Ordinal.lt_iSup_iff.1 hlt
  · intro h
    refine Ordinal.iSup_le fun d => ?_
    obtain ⟨m, hm⟩ := h d
    exact hm.le.trans (Ordinal.le_iSup towerID m)

/-- **Root-level `Rich` criterion:** `Rich R (oneInf stdΩ)` depends only on bounding the native
epsilon-roots `kappaVal R (nativeChainIndex d)` below `towerID m = thetaSup stdΩ (m + 1) 0`. -/
theorem rich_oneInf_iff_forall_exists_towerID_kappaRoot :
    Rich R (oneInf stdΩ) ↔ ∀ d : ℕ, ∃ m : ℕ, kappaVal R (nativeChainIndex d) < towerID m := by
  rw [rich_iff hR, ← iSup_nativeChainRoots hR, ← iSup_towerID]
  constructor
  · intro h d
    have hlt_idx : nativeChainIndex d < nativeChainIndex (d + 1) :=
      (valueIndex_lt_iff _ _).2 (chainValue_lt_succ d)
    have hlt : kappaVal R (nativeChainIndex d) < ⨆ m, towerID m :=
      (kappaVal_strictMono hR hlt_idx (nativeChainIndex_lt_A (d + 1))).trans_le
        ((Ordinal.le_iSup (fun k => kappaVal R (nativeChainIndex k)) (d + 1)).trans h)
    exact Ordinal.lt_iSup_iff.1 hlt
  · intro h
    refine Ordinal.iSup_le fun d => ?_
    obtain ⟨m, hm⟩ := h d
    exact hm.le.trans (Ordinal.le_iSup towerID m)

/-- **Grid-chain tower criterion for `Rich`:** `Rich R (oneInf stdΩ)` iff every `d : ℕ` has a
`GridChainBelow R (towerID m) d` witness at some finite Wilken tower level `towerID m`. -/
theorem rich_oneInf_iff_forall_exists_towerID_gridChain :
    Rich R (oneInf stdΩ) ↔ ∀ d : ℕ, ∃ m : ℕ, GridChainBelow R (towerID m) d := by
  rw [rich_oneInf_iff_forall_exists_towerID_chainValue hR]
  exact forall_congr' fun d => exists_congr fun m => (gridChain_iff_chainValue_lt hR (towerID m) d).symm

/-- **Terminal-chart relative-chain criterion for `Rich`:** `Rich R (oneInf stdΩ)` iff for every
`d : ℕ` there exist a Wilken tower level `towerID m`, an epsilon host `α < A`, and a relative
`(d + 2)`-chain top `t` (`RelativeChainTop α d t`) whose terminal-chart lift lies
`≤ lh2 R (nuVal R α (muVal R α))` and strictly below `towerID m`. -/
theorem rich_oneInf_iff_terminal_relative_chains_below_towerID :
    Rich R (oneInf stdΩ) ↔
      ∀ d : ℕ, ∃ m : ℕ, ∃ α < A, (ω : O) ^ α = α ∧
        ∃ t : O, RelativeChainTop α d t ∧
          liftChart R α (nuVal R α (muVal R α)) t ≤ lh2 R (nuVal R α (muVal R α)) ∧
          liftChart R α (nuVal R α (muVal R α)) t < towerID m := by
  rw [rich_oneInf_iff_forall_exists_towerID_chainValue hR]
  constructor
  · intro h d
    obtain ⟨m, hm⟩ := h (d + 1)
    let α := nativeChainIndex (d + 1)
    let v := nuVal R α (muVal R α)
    let t := lowerChart R α v (lhVal α)
    have hαA : α < A := nativeChainIndex_lt_A (d + 1)
    obtain ⟨hep, hlh, hrel⟩ := terminal_data_for_native_chain hR d
    obtain ⟨ha1, hai⟩ := admissible_epsilon hep
    have hV := nuVal_mem_nuSet hR ha1 hαA hai le_rfl
    have hD : kappaVal R α ∣ lhVal α :=
      hlh ▸ (nuVal_le_lh2_le_lhVal hR ha1 hαA hai le_rfl).2.2
    have hlift : liftChart R α v t = lhVal α :=
      (expand_root hR hαA hep hV.2.1 hV.1.2 hD id).1
    have hval : lhVal α = chainValue ((d + 1) + 2) :=
      lhVal_valueIndex (chainCanon (N := (d + 1) + 2) (by omega))
    refine ⟨m, α, hαA, hep, t, hrel, hlift.trans_le hlh.symm.le, ?_⟩
    rw [hlift, hval]
    exact hm
  · intro h d
    cases d with
    | zero =>
      exact ⟨1, by rw [towerID_eq_thetaSup]; exact chainValue_two_lt_thetaSup_two⟩
    | succ d =>
      obtain ⟨m, α, hαA, hep, t, hrel, hcap, hlt⟩ := h d
      exact ⟨m, (chainValue_le_lift_relative_top hR hαA hep hrel hcap).trans_lt hlt⟩

/-- **Decomposition of `Rich` into `A ≤ W` and `lhVal`-closure on `nativeChainIndex`:**
`Rich R (oneInf stdΩ)` iff `A ≤ oneInf stdΩ` and every `nativeChainIndex d < oneInf stdΩ`
has `lhVal (nativeChainIndex d) < oneInf stdΩ`. -/
theorem rich_oneInf_iff_answer_le_and_lhVal_closed :
    Rich R (oneInf stdΩ) ↔
      A ≤ oneInf stdΩ ∧
        ∀ d : ℕ, nativeChainIndex d < oneInf stdΩ → lhVal (nativeChainIndex d) < oneInf stdΩ := by
  rw [rich_iff hR]
  constructor
  · intro hCW
    refine ⟨RnAnswerCoreReduction.answer_le_coreBound.trans hCW, fun d _ => ?_⟩
    change lhVal (valueIndex (chainCanon (N := d + 2) (by omega))) < oneInf stdΩ
    rw [lhVal_valueIndex (chainCanon (N := d + 2) (by omega))]
    exact (RnKappaIndex.canonical_lt_coreBound (chainCanon (N := d + 2) (by omega))).trans_le hCW
  · rintro ⟨hAW, hcl⟩
    rw [coreBound_eq_iSup_chainValue]
    refine Ordinal.iSup_le fun d => ?_
    have hdW : nativeChainIndex d < oneInf stdΩ := (nativeChainIndex_lt_A d).trans_le hAW
    have hlt := hcl d hdW
    change lhVal (valueIndex (chainCanon (N := d + 2) (by omega))) < oneInf stdΩ at hlt
    rw [lhVal_valueIndex (chainCanon (N := d + 2) (by omega))] at hlt
    exact hlt.le

/-- **Cofinal weakening of `NativeTowerPrefixStep`:** to prove `Rich R (oneInf stdΩ)` via
Wilken's `μ`-tower `muTowerReference 1 (N + 1)`, it suffices that for every `d : ℕ` there is
*some* `N ≥ d + 2` whose first `d + 2` prefix evaluations form adjacent native `<₂`-steps. -/
theorem rich_oneInf_of_cofinal_tower_prefix_steps
    (hcof : ∀ d : ℕ, ∃ N : ℕ, d + 2 ≤ N ∧
      ∀ (i : ℕ), i + 1 < d + 2 →
        let s := muTowerReference 1 (N + 1)
        R 2 (Wilken2021W26PrincipalComponents.eval (s.take (i + 2)))
            (Wilken2021W26PrincipalComponents.eval (s.take (i + 3)))) :
    Rich R (oneInf stdΩ) := by
  rw [rich_iff hR, coreBound_eq_iSup_chainValue]
  refine Ordinal.iSup_le fun d => ?_
  obtain ⟨N, hdN, hstep⟩ := hcof d
  let s := muTowerReference 1 (N + 1)
  have hlen : s.length = N + 1 := muTowerReference_length 1 (N + 1)
  obtain ⟨z, hRf⟩ := muTowerReference_valid 1 (.inl rfl) N
  have hRS : IsLamRS 0 s := by
    refine ⟨.inl rfl, 0, s, by simp [segPrefix], .inr ⟨z, ?_⟩⟩
    simpa [upsilon_zero] using hRf
  have hTS : IsLamTS 0 s := lamRS_to_TS hRS hRf.ne_nil
  have hmem : ∀ x ∈ s, x < oneInf stdΩ := fun x hx => by
    rw [← infOp_one]
    exact (hRf.facts.2.2.2.2 x hx).2
  let f : Fin (d + 2) → O := fun j =>
    Wilken2021W26PrincipalComponents.eval (s.take (j.val + 2))
  have hjle : ∀ j : Fin (d + 2), j.val + 2 ≤ s.length := fun j => by rw [hlen]; omega
  have hjrow : ∀ j : Fin (d + 2), IsLamTS 0 (s.take (j.val + 2)) := fun j =>
    Wilken2021W89PrincipalGridRecognition.tracking_prefix_ts hTS (by omega) (hjle j)
  have hjne : ∀ j : Fin (d + 2), s.take (j.val + 2) ≠ [] := fun j => by
    apply List.ne_nil_of_length_pos
    rw [List.length_take, min_eq_left (hjle j)]
    omega
  have hf_mono : StrictMono f := by
    intro i j hij
    have hlt : i.val + 2 < j.val + 2 := Nat.add_lt_add_right hij 2
    let xs := s.take (j.val + 2)
    let p := xs.take (i.val + 2)
    let t := xs.drop (i.val + 2)
    have hed : p ++ t = xs := List.take_append_drop _ _
    have hep : p = s.take (i.val + 2) := by simp [p, xs, List.take_take, Nat.min_eq_left hlt.le]
    have htn : t ≠ [] := by
      apply List.ne_nil_of_length_pos
      simpa [t, xs, List.length_take, min_eq_left (hjle j)] using hlt
    change Wilken2021W26PrincipalComponents.eval (s.take (i.val + 2)) <
      Wilken2021W26PrincipalComponents.eval xs
    apply ((Wilken2021W25Evaluator.repaired_thm336).2.2.2.1 _ _ ⟨0, hjrow i⟩ ⟨0, hjrow j⟩).1
    change SeqLexLT (s.take (i.val + 2)) xs
    rw [← hep, ← hed]
    exact SeqLexLT.of_prefix _ htn
  have hf_rel : ∀ i j : Fin (d + 2), i ≤ j → R 2 (f i) (f j) := by
    have H (i : Fin (d + 2)) : ∀ j : ℕ, ∀ hj : j < d + 2, i.val ≤ j → R 2 (f i) (f ⟨j, hj⟩) := by
      intro j
      induction j with
      | zero =>
        intro hj hle
        have hEq : i = ⟨0, hj⟩ := Fin.ext (le_antisymm hle (Nat.zero_le _))
        rw [hEq]
        exact RnSerialCalibration.rows_refl hR (by decide) le_rfl _
      | succ j ih =>
        intro hj hle
        by_cases heq : i.val = j + 1
        · have hEq : i = ⟨j + 1, hj⟩ := Fin.ext heq
          rw [hEq]
          exact RnSerialCalibration.rows_refl hR (by decide) le_rfl _
        · have hij : i.val ≤ j := by omega
          have hj' : j < d + 2 := by omega
          exact Proofs.N61.presented_row_trans hR le_rfl (ih hj' hij) (hstep j hj)
    intro i j hij
    exact H i j.val j.isLt hij
  have hlast_lt : f nativeChainLast < oneInf stdΩ := by
    have hWp : IsAddPrincipal (upsilon 1) :=
      epsP₁₉ (by change ω ^ upsilon 1 = upsilon 1; simpa only [zero_add] using upsilon_succ_eps 0)
    have hWt : IsExtTS [upsilon 1] :=
      ⟨0, .inl rfl, _, hWp, .inl ⟨rfl, (upsilon_strictMono zero_lt_one).le, by simp⟩⟩
    have hWel : Wilken2021W26PrincipalComponents.eval [upsilon 1] = oneInf stdΩ := by
      have e := Wilken2021W26PrincipalComponents.kappa_closed_upper (l := 0) (.inl rfl) 0
      rw [Wilken2021W26PrincipalComponents.kappa_fixes_upsilon] at e
      simpa [segPrefix, upsilon_one_eq] using e
    have hlex : SeqLexLT (s.take (nativeChainLast (n := d).val + 2)) [upsilon 1] := by
      cases hEq : s.take (nativeChainLast (n := d).val + 2) with
      | nil => exact (hjne nativeChainLast hEq).elim
      | cons x p =>
        apply List.Lex.rel
        have hxmem : x ∈ s := List.mem_of_mem_take (hEq ▸ List.Mem.head p)
        exact (hmem x hxmem).trans_eq upsilon_one_eq.symm
    exact (((Wilken2021W25Evaluator.repaired_thm336).2.2.2.1 _ _
      ⟨0, hjrow nativeChainLast⟩ hWt).1 hlex).trans_eq hWel
  exact (chainValue_le_of_nativeChain hR ⟨hf_mono, hf_rel⟩).trans hlast_lt.le

end RichCriteria

/-! ### 4. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def on1 : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def on2 : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def on3 : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def onOmega3 : ONote := ONote.oadd on3 1 ONote.zero
private def onOmega3Endpoint : ONote := ONote.oadd on3 1 on3
private def onOmegaSq : ONote := ONote.oadd on2 1 ONote.zero
private def onOmegaPowOmegaSq : ONote := ONote.oadd onOmegaSq 1 ONote.zero
private def onOmegaPowOmegaSqEndpoint : ONote :=
  ONote.oadd onOmegaSq 1 (ONote.oadd on2 1 on2)

/-- Below `ε₀`, `endpoint (ω^3) = ω^3 + 3`. -/
theorem r1calc_endpoint_omega3 :
    endpoint onOmega3 = onOmega3Endpoint := by decide

/-- Below `ε₀`, `ω^3 ≤₁ ω^3 + 3`. -/
theorem r1calc_interval_omega3 :
    intervalCheck ⟨onOmega3, by decide⟩ ⟨onOmega3Endpoint, by decide⟩ = true := by decide

/-- Below `ε₀`, `endpoint (ω^(ω^2)) = ω^(ω^2) + ω^2 + 2`. -/
theorem r1calc_endpoint_omega_pow_omega_sq :
    endpoint onOmegaPowOmegaSq = onOmegaPowOmegaSqEndpoint := by decide

/-- Below `ε₀`, `ω^(ω^2) ≤₁ ω^(ω^2) + ω^2 + 2`. -/
theorem r1calc_interval_omega_pow_omega_sq :
    intervalCheck ⟨onOmegaPowOmegaSq, by decide⟩
      ⟨onOmegaPowOmegaSqEndpoint, by decide⟩ = true := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightRichChainUpper

#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.lhVal_eps0_eq
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.nativeChainIndex_zero_eq_eps0
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.nativeChainIndex_zero_eq_towerID_zero
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.kappaVal_nativeChainIndex_zero_eq_towerID_zero
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.chainValue_two_lt_gamma0
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.gridChainBelow_gamma0_zero
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.gridChainBelow_towerID_one_zero
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.gamma0_le_firstNativeHighBase
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.firstNativeHighBase_lt_firstChartBeyondCycle
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.firstChartBeyondCycle_le_nativeChainIndex_succ
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.firstChartBeyondCycle_lt_chainValue_three
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.not_gridChainBelow_succ_of_le_firstChartBeyondCycle
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.not_gridChainBelow_one_gamma0
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.rich_oneInf_iff_forall_exists_towerID_chainValue
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.rich_oneInf_iff_forall_exists_towerID_kappaRoot
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.rich_oneInf_iff_forall_exists_towerID_gridChain
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.rich_oneInf_iff_terminal_relative_chains_below_towerID
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.rich_oneInf_iff_answer_le_and_lhVal_closed
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.rich_oneInf_of_cofinal_tower_prefix_steps
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.r1calc_endpoint_omega3
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.r1calc_interval_omega3
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.r1calc_endpoint_omega_pow_omega_sq
#print axioms LogicUnity.CrossRepo.HeightRichChainUpper.r1calc_interval_omega_pow_omega_sq
