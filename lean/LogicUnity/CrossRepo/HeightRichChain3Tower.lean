import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.HeightRichTowerBands
import LogicUnity.CrossRepo.HeightRichChainUpper
import LogicUnity.CrossRepo.HeightStopsBeyondCycle
import LogicUnity.CrossRepo.Wilken2021FineLoc
import R1Calculator

/-!
# HEIGHT (`Rich` direction): Exact Tower-Level Reduction for `chainValue 3`, `nextEps`-Closure of `towerID (m + 1)`, and Poly-Cycle Lower Alignment

Advances Queue 1 of `ROADMAP.md` (**HEIGHT**, `Rich` direction:
`∀ d, ∃ m, chainValue (d + 2) < thetaSup stdΩ (m + 1) 0` and the first open level
`chainValue 3 < thetaSup stdΩ 3 0`), building directly on the unconditional first-level
characterization in `NativeMuFirstLevelFinal` (A-R1578), the tower-band geometry in
`HeightRichTowerBands` (A-R1574), the `Rich` criteria in `HeightRichChainUpper` (A-R1570),
and the polynomial-cycle barrier in `HeightStopsBeyondCycle` (A-R1573).

## Main unconditional results (pure `R₂`, `hR : presents (· ≤ 2) false R`)

1. **`nextEps`-closure of every positive Wilken tower level `towerID (m + 1)` and `oneInf stdΩ`:**
   - `Omega1_lt_nest_succ`: `stdΩ 1 < nest stdΩ (m + 2) 1` for all `m : ℕ`.
   - `nextEps_lt_towerID_succ`: for every `m : ℕ` and every `α < towerID (m + 1)`,
     `nextEps α < towerID (m + 1)`.
   - `nextEps_lt_oneInf`: for every `α < oneInf stdΩ`, `nextEps α < oneInf stdΩ`.
   - `nextEps_le_alphaPlus_towerID`: for every `m : ℕ` and every `α ≤ towerID m`,
     `nextEps α ≤ alphaPlus stdΩ (towerID m) < towerID (m + 1)`.

2. **Exact index-level and single-`μ`-witness reductions for `chainValue 3` across all tower levels:**
   - `chainValue_three_lt_towerID_succ_iff`: for every `m : ℕ`,
     `chainValue 3 < towerID (m + 1) ↔ nativeChainIndex 1 < towerID (m + 1)`
     (eliminating `nextEps` from `NativeMuFirstLevel.chainValue_three_lt_thetaSup` and
     generalizing from `thetaSup stdΩ 3 0 = towerID 2` to every `towerID (m + 1)`).
   - `chainValue_three_lt_thetaSup_three_iff_index`:
     `chainValue 3 < thetaSup stdΩ 3 0 ↔ nativeChainIndex 1 < thetaSup stdΩ 3 0`.
   - `chainValue_three_lt_oneInf_iff_index`:
     `chainValue 3 < oneInf stdΩ ↔ nativeChainIndex 1 < oneInf stdΩ`.
   - `chainValue_three_lt_towerID_succ_iff_mu_witness`: for every `m : ℕ`,
     `chainValue 3 < towerID (m + 1) ↔ ∃ α < towerID (m + 1), α < A ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muVal R α`.
   - `chainValue_three_lt_oneInf_iff_mu_witness`:
     `chainValue 3 < oneInf stdΩ ↔ ∃ α < oneInf stdΩ, α < A ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muVal R α`.
   - `gridChainBelow_towerID_succ_one_iff_mu_witness`: for every `m : ℕ`,
     `GridChainBelow R (towerID (m + 1)) 1 ↔ ∃ α < towerID (m + 1), α < A ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muVal R α`.
   - `chainValue_three_lt_towerID_succ_of_index_le`: if `nativeChainIndex 1 ≤ towerID m`
     (in particular, even if `nativeChainIndex 1 = towerID 1 = BHO`), then
     `nextEps (nativeChainIndex 1) ≤ alphaPlus stdΩ (towerID m)` and
     `chainValue 3 ≤ alphaPlus stdΩ (towerID m) * (ω + 1) < towerID (m + 1)`.

3. **Upgraded lower barrier for all `nativeChainIndex (n + 1)` and `chainValue 3`:**
   - `firstChartBeyondPolyCycles_le_nativeChainIndex_succ`: for every `n : ℕ`,
     `FirstChartBeyondPolyCycles R ≤ nativeChainIndex (n + 1)`
     (upgrading `HeightRichChainUpper.firstChartBeyondCycle_le_nativeChainIndex_succ` from
     `FirstChartBeyondCycle R` to `FirstChartBeyondPolyCycles R`).
   - `firstChartBeyondPolyCycles_lt_chainValue_three`:
     `FirstChartBeyondCycle R ≤ FirstChartBeyondPolyCycles R ∧ FirstChartBeyondPolyCycles R ≤ nativeChainIndex 1 ∧ nativeChainIndex 1 < nextEps (nativeChainIndex 1) ∧ nextEps (nativeChainIndex 1) < chainValue 3`.
   - `not_gridChainBelow_succ_of_le_firstChartBeyondPolyCycles`: no `(n + 3)`-point grid chain
     exists below any `L ≤ FirstChartBeyondPolyCycles R`.

4. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.

*Scope caveat:* `chainValue 3 < thetaSup stdΩ 3 0`, `chainValue 3 < oneInf stdΩ`, and
`Rich R (oneInf stdΩ)` remain open unconditionally; this module reduces the `d = 1` upper bound
at every positive Wilken tower level to exhibiting a single epsilon index `α < towerID (m + 1)`
(with `α < A`) satisfying `nextEps α ≤ muVal R α`.
-/

namespace LogicUnity.CrossRepo.HeightRichChain3Tower

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A rel2 admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight
open LogicUnity.CrossRepo.HeightTowerLocChains (Omega_le_nest nest_isPrincipal
  nest_lt_thetaLimSup thetaSup_eq_thetaLim_nest isEps_thetaSup one_lt_thetaSup)
open LogicUnity.CrossRepo.HeightRichTowerBands (nest_one_lt_succ alphaPlus_towerID_lt_succ
  isEps_alphaPlus_towerID towerID_lt_alphaPlus_towerID)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps lt_nextEps nextEps_isEps
  nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.HeightStopsBeyondCycle (FirstChartBeyondPolyCycles
  firstChartBeyondPolyCycles_spec firstChartBeyondCycle_le_firstChartBeyondPolyCycles
  native_long_grid_chain_requires_poly_cycles)
open LogicUnity.CrossRepo.NativeMuFirstLevel (nativeChainIndex_one_isLeast_mu
  chainValue_three)
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open scoped Ordinal

local notation "Ω₁" => stdΩ 1

/-! ### 1. `nextEps`-closure of `towerID (m + 1)` and `oneInf stdΩ`, and `alphaPlus` band bound -/

section NextEpsTowerClosure

/-- `Ω₁ ≤ nest stdΩ 1 1 < nest stdΩ (m + 2) 1` for every `m : ℕ`. -/
theorem Omega1_lt_nest_succ (m : ℕ) : Ω₁ < nest stdΩ (m + 2) 1 := by
  induction m with
  | zero =>
    exact Omega_le_nest.trans_lt (nest_one_lt_succ 0)
  | succ m ih =>
    exact ih.trans (nest_one_lt_succ (m + 1))

/-- Every positive Wilken tower level `towerID (m + 1) = thetaSup stdΩ (m + 2) 0` is closed
under `nextEps`: if `α < towerID (m + 1)`, then `nextEps α < towerID (m + 1)`. -/
theorem nextEps_lt_towerID_succ (m : ℕ) {α : O} (hα : α < towerID (m + 1)) :
    nextEps α < towerID (m + 1) := by
  have hσ : α < Ω₁ := hα.trans ((towerID_lt_W (m + 1)).trans (oneInf_lt stdLadder))
  have hT_Omega1 : TLim stdΩ 1 Ω₁ := by
    rw [← thetaLim_zero stdLadder 1]
    exact TLim.high le_rfl (stdLadder.pos _) (TLim.lowΩ (stdLadder.pos 1))
  have hnest_gt : Ω₁ < nest stdΩ (m + 2) 1 := Omega1_lt_nest_succ m
  have hα_lt_nest : α < nest stdΩ (m + 2) 1 := hσ.trans hnest_gt
  have hsum_lt_nest : Ω₁ + α < nest stdΩ (m + 2) 1 :=
    nest_isPrincipal hnest_gt hα_lt_nest
  have hdom_nest : nest stdΩ (m + 2) 1 < thetaLimSup stdΩ 1 :=
    nest_lt_thetaLimSup (n := m + 2) (m := 1) (by omega)
  have hdom_sum : Ω₁ + α < thetaLimSup stdΩ 1 := hsum_lt_nest.trans hdom_nest
  have hα_lt_e : α < thetaLim stdΩ 0 (Ω₁ + α) :=
    lt_thetaLim_add stdLadder (dvd_refl Ω₁) hσ hdom_sum
  have he_eps : (ω : O) ^ thetaLim stdΩ 0 (Ω₁ + α) = thetaLim stdΩ 0 (Ω₁ + α) :=
    ((thetaLim_epsilon_iff (m := 0) stdLadder hdom_sum).2 le_self_add).1
  have hstar_lt : starLim stdΩ 0 (Ω₁ + α) < thetaLim stdΩ 0 (nest stdΩ (m + 2) 1) := by
    have hle : starLim stdΩ 0 (Ω₁ + α) ≤ α := by
      have h1 := starLim_add_low stdLadder hT_Omega1 hσ
      rw [starLim_Omega1 stdLadder, max_eq_right (zero_le : (0 : O) ≤ α)] at h1
      exact h1
    rw [← thetaSup_eq_thetaLim_nest (m + 1), ← towerID_eq_thetaSup (m + 1)]
    exact hle.trans_lt hα
  have he_lt : thetaLim stdΩ 0 (Ω₁ + α) < towerID (m + 1) := by
    rw [towerID_eq_thetaSup (m + 1), thetaSup_eq_thetaLim_nest (m + 1)]
    exact thetaLim_lt_of_lt (m := 0) stdLadder hdom_sum hdom_nest hsum_lt_nest hstar_lt
  exact (nextEps_le_of_lt_eps hα_lt_e he_eps).trans_lt he_lt

/-- `oneInf stdΩ` is closed under `nextEps`. -/
theorem nextEps_lt_oneInf {α : O} (hα : α < oneInf stdΩ) :
    nextEps α < oneInf stdΩ := by
  rw [← iSup_towerID] at hα
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hα
  have hm' : α < towerID (m + 1) :=
    hm.trans ((towerID_lt_alphaPlus_towerID m).trans (alphaPlus_towerID_lt_succ m))
  exact (nextEps_lt_towerID_succ m hm').trans (towerID_lt_W (m + 1))

/-- For any `α ≤ towerID m`, `nextEps α` lies at or below `alphaPlus stdΩ (towerID m)`
(and hence strictly below `towerID (m + 1)`). -/
theorem nextEps_le_alphaPlus_towerID (m : ℕ) {α : O} (hα : α ≤ towerID m) :
    nextEps α ≤ alphaPlus stdΩ (towerID m) :=
  nextEps_le_of_lt_eps (hα.trans_lt (towerID_lt_alphaPlus_towerID m)) (isEps_alphaPlus_towerID m)

/-- Every epsilon number `e` satisfies `x < e → x * (ω + 1) < e`. -/
private theorem mul_omega_add_one_lt_of_isEps {e x : O} (he : (ω : O) ^ e = e) (hx : x < e) :
    x * (ω + 1) < e := by
  have h1 : (1 : O) < e := (admissible_epsilon he).1
  have hω_lt : ω < e := by
    have h := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1
    rwa [Ordinal.opow_one, he] at h
  have hadd : IsPrincipal (· + ·) e := he ▸ isPrincipal_add_omega0_opow e
  have hmul : IsPrincipal (· * ·) e := by
    have U : (ω : O) ^ ((ω : O) ^ e) = e := by rw [he, he]
    exact U ▸ Ordinal.isPrincipal_mul_omega0_opow_opow e
  exact hmul hx (hadd hω_lt h1)

end NextEpsTowerClosure

/-! ### 2. Exact index-level and single-`μ`-witness reductions for `chainValue 3` -/

section ChainValueThreeTowerReduction

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

/-- **Exact tower-level equivalence for `chainValue 3`:** for every positive Wilken tower
level `towerID (m + 1) = thetaSup stdΩ (m + 2) 0`, `chainValue 3 < towerID (m + 1)` iff
`nativeChainIndex 1 < towerID (m + 1)` (eliminating `nextEps`). -/
theorem chainValue_three_lt_towerID_succ_iff (m : ℕ) :
    chainValue 3 < towerID (m + 1) ↔ nativeChainIndex 1 < towerID (m + 1) := by
  rw [chainValue_three hR]
  constructor
  · intro h
    have h1 : nativeChainIndex 1 < nextEps (nativeChainIndex 1) := lt_nextEps _
    have h2 : nextEps (nativeChainIndex 1) ≤ nextEps (nativeChainIndex 1) * (ω + 1) := by
      simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.2
        (Ordinal.omega0_pos.trans (lt_add_one ω))) (nextEps (nativeChainIndex 1))
    exact (h1.trans_le h2).trans h
  · intro h
    have heps : (ω : O) ^ towerID (m + 1) = towerID (m + 1) := by
      rw [towerID_eq_thetaSup]
      exact isEps_thetaSup (m + 1)
    exact mul_omega_add_one_lt_of_isEps heps (nextEps_lt_towerID_succ m h)

/-- Specialization to the first open level `thetaSup stdΩ 3 0 = towerID 2`, sharpening
`NativeMuFirstLevel.chainValue_three_lt_thetaSup`. -/
theorem chainValue_three_lt_thetaSup_three_iff_index :
    chainValue 3 < thetaSup stdΩ 3 0 ↔ nativeChainIndex 1 < thetaSup stdΩ 3 0 := by
  rw [← towerID_eq_thetaSup 2]
  exact chainValue_three_lt_towerID_succ_iff hR 1

/-- Specialization to the Bachmann-Howard level `thetaSup stdΩ 2 0 = towerID 1`. -/
theorem chainValue_three_lt_thetaSup_two_iff_index :
    chainValue 3 < thetaSup stdΩ 2 0 ↔ nativeChainIndex 1 < thetaSup stdΩ 2 0 := by
  rw [← towerID_eq_thetaSup 1]
  exact chainValue_three_lt_towerID_succ_iff hR 0

/-- Exact `oneInf stdΩ` equivalence for `chainValue 3`. -/
theorem chainValue_three_lt_oneInf_iff_index :
    chainValue 3 < oneInf stdΩ ↔ nativeChainIndex 1 < oneInf stdΩ := by
  rw [← iSup_towerID]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 h
    have hm' : chainValue 3 < towerID (m + 1) :=
      hm.trans ((towerID_lt_alphaPlus_towerID m).trans (alphaPlus_towerID_lt_succ m))
    exact Ordinal.lt_iSup_iff.2 ⟨m + 1, (chainValue_three_lt_towerID_succ_iff hR m).1 hm'⟩
  · intro h
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 h
    have hm' : nativeChainIndex 1 < towerID (m + 1) :=
      hm.trans ((towerID_lt_alphaPlus_towerID m).trans (alphaPlus_towerID_lt_succ m))
    exact Ordinal.lt_iSup_iff.2 ⟨m + 1, (chainValue_three_lt_towerID_succ_iff hR m).2 hm'⟩

/-- **Single-`μ`-witness reduction at every `towerID (m + 1)`:**
`chainValue 3 < towerID (m + 1)` iff there exists *some* epsilon index `α < towerID (m + 1)`
below `A` whose `μ`-chart reaches `nextEps α`. -/
theorem chainValue_three_lt_towerID_succ_iff_mu_witness (m : ℕ) :
    chainValue 3 < towerID (m + 1) ↔
      ∃ α < towerID (m + 1), α < A ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muVal R α := by
  rw [chainValue_three_lt_towerID_succ_iff hR m]
  have hL := nativeChainIndex_one_isLeast_mu hR
  constructor
  · intro h
    exact ⟨nativeChainIndex 1, h, hL.1.1, hL.1.2.1, hL.1.2.2⟩
  · rintro ⟨α, hαt, hαA, hep, hmu⟩
    exact (hL.2 ⟨hαA, hep, hmu⟩).trans_lt hαt

/-- **Single-`μ`-witness reduction at `oneInf stdΩ`:**
`chainValue 3 < oneInf stdΩ` iff there exists an epsilon index `α < oneInf stdΩ` below `A`
with `nextEps α ≤ muVal R α`. -/
theorem chainValue_three_lt_oneInf_iff_mu_witness :
    chainValue 3 < oneInf stdΩ ↔
      ∃ α < oneInf stdΩ, α < A ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muVal R α := by
  rw [chainValue_three_lt_oneInf_iff_index hR]
  have hL := nativeChainIndex_one_isLeast_mu hR
  constructor
  · intro h
    exact ⟨nativeChainIndex 1, h, hL.1.1, hL.1.2.1, hL.1.2.2⟩
  · rintro ⟨α, hαW, hαA, hep, hmu⟩
    exact (hL.2 ⟨hαA, hep, hmu⟩).trans_lt hαW

/-- **Grid-chain equivalence at `d = 1`:** `GridChainBelow R (towerID (m + 1)) 1` is equivalent
to exhibiting a single epsilon index `α < towerID (m + 1)` below `A` with `nextEps α ≤ muVal R α`. -/
theorem gridChainBelow_towerID_succ_one_iff_mu_witness (m : ℕ) :
    GridChainBelow R (towerID (m + 1)) 1 ↔
      ∃ α < towerID (m + 1), α < A ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muVal R α := by
  rw [gridChain_iff_chainValue_lt hR (towerID (m + 1)) 1]
  exact chainValue_three_lt_towerID_succ_iff_mu_witness hR m

/-- **Band-jump theorem:** if `nativeChainIndex 1 ≤ towerID m` (including the boundary case
`nativeChainIndex 1 = towerID 1 = BHO`), then `nextEps (nativeChainIndex 1) ≤ alphaPlus stdΩ (towerID m)`
and `chainValue 3 ≤ alphaPlus stdΩ (towerID m) * (ω + 1) < towerID (m + 1)`. -/
theorem chainValue_three_lt_towerID_succ_of_index_le (m : ℕ)
    (hle : nativeChainIndex 1 ≤ towerID m) :
    nextEps (nativeChainIndex 1) ≤ alphaPlus stdΩ (towerID m) ∧
    chainValue 3 ≤ alphaPlus stdΩ (towerID m) * (ω + 1) ∧
    chainValue 3 < towerID (m + 1) := by
  have h1 : nextEps (nativeChainIndex 1) ≤ alphaPlus stdΩ (towerID m) :=
    nextEps_le_alphaPlus_towerID m hle
  have h2 : chainValue 3 ≤ alphaPlus stdΩ (towerID m) * (ω + 1) := by
    rw [chainValue_three hR]
    exact mul_le_mul_left h1 (ω + 1)
  have heps : (ω : O) ^ towerID (m + 1) = towerID (m + 1) := by
    rw [towerID_eq_thetaSup]
    exact isEps_thetaSup (m + 1)
  have h3 : alphaPlus stdΩ (towerID m) * (ω + 1) < towerID (m + 1) :=
    mul_omega_add_one_lt_of_isEps heps (alphaPlus_towerID_lt_succ m)
  exact ⟨h1, h2, h2.trans_lt h3⟩

end ChainValueThreeTowerReduction

/-! ### 3. Upgraded lower barrier: `FirstChartBeyondPolyCycles R ≤ nativeChainIndex (n + 1)` -/

section PolyCycleLowerBarrier

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

/-- Every `(n + 3)`-point canonical chain host `nativeChainIndex (n + 1)` lies at or above
`FirstChartBeyondPolyCycles R`, upgrading `HeightRichChainUpper.firstChartBeyondCycle_le_nativeChainIndex_succ`. -/
theorem firstChartBeyondPolyCycles_le_nativeChainIndex_succ (n : ℕ) :
    FirstChartBeyondPolyCycles R ≤ nativeChainIndex (n + 1) := by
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
  have hr : ∀ i j : Fin (n + 2), i ≤ j → rel2 α (α * g i) (α * g j) := fun i j hij => by
    rw [← hg i, ← hg j]
    exact hrel i j hij
  have hmu : (ω : O) ^ (α * ω ^ ω) ≤ muVal R α :=
    native_long_grid_chain_requires_poly_cycles hR hαA hep le_rfl g hg_mono hB hr
  exact (firstChartBeyondPolyCycles_spec hR).2 ⟨hαA, hep, hmu⟩

/-- Full inequality chain placing `FirstChartBeyondPolyCycles R` below `chainValue 3`. -/
theorem firstChartBeyondPolyCycles_lt_chainValue_three :
    FirstChartBeyondCycle R ≤ FirstChartBeyondPolyCycles R ∧
    FirstChartBeyondPolyCycles R ≤ nativeChainIndex 1 ∧
    nativeChainIndex 1 < nextEps (nativeChainIndex 1) ∧
    nextEps (nativeChainIndex 1) < chainValue 3 := by
  have h1 := firstChartBeyondCycle_le_firstChartBeyondPolyCycles hR
  have h2 := firstChartBeyondPolyCycles_le_nativeChainIndex_succ hR 0
  have h3 := lt_nextEps (nativeChainIndex 1)
  have h4 : nextEps (nativeChainIndex 1) < chainValue 3 := by
    rw [chainValue_three hR]
    have hpos : (0 : O) < nextEps (nativeChainIndex 1) :=
      (zero_le : (0 : O) ≤ nativeChainIndex 1).trans_lt h3
    simpa only [mul_one] using
      (mul_lt_mul_iff_right₀ hpos).2 (Ordinal.one_lt_omega0.trans (lt_add_one ω))
  exact ⟨h1, h2, h3, h4⟩

/-- No `(n + 3)`-point grid chain (`GridChainBelow R L (n + 1)`) exists below any
`L ≤ FirstChartBeyondPolyCycles R`. -/
theorem not_gridChainBelow_succ_of_le_firstChartBeyondPolyCycles {L : O}
    (hL : L ≤ FirstChartBeyondPolyCycles R) (n : ℕ) : ¬ GridChainBelow R L (n + 1) := by
  intro hG
  have hlt : chainValue ((n + 1) + 2) < L :=
    (gridChain_iff_chainValue_lt hR L (n + 1)).1 hG
  have h3_le : chainValue 3 ≤ chainValue ((n + 1) + 2) :=
    HeightChainReachUpsilon.chainValue_strictMono.monotone (show (1 : ℕ) ≤ n + 1 by omega)
  have hP := firstChartBeyondPolyCycles_lt_chainValue_three hR
  have hpoly_lt : FirstChartBeyondPolyCycles R < chainValue 3 :=
    hP.2.1.trans_lt (hP.2.2.1.trans hP.2.2.2)
  exact (hpoly_lt.trans_le h3_le).not_gt (hlt.trans_le hL)

end PolyCycleLowerBarrier

/-! ### 4. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def on1 : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def on3 : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def on4 : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def onOmega4 : ONote := ONote.oadd on4 1 ONote.zero
private def onOmega4Endpoint : ONote := ONote.oadd on4 1 on4
private def onOmega3 : ONote := ONote.oadd on3 1 ONote.zero
private def onOmegaPowOmega3 : ONote := ONote.oadd onOmega3 1 ONote.zero
private def onOmegaPowOmega3Endpoint : ONote :=
  ONote.oadd onOmega3 1 (ONote.oadd on3 1 on3)

/-- Below `ε₀`, `endpoint (ω^4) = ω^4 + 4`. -/
theorem r1calc_endpoint_omega4 :
    endpoint onOmega4 = onOmega4Endpoint := by decide

/-- Below `ε₀`, `ω^4 ≤₁ ω^4 + 4`. -/
theorem r1calc_interval_omega4 :
    intervalCheck ⟨onOmega4, by decide⟩ ⟨onOmega4Endpoint, by decide⟩ = true := by decide

/-- Below `ε₀`, `endpoint (ω^(ω^3)) = ω^(ω^3) + ω^3 + 3`. -/
theorem r1calc_endpoint_omega_pow_omega3 :
    endpoint onOmegaPowOmega3 = onOmegaPowOmega3Endpoint := by decide

/-- Below `ε₀`, `ω^(ω^3) ≤₁ ω^(ω^3) + ω^3 + 3`. -/
theorem r1calc_interval_omega_pow_omega3 :
    intervalCheck ⟨onOmegaPowOmega3, by decide⟩
      ⟨onOmegaPowOmega3Endpoint, by decide⟩ = true := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightRichChain3Tower

#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.Omega1_lt_nest_succ
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.nextEps_lt_towerID_succ
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.nextEps_lt_oneInf
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.nextEps_le_alphaPlus_towerID
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.chainValue_three_lt_towerID_succ_iff
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.chainValue_three_lt_thetaSup_three_iff_index
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.chainValue_three_lt_thetaSup_two_iff_index
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.chainValue_three_lt_oneInf_iff_index
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.chainValue_three_lt_towerID_succ_iff_mu_witness
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.chainValue_three_lt_oneInf_iff_mu_witness
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.gridChainBelow_towerID_succ_one_iff_mu_witness
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.chainValue_three_lt_towerID_succ_of_index_le
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.firstChartBeyondPolyCycles_le_nativeChainIndex_succ
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.firstChartBeyondPolyCycles_lt_chainValue_three
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.not_gridChainBelow_succ_of_le_firstChartBeyondPolyCycles
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.r1calc_endpoint_omega4
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.r1calc_interval_omega4
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.r1calc_endpoint_omega_pow_omega3
#print axioms LogicUnity.CrossRepo.HeightRichChain3Tower.r1calc_interval_omega_pow_omega3
