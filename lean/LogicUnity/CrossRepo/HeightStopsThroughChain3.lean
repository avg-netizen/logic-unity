import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.HeightStopsBeyondCycle
import LogicUnity.CrossRepo.HeightRichTowerBands

/-!
# HEIGHT (`Stops` Direction): Native Open Walls Through `nativeChainIndex 1`, Exact First Defect at `α₁⁺`, and Post-`chainValue 3` Dichotomy

This module advances the `Stops` direction of `ROADMAP.md` Queue 1 (`HEIGHT`, `C = W`) beyond
`HeightStopsBeyondCycle` (`A-R1573`, which stopped at `FirstChartBeyondPolyCycles R`) using the
unconditional first-level theorem `NativeMuFirstLevelFinal` (`A-R1578`).

Main unconditional results for any pure `R₂` presentation `hR : presents (· ≤ 2) false R`, with
`α₁ := nativeChainIndex 1`, `α₁⁺ := nextEps α₁`, and `α₁⁺⁺ := nextEps (nextEps α₁)`:

1. **Unconditional `Stops` through `nativeChainIndex 1`:**
   - `firstChartBeyondPolyCycles_le_nativeChainIndex_one`:
     `FirstChartBeyondPolyCycles R ≤ α₁`.
   - `lhVal_lt_eps_of_le_nativeChainIndex_one`:
     for every epsilon ordinal `β ≤ α₁` and every `x < β`, `lhVal x < β`.
   - `native_stops_through_nativeChainIndex_one`:
     for every epsilon ordinal `β ≤ α₁`,
     `kappaVal R β = β ∧ Min1 (R 1) β ∧ OpenWall R β ∧ RoadmapHeight.Stops R β ∧ β ≤ coreBound`.
   - `nativeChainIndex_one_is_native_wall`:
     the headline instance at `β = α₁`.

2. **Exact first epsilon defect at `α₁⁺` and exact wall status of `chainValue 3`:**
   - `nativeChainIndex_strictMono`: `StrictMono nativeChainIndex`, giving `α₁⁺ < A` and `α₁⁺⁺ < A`.
   - `rel1_nativeChainIndex_one_nextEps`: `R 1 α₁ α₁⁺`.
   - `rel1_nativeChainIndex_one_chainValue_three`: `R 1 α₁ (chainValue 3)`.
   - `not_min1_nextEps_nativeChainIndex_one`, `not_openWall_nextEps_nativeChainIndex_one`,
     `not_stops_nextEps_nativeChainIndex_one`, `nextEps_lt_kappaVal_nextEps`:
     `α₁⁺` fails `Min1 (R 1)`, `OpenWall R`, `RoadmapHeight.Stops R`, and `κ`-fixity
     (`α₁⁺ < chainValue 3 < chainValue 3 + 1 = kappaVal R (α₁ + 1) < kappaVal R α₁⁺`).
   - `isLeast_eps_not_min1`, `isLeast_eps_not_openWall`, `isLeast_eps_not_stops`,
     `isLeast_eps_kappa_ne_self`:
     `α₁⁺` is the **exact least** epsilon ordinal where `Min1`, `OpenWall`, `Stops`, and
     `κ(β) = β` first fail.
   - `kappaVal_nativeChainIndex_one_succ`:
     `kappaVal R (α₁ + 1) = chainValue 3 + 1`, so `chainValue 3` is a hard wall
     (`¬ Min1`, `¬ OpenWall`, `¬ Stops`) while `chainValue 3 + 1` is `Min1` and `OpenWall`.
   - `native_stops_at_kappa_limit_above_chain3`:
     for every limit ordinal `λ` with `α₁ < λ < A` (in particular `λ = α₁ + ω`),
     `chainValue 3 < kappaVal R λ` and `kappaVal R λ` is unconditionally `Min1`, `OpenWall`,
     `Stops`, and `≤ coreBound`.

3. **Exact post-`chainValue 3` `κ`-fixity and `Stops` characterization:**
   - `native_stops_above_chain3_of_mu_lt`:
     for any epsilon ordinal `γ` with `α₁⁺ < γ < A` such that every epsilon `β` with
     `α₁ < β < γ` satisfies `muVal R β < nextEps β`, we have unconditionally
     `kappaVal R γ = γ ∧ Min1 (R 1) γ ∧ OpenWall R γ ∧ RoadmapHeight.Stops R γ ∧ γ ≤ coreBound`.
   - `kappaVal_nextEps_nextEps_eq_self_iff`:
     the exact equivalence `kappaVal R α₁⁺⁺ = α₁⁺⁺ ↔ muVal R α₁⁺ < α₁⁺⁺`.
   - `nextEps_nextEps_stops_dichotomy`:
     either `muVal R α₁⁺ < α₁⁺⁺` (in which case `α₁⁺⁺ > chainValue 3` is a native `κ`-fixed
     `Min1` / `OpenWall` / `Stops` ordinal `≤ coreBound`) or `α₁⁺⁺ ≤ muVal R α₁⁺` (in which case
     `α₁⁺⁺ ≤ lhVal α₁⁺ < coreBound` and `kappaVal R α₁⁺⁺ ≠ α₁⁺⁺`).

4. **`R1Calculator` kernel checks (`by decide`) below `ε₀`.**
-/

namespace LogicUnity.CrossRepo.HeightStopsThroughChain3

open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open Alexander313.Carlson (coreBound)
open RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall min1_of_stops stops_of_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps
  nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.HeightStopsBeyondCycle
  (FirstChartBeyondPolyCycles firstChartBeyondPolyCycles_spec)
open LogicUnity.CrossRepo.NativeMuFirstLevel

/-! ### 1. Unconditional `Stops` through `nativeChainIndex 1` -/

section ThroughChainIndexOne

/-- `FirstChartBeyondPolyCycles R ≤ nativeChainIndex 1` unconditionally. -/
theorem firstChartBeyondPolyCycles_le_nativeChainIndex_one {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    FirstChartBeyondPolyCycles R ≤ nativeChainIndex 1 := by
  let α := nativeChainIndex 1
  have hαA : α < A := nativeChainIndex_lt_A 1
  have hα_ep : (ω : O) ^ α = α := (terminal_data_for_native_chain hR 0).1
  have hμ_ge : nextEps α ≤ muVal R α := nextEps_le_mu_nativeChainIndex_one hR
  have hE : (ω : O) ^ nextEps α = nextEps α := nextEps_isEps α
  have hP := eps_principal hE
  have hα_lt : α < nextEps α := lt_nextEps α
  have hω_lt : (ω : O) < nextEps α := by
    have h1 : (1 : O) < nextEps α := (admissible_epsilon hE).1
    rw [← Ordinal.opow_one (ω : O)]
    exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1).trans_eq hE
  have hωω_lt : (ω : O) ^ (ω : O) < nextEps α := opow_lt_eps hE hω_lt
  have hmul_lt : α * (ω : O) ^ (ω : O) < nextEps α := hP.2 hα_lt hωω_lt
  have hpow_lt : (ω : O) ^ (α * (ω : O) ^ (ω : O)) < nextEps α := opow_lt_eps hE hmul_lt
  exact (firstChartBeyondPolyCycles_spec hR).2 ⟨hαA, hα_ep, hpow_lt.le.trans hμ_ge⟩

/-- **Unconditional wall containment below every epsilon `β ≤ nativeChainIndex 1`:**
for every epsilon ordinal `β ≤ nativeChainIndex 1` and every `x < β`, `lhVal x < β`. -/
theorem lhVal_lt_eps_of_le_nativeChainIndex_one {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (hβ_ep : (ω : O) ^ β = β) (hβ_le : β ≤ nativeChainIndex 1) :
    ∀ x < β, lhVal x < β := by
  intro x hx
  have hβA : β < A := hβ_le.trans_lt (nativeChainIndex_lt_A 1)
  have hβp : 0 < β := (bot_le : (0 : O) ≤ x).trans_lt hx
  have hlim : IsSuccLimit β := eps_limit hβ_ep hβp
  have hxA : x < A := hx.trans hβA
  have hH : ∀ γ < nativeChainIndex 1, (ω : O) ^ γ = γ → FirstLevelRelative γ :=
    fun γ _ hγ => firstLevelRelUpTo_of_pair (pairUpTo_all _) γ le_rfl hγ
  have hcap : ∀ γ ≤ x, (ω : O) ^ γ = γ → ∀ η, (ω : O) ^ η = muVal R γ →
      terminalCap R γ η < nextEps γ := fun γ hγx hγep η hη =>
    terminalCap_lt_next_below_chainIndex hR ((hγx.trans_lt hx).trans_le hβ_le) hγep
      (hH γ ((hγx.trans_lt hx).trans_le hβ_le) hγep) hη
  obtain ⟨M, hMβ, hM⟩ : ∃ M < β, ∀ γ ≤ x, (ω : O) ^ γ = γ →
      ∀ η, (ω : O) ^ η = muVal R γ → terminalCap R γ η < M := by
    by_cases hb : ∃ γ ≤ x, (ω : O) ^ γ = γ ∧ x < nextEps γ
    · obtain ⟨γ₀, hγ₀x, hγ₀ep, hxγ₀⟩ := hb
      obtain ⟨η₀, -, hη₀⟩ := muVal_exists_opow hR (hγ₀x.trans_lt hxA) hγ₀ep
      refine ⟨max (x + 1) (terminalCap R γ₀ η₀ + 1),
        max_lt (hlim.add_one_lt hx) (hlim.add_one_lt ?_), ?_⟩
      · exact (hcap γ₀ hγ₀x hγ₀ep η₀ hη₀.symm).trans_le
          (nextEps_le_of_lt_eps (hγ₀x.trans_lt hx) hβ_ep)
      · intro γ hγx hγep η hη
        by_cases hxb : x < nextEps γ
        · have heq : γ = γ₀ := by
            rcases lt_trichotomy γ γ₀ with h | h | h
            · exact absurd ((nextEps_le_of_lt_eps h hγ₀ep).trans hγ₀x) (not_le.2 hxb)
            · exact h
            · exact absurd ((nextEps_le_of_lt_eps h hγep).trans hγx) (not_le.2 hxγ₀)
          subst heq
          have heq' : η = η₀ :=
            (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective (hη.trans hη₀)
          subst heq'
          exact (lt_add_one _).trans_le (le_max_right _ _)
        · push Not at hxb
          exact (((hcap γ hγx hγep η hη).trans_le hxb).trans (lt_add_one x)).trans_le
            (le_max_left _ _)
    · push Not at hb
      exact ⟨x + 1, hlim.add_one_lt hx, fun γ hγx hγep η hη =>
        ((hcap γ hγx hγep η hη).trans_le (hb γ hγx hγep)).trans (lt_add_one x)⟩
  have henv := initial_terminal_caps_envelope hR hxA hM x le_rfl
  exact henv.trans (tower_lt_eps hβ_ep (hlim.add_one_lt ((eps_principal hβ_ep).1
    (opow_lt_eps hβ_ep (hlim.add_one_lt hMβ)) hx)))

/-- **Unconditional native `κ`-fixity, `Min1`, `OpenWall`, `Stops`, and `≤ coreBound`
for EVERY epsilon ordinal `β ≤ nativeChainIndex 1`.** -/
theorem native_stops_through_nativeChainIndex_one {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (hβ_ep : (ω : O) ^ β = β) (hβ_le : β ≤ nativeChainIndex 1) :
    kappaVal R β = β ∧ Min1 (R 1) β ∧ OpenWall R β ∧
      RoadmapHeight.Stops R β ∧ β ≤ coreBound := by
  have hβA : β < A := hβ_le.trans_lt (nativeChainIndex_lt_A 1)
  have hβp : 0 < β := zero_lt_one.trans (admissible_epsilon hβ_ep).1
  have hlim : IsSuccLimit β := eps_limit hβ_ep hβp
  have hkap : kappaVal R β = β :=
    (RnAnswerCoreReduction.kappaVal_eq_self_iff hR hlim hβA).2
      (lhVal_lt_eps_of_le_nativeChainIndex_one hR hβ_ep hβ_le)
  have hmin : Min1 (R 1) β := hkap ▸ (kappaVal_spec hR hβA).1
  have hopen : OpenWall R β := (min1_iff_openWall hR β).1 hmin
  have hstops : RoadmapHeight.Stops R β := stops_of_min1_of_isSuccLimit hR hlim hmin
  have hcore : β ≤ coreBound := RoadmapHeight.stops_upper hR β hstops
  exact ⟨hkap, hmin, hopen, hstops, hcore⟩

/-- Headline corollary at `α₁ = nativeChainIndex 1`. -/
theorem nativeChainIndex_one_is_native_wall {R : Rows} (hR : presents (· ≤ 2) false R) :
    let α := nativeChainIndex 1
    kappaVal R α = α ∧ Min1 (R 1) α ∧ OpenWall R α ∧
      RoadmapHeight.Stops R α ∧ α ≤ coreBound :=
  native_stops_through_nativeChainIndex_one hR (terminal_data_for_native_chain hR 0).1 le_rfl

end ThroughChainIndexOne

/-! ### 2. Exact first epsilon defect at `α₁⁺` and wall status of `chainValue 3` -/

section FirstDefectAndChainThree

/-- Strict monotonicity of `nativeChainIndex`. -/
theorem nativeChainIndex_strictMono : StrictMono nativeChainIndex := by
  refine strictMono_nat_of_lt_succ fun d => ?_
  have hcv : chainValue (d + 2) < chainValue (d + 3) :=
    HeightChainReachUpsilon.chainValue_strictMono (Nat.lt_succ_self d)
  rw [← AnswerCoreChainFixed.lhVal_nativeChainIndex d,
      ← AnswerCoreChainFixed.lhVal_nativeChainIndex (d + 1)] at hcv
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le h with heq | hlt
  · exact hcv.ne (by rw [heq])
  · exact hcv.not_gt (lhVal_strictMono hlt (nativeChainIndex_lt_A d))

/-- `α₁⁺ < A` (via `α₁ < nativeChainIndex 2 < A` with `nativeChainIndex 2` an epsilon number). -/
theorem nextEps_nativeChainIndex_one_lt_A {R : Rows} (hR : presents (· ≤ 2) false R) :
    nextEps (nativeChainIndex 1) < A := by
  have h12 : nativeChainIndex 1 < nativeChainIndex 2 := nativeChainIndex_strictMono (by decide)
  have hep2 : (ω : O) ^ nativeChainIndex 2 = nativeChainIndex 2 :=
    (terminal_data_for_native_chain hR 1).1
  exact (nextEps_le_of_lt_eps h12 hep2).trans_lt (nativeChainIndex_lt_A 2)

/-- `α₁⁺⁺ < A` (via `α₁⁺ ≤ nativeChainIndex 2 < nativeChainIndex 3 < A`). -/
theorem nextEps_nextEps_nativeChainIndex_one_lt_A {R : Rows} (hR : presents (· ≤ 2) false R) :
    nextEps (nextEps (nativeChainIndex 1)) < A := by
  have h12 : nativeChainIndex 1 < nativeChainIndex 2 := nativeChainIndex_strictMono (by decide)
  have h23 : nativeChainIndex 2 < nativeChainIndex 3 := nativeChainIndex_strictMono (by decide)
  have hep2 : (ω : O) ^ nativeChainIndex 2 = nativeChainIndex 2 :=
    (terminal_data_for_native_chain hR 1).1
  have hep3 : (ω : O) ^ nativeChainIndex 3 = nativeChainIndex 3 :=
    (terminal_data_for_native_chain hR 2).1
  have hlt3 : nextEps (nativeChainIndex 1) < nativeChainIndex 3 :=
    (nextEps_le_of_lt_eps h12 hep2).trans_lt h23
  exact (nextEps_le_of_lt_eps hlt3 hep3).trans_lt (nativeChainIndex_lt_A 3)

/-- `lhVal (nativeChainIndex 1) = chainValue 3 = α₁⁺ · (ω + 1)`. -/
theorem lhVal_nativeChainIndex_one_eq_chainValue_three {R : Rows} (hR : presents (· ≤ 2) false R) :
    lhVal (nativeChainIndex 1) = chainValue 3 ∧
      chainValue 3 = nextEps (nativeChainIndex 1) * (ω + 1) :=
  ⟨AnswerCoreChainFixed.lhVal_nativeChainIndex 1, chainValue_three hR⟩

/-- `R 1 α₁ (chainValue 3)` unconditionally (`chainValue 3` is the hard wall of `α₁`). -/
theorem rel1_nativeChainIndex_one_chainValue_three {R : Rows} (hR : presents (· ≤ 2) false R) :
    R 1 (nativeChainIndex 1) (chainValue 3) := by
  have hαA : nativeChainIndex 1 < A := nativeChainIndex_lt_A 1
  have hspec := (kappaVal_spec hR hαA).2.1
  rw [kappa_nativeChainIndex_one_fixed hR, AnswerCoreChainFixed.lhVal_nativeChainIndex 1] at hspec
  exact hspec.1

/-- `R 1 α₁ α₁⁺` unconditionally (by betweenness inside `[α₁, lhVal α₁]`). -/
theorem rel1_nativeChainIndex_one_nextEps {R : Rows} (hR : presents (· ≤ 2) false R) :
    R 1 (nativeChainIndex 1) (nextEps (nativeChainIndex 1)) := by
  have hlt1 : nativeChainIndex 1 < nextEps (nativeChainIndex 1) := lt_nextEps _
  have hlt2 : nextEps (nativeChainIndex 1) < chainValue 3 := by
    rw [chainValue_three hR]
    have hLp : 0 < nextEps (nativeChainIndex 1) :=
      zero_lt_one.trans (admissible_epsilon (nextEps_isEps _)).1
    exact lt_mul_of_one_lt_right hLp (by
      calc (1 : O) < ω := Ordinal.one_lt_omega0
        _ < ω + 1 := lt_add_one ω)
  exact RnAnFamily.rows1_between hR hlt1.le hlt2.le
    (rel1_nativeChainIndex_one_chainValue_three hR)

/-- `α₁⁺` is NOT `Min1 (R 1)`. -/
theorem not_min1_nextEps_nativeChainIndex_one {R : Rows} (hR : presents (· ≤ 2) false R) :
    ¬ Min1 (R 1) (nextEps (nativeChainIndex 1)) := fun hmin =>
  hmin (nativeChainIndex 1) (lt_nextEps _) (rel1_nativeChainIndex_one_nextEps hR)

/-- `α₁⁺` is NOT `OpenWall R`. -/
theorem not_openWall_nextEps_nativeChainIndex_one {R : Rows} (hR : presents (· ≤ 2) false R) :
    ¬ OpenWall R (nextEps (nativeChainIndex 1)) := by
  rw [← min1_iff_openWall hR]
  exact not_min1_nextEps_nativeChainIndex_one hR

/-- `α₁⁺` is NOT `RoadmapHeight.Stops R`. -/
theorem not_stops_nextEps_nativeChainIndex_one {R : Rows} (hR : presents (· ≤ 2) false R) :
    ¬ RoadmapHeight.Stops R (nextEps (nativeChainIndex 1)) := fun hS =>
  not_min1_nextEps_nativeChainIndex_one hR (min1_of_stops hR hS)

/-- Exact successor `κ` jump across the first 3-chain wall:
`kappaVal R (α₁ + 1) = chainValue 3 + 1`. -/
theorem kappaVal_nativeChainIndex_one_succ {R : Rows} (hR : presents (· ≤ 2) false R) :
    kappaVal R (nativeChainIndex 1 + 1) = chainValue 3 + 1 := by
  have h1 : nativeChainIndex 1 + 1 < A := by
    have hα_lt := lt_nextEps (nativeChainIndex 1)
    have hlim := eps_limit (nextEps_isEps (nativeChainIndex 1))
      (zero_lt_one.trans (admissible_epsilon (nextEps_isEps _)).1)
    exact (hlim.add_one_lt hα_lt).trans (nextEps_nativeChainIndex_one_lt_A hR)
  rw [kappaVal_succ hR h1, AnswerCoreChainFixed.lhVal_nativeChainIndex 1]

/-- `chainValue 3` itself fails `Min1`, `OpenWall`, and `Stops`, while `chainValue 3 + 1`
is `Min1 (R 1)` and `OpenWall R`. -/
theorem chainValue_three_wall_status {R : Rows} (hR : presents (· ≤ 2) false R) :
    ¬ Min1 (R 1) (chainValue 3) ∧ ¬ OpenWall R (chainValue 3) ∧
      ¬ RoadmapHeight.Stops R (chainValue 3) ∧
      Min1 (R 1) (chainValue 3 + 1) ∧ OpenWall R (chainValue 3 + 1) := by
  have hlt : nativeChainIndex 1 < chainValue 3 := by
    rw [chainValue_three hR]
    have hLp : 0 < nextEps (nativeChainIndex 1) :=
      zero_lt_one.trans (admissible_epsilon (nextEps_isEps _)).1
    exact (lt_nextEps _).trans (lt_mul_of_one_lt_right hLp (Ordinal.one_lt_omega0.trans (lt_add_one ω)))
  have hnotmin : ¬ Min1 (R 1) (chainValue 3) := fun h =>
    h (nativeChainIndex 1) hlt (rel1_nativeChainIndex_one_chainValue_three hR)
  have h1 : nativeChainIndex 1 + 1 < A := by
    have hlim := eps_limit (nextEps_isEps (nativeChainIndex 1))
      (zero_lt_one.trans (admissible_epsilon (nextEps_isEps _)).1)
    exact (hlim.add_one_lt (lt_nextEps _)).trans (nextEps_nativeChainIndex_one_lt_A hR)
  have hmin1 : Min1 (R 1) (chainValue 3 + 1) := by
    rw [← kappaVal_nativeChainIndex_one_succ hR]
    exact (kappaVal_spec hR h1).1
  exact ⟨hnotmin, by rwa [← min1_iff_openWall hR], fun hS => hnotmin (min1_of_stops hR hS),
    hmin1, (min1_iff_openWall hR _).1 hmin1⟩

/-- Strict chain `α₁⁺ < chainValue 3 < chainValue 3 + 1 = κ(α₁ + 1) < κ(α₁⁺)`,
showing `κ(α₁⁺) ≠ α₁⁺`. -/
theorem nextEps_lt_kappaVal_nextEps {R : Rows} (hR : presents (· ≤ 2) false R) :
    nextEps (nativeChainIndex 1) < chainValue 3 ∧
      chainValue 3 < kappaVal R (nativeChainIndex 1 + 1) ∧
      kappaVal R (nativeChainIndex 1 + 1) < kappaVal R (nextEps (nativeChainIndex 1)) := by
  have hLp : 0 < nextEps (nativeChainIndex 1) :=
    zero_lt_one.trans (admissible_epsilon (nextEps_isEps _)).1
  have hlim := eps_limit (nextEps_isEps (nativeChainIndex 1)) hLp
  have h1 : nextEps (nativeChainIndex 1) < chainValue 3 := by
    rw [chainValue_three hR]
    exact lt_mul_of_one_lt_right hLp (Ordinal.one_lt_omega0.trans (lt_add_one ω))
  have h2 : chainValue 3 < kappaVal R (nativeChainIndex 1 + 1) := by
    rw [kappaVal_nativeChainIndex_one_succ hR]
    exact lt_add_one _
  have h3 : kappaVal R (nativeChainIndex 1 + 1) < kappaVal R (nextEps (nativeChainIndex 1)) :=
    kappaVal_strictMono hR (hlim.add_one_lt (lt_nextEps _)) (nextEps_nativeChainIndex_one_lt_A hR)
  exact ⟨h1, h2, h3⟩

/-- **`α₁⁺` is the exact least epsilon ordinal that is not `Min1 (R 1)`.** -/
theorem isLeast_eps_not_min1 {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {β : O | (ω : O) ^ β = β ∧ ¬ Min1 (R 1) β} (nextEps (nativeChainIndex 1)) := by
  refine ⟨⟨nextEps_isEps _, not_min1_nextEps_nativeChainIndex_one hR⟩, ?_⟩
  rintro β ⟨hβ_ep, hβ_not⟩
  have hα_lt : nativeChainIndex 1 < β := by
    by_contra hle
    push Not at hle
    exact hβ_not (native_stops_through_nativeChainIndex_one hR hβ_ep hle).2.1
  exact nextEps_le_of_lt_eps hα_lt hβ_ep

/-- **`α₁⁺` is the exact least epsilon ordinal that is not `OpenWall R`.** -/
theorem isLeast_eps_not_openWall {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {β : O | (ω : O) ^ β = β ∧ ¬ OpenWall R β} (nextEps (nativeChainIndex 1)) := by
  refine ⟨⟨nextEps_isEps _, not_openWall_nextEps_nativeChainIndex_one hR⟩, ?_⟩
  rintro β ⟨hβ_ep, hβ_not⟩
  have hα_lt : nativeChainIndex 1 < β := by
    by_contra hle
    push Not at hle
    exact hβ_not (native_stops_through_nativeChainIndex_one hR hβ_ep hle).2.2.1
  exact nextEps_le_of_lt_eps hα_lt hβ_ep

/-- **`α₁⁺` is the exact least epsilon ordinal that is not `RoadmapHeight.Stops R`.** -/
theorem isLeast_eps_not_stops {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {β : O | (ω : O) ^ β = β ∧ ¬ RoadmapHeight.Stops R β} (nextEps (nativeChainIndex 1)) := by
  refine ⟨⟨nextEps_isEps _, not_stops_nextEps_nativeChainIndex_one hR⟩, ?_⟩
  rintro β ⟨hβ_ep, hβ_not⟩
  have hα_lt : nativeChainIndex 1 < β := by
    by_contra hle
    push Not at hle
    exact hβ_not (native_stops_through_nativeChainIndex_one hR hβ_ep hle).2.2.2.1
  exact nextEps_le_of_lt_eps hα_lt hβ_ep

/-- **`α₁⁺` is the exact least epsilon ordinal `< A` where `κ` fails to fix `β`.** -/
theorem isLeast_eps_kappa_ne_self {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {β : O | β < A ∧ (ω : O) ^ β = β ∧ kappaVal R β ≠ β}
      (nextEps (nativeChainIndex 1)) := by
  have hne : kappaVal R (nextEps (nativeChainIndex 1)) ≠ nextEps (nativeChainIndex 1) := by
    obtain ⟨h1, h2, h3⟩ := nextEps_lt_kappaVal_nextEps hR
    exact ((h1.trans h2).trans h3).ne'
  refine ⟨⟨nextEps_nativeChainIndex_one_lt_A hR, nextEps_isEps _, hne⟩, ?_⟩
  rintro β ⟨-, hβ_ep, hβ_ne⟩
  have hα_lt : nativeChainIndex 1 < β := by
    by_contra hle
    push Not at hle
    exact hβ_ne (native_stops_through_nativeChainIndex_one hR hβ_ep hle).1
  exact nextEps_le_of_lt_eps hα_lt hβ_ep

/-- **Unconditional native `Stops` strictly above `chainValue 3`:**
for every limit ordinal `λ` with `nativeChainIndex 1 < λ < A` (in particular `λ = α₁ + ω`),
`chainValue 3 < kappaVal R λ` and `kappaVal R λ` is `Min1`, `OpenWall`, `Stops`, and `≤ coreBound`. -/
theorem native_stops_at_kappa_limit_above_chain3 {R : Rows} (hR : presents (· ≤ 2) false R)
    {lam : O} (hlim : IsSuccLimit lam) (hgt : nativeChainIndex 1 < lam) (hlamA : lam < A) :
    chainValue 3 < kappaVal R lam ∧
      Min1 (R 1) (kappaVal R lam) ∧ OpenWall R (kappaVal R lam) ∧
      RoadmapHeight.Stops R (kappaVal R lam) ∧ kappaVal R lam ≤ coreBound := by
  have hsucc_lt : nativeChainIndex 1 + 1 < lam := hlim.add_one_lt hgt
  have hcv_lt : chainValue 3 < kappaVal R lam := by
    calc chainValue 3 < chainValue 3 + 1 := lt_add_one _
      _ = kappaVal R (nativeChainIndex 1 + 1) := (kappaVal_nativeChainIndex_one_succ hR).symm
      _ < kappaVal R lam := kappaVal_strictMono hR hsucc_lt hlamA
  have hmin : Min1 (R 1) (kappaVal R lam) := (kappaVal_spec hR hlamA).1
  have hopen : OpenWall R (kappaVal R lam) := (min1_iff_openWall hR _).1 hmin
  have hkap_lim : IsSuccLimit (kappaVal R lam) := by
    rw [Ordinal.isSuccLimit_iff]
    refine ⟨?_, ?_⟩
    · exact (zero_le.trans_lt hcv_lt).ne'
    · intro b hb
      rw [kappaVal_limit hR hlim hlamA] at hb
      obtain ⟨ξ, hξ⟩ := Ordinal.lt_iSup_iff.mp hb.1
      have hξ1 : ξ.1 + 1 < lam := hlim.add_one_lt ξ.2
      have hstep : kappaVal R ξ.1 < kappaVal R (ξ.1 + 1) :=
        kappaVal_strictMono hR (lt_add_one ξ.1) (hξ1.trans hlamA)
      have hsucc_le : b + 1 ≤ kappaVal R (ξ.1 + 1) :=
        Order.add_one_le_of_lt (hξ.trans hstep)
      have hξ2 : ξ.1 + 1 + 1 < lam := hlim.add_one_lt hξ1
      have hstep2 : kappaVal R (ξ.1 + 1) < kappaVal R (ξ.1 + 1 + 1) :=
        kappaVal_strictMono hR (lt_add_one _) (hξ2.trans hlamA)
      have hlt_sup : kappaVal R (ξ.1 + 1) < ⨆ η : Set.Iio lam, kappaVal R η.1 :=
        hstep2.trans_le (Ordinal.le_iSup (fun η : Set.Iio lam => kappaVal R η.1) ⟨_, hξ2⟩)
      exact hb.2 (lt_add_one b) (hsucc_le.trans_lt hlt_sup)
  have hstops : RoadmapHeight.Stops R (kappaVal R lam) :=
    stops_of_min1_of_isSuccLimit hR hkap_lim hmin
  have hcore : kappaVal R lam ≤ coreBound := RoadmapHeight.stops_upper hR _ hstops
  exact ⟨hcv_lt, hmin, hopen, hstops, hcore⟩

end FirstDefectAndChainThree

/-! ### 3. Exact post-`chainValue 3` `κ`-fixity and `Stops` characterization -/

section PostChainThreeCharacterization

/-- **Post-`chainValue 3` `Stops` propagation:**
for any epsilon ordinal `γ` with `α₁⁺ < γ < A` such that every epsilon `β` with `α₁ < β < γ`
has `muVal R β < nextEps β`, we have unconditionally
`kappaVal R γ = γ ∧ Min1 (R 1) γ ∧ OpenWall R γ ∧ RoadmapHeight.Stops R γ ∧ γ ≤ coreBound`. -/
theorem native_stops_above_chain3_of_mu_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    {γ : O} (hγA : γ < A) (hγ_ep : (ω : O) ^ γ = γ)
    (hγ_gt : nextEps (nativeChainIndex 1) < γ)
    (hmu : ∀ β, nativeChainIndex 1 < β → β < γ → (ω : O) ^ β = β → muVal R β < nextEps β) :
    kappaVal R γ = γ ∧ Min1 (R 1) γ ∧ OpenWall R γ ∧
      RoadmapHeight.Stops R γ ∧ γ ≤ coreBound := by
  have hγp : 0 < γ := zero_lt_one.trans (admissible_epsilon hγ_ep).1
  have hlim : IsSuccLimit γ := eps_limit hγ_ep hγp
  have hα₁_lt : nativeChainIndex 1 < γ := (lt_nextEps _).trans hγ_gt
  have hcv_lt : chainValue 3 < γ := by
    have hlt := chainValue_three_lt_nextEps_nextEps hR (fun β _ e =>
      firstLevelRelUpTo_of_pair (pairUpTo_all _) β le_rfl e)
    exact hlt.trans_le (nextEps_le_of_lt_eps hγ_gt hγ_ep)
  have hcap_all : ∀ β < γ, (ω : O) ^ β = β → ∀ η, (ω : O) ^ η = muVal R β →
      terminalCap R β η < max (nextEps β) (chainValue 3 + 1) := by
    intro β hβγ hβ_ep η hη
    rcases lt_trichotomy β (nativeChainIndex 1) with hlt | rfl | hgt
    · have htc := terminalCap_lt_next_below_chainIndex hR hlt hβ_ep
        (firstLevelRelUpTo_of_pair (pairUpTo_all _) β le_rfl hβ_ep) hη
      exact htc.trans_le (le_max_left _ _)
    · obtain ⟨-, hμ, htc, -, -⟩ := nativeChainIndex_one_data hR
      rw [terminalCap, hη, htc, ← chainValue_three hR]
      exact (lt_add_one _).trans_le (le_max_right _ _)
    · have hμs := hmu β hgt hβγ hβ_ep
      rw [← hη] at hμs
      have hηs : η < nextEps β := (opow_exp_lt_iff (nextEps_isEps β)).1 hμs
      have htc := terminalCap_lt_next_of_mu_lt' hR (hβγ.trans hγA) hβ_ep hη hηs
      exact htc.trans_le (le_max_left _ _)
  have hwall : ∀ x < γ, lhVal x < γ := by
    intro x hx
    have hxA : x < A := hx.trans hγA
    obtain ⟨M, hMγ, hM⟩ : ∃ M < γ, ∀ β ≤ x, (ω : O) ^ β = β →
        ∀ η, (ω : O) ^ η = muVal R β → terminalCap R β η < M := by
      by_cases hb : ∃ β ≤ x, (ω : O) ^ β = β ∧ x < nextEps β
      · obtain ⟨β₀, hβ₀x, hβ₀ep, hxβ₀⟩ := hb
        obtain ⟨η₀, -, hη₀⟩ := muVal_exists_opow hR (hβ₀x.trans_lt hxA) hβ₀ep
        have hβ₀_lt_γ : β₀ < γ := hβ₀x.trans_lt hx
        have htc₀ : terminalCap R β₀ η₀ < γ := by
          have h1 := hcap_all β₀ hβ₀_lt_γ hβ₀ep η₀ hη₀.symm
          exact h1.trans_le (max_le (nextEps_le_of_lt_eps hβ₀_lt_γ hγ_ep)
            (Order.add_one_le_of_lt hcv_lt))
        refine ⟨max (max (x + 1) (chainValue 3 + 1)) (terminalCap R β₀ η₀ + 1),
          max_lt (max_lt (hlim.add_one_lt hx) (hlim.add_one_lt hcv_lt)) (hlim.add_one_lt htc₀), ?_⟩
        intro β hβx hβep η hη
        by_cases hxb : x < nextEps β
        · have heq : β = β₀ := by
            rcases lt_trichotomy β β₀ with h | h | h
            · exact absurd ((nextEps_le_of_lt_eps h hβ₀ep).trans hβ₀x) (not_le.2 hxb)
            · exact h
            · exact absurd ((nextEps_le_of_lt_eps h hβep).trans hβx) (not_le.2 hxβ₀)
          subst heq
          have heq' : η = η₀ :=
            (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective (hη.trans hη₀)
          subst heq'
          exact (lt_add_one _).trans_le (le_max_right _ _)
        · push Not at hxb
          have h1 := hcap_all β (hβx.trans_lt hx) hβep η hη
          have hle : max (nextEps β) (chainValue 3 + 1) ≤ max (x + 1) (chainValue 3 + 1) :=
            max_le_max (hxb.trans (lt_add_one x).le) le_rfl
          exact (h1.trans_le hle).trans_le (le_max_left _ _)
      · push Not at hb
        refine ⟨max (x + 1) (chainValue 3 + 1),
          max_lt (hlim.add_one_lt hx) (hlim.add_one_lt hcv_lt), ?_⟩
        intro β hβx hβep η hη
        have h1 := hcap_all β (hβx.trans_lt hx) hβep η hη
        exact h1.trans_le (max_le_max ((hb β hβx hβep).trans (lt_add_one x).le) le_rfl)
    have henv := initial_terminal_caps_envelope hR hxA hM x le_rfl
    exact henv.trans (tower_lt_eps hγ_ep (hlim.add_one_lt ((eps_principal hγ_ep).1
      (opow_lt_eps hγ_ep (hlim.add_one_lt hMγ)) hx)))
  have hkap : kappaVal R γ = γ :=
    (RnAnswerCoreReduction.kappaVal_eq_self_iff hR hlim hγA).2 hwall
  have hmin : Min1 (R 1) γ := hkap ▸ (kappaVal_spec hR hγA).1
  have hopen : OpenWall R γ := (min1_iff_openWall hR γ).1 hmin
  have hstops : RoadmapHeight.Stops R γ := stops_of_min1_of_isSuccLimit hR hlim hmin
  have hcore : γ ≤ coreBound := RoadmapHeight.stops_upper hR γ hstops
  exact ⟨hkap, hmin, hopen, hstops, hcore⟩

/-- **Exact characterization of `κ`-fixity at `α₁⁺⁺ = nextEps (nextEps (nativeChainIndex 1))`:**
`kappaVal R α₁⁺⁺ = α₁⁺⁺ ↔ muVal R α₁⁺ < α₁⁺⁺`. -/
theorem kappaVal_nextEps_nextEps_eq_self_iff {R : Rows} (hR : presents (· ≤ 2) false R) :
    kappaVal R (nextEps (nextEps (nativeChainIndex 1))) =
      nextEps (nextEps (nativeChainIndex 1)) ↔
    muVal R (nextEps (nativeChainIndex 1)) < nextEps (nextEps (nativeChainIndex 1)) := by
  set α₁ := nativeChainIndex 1
  set L := nextEps α₁
  set L₂ := nextEps L
  have hL_ep : (ω : O) ^ L = L := nextEps_isEps α₁
  have hL₂_ep : (ω : O) ^ L₂ = L₂ := nextEps_isEps L
  have hLA : L < A := nextEps_nativeChainIndex_one_lt_A hR
  have hL₂A : L₂ < A := nextEps_nextEps_nativeChainIndex_one_lt_A hR
  have hL₂_lim : IsSuccLimit L₂ := eps_limit hL₂_ep (zero_lt_one.trans (admissible_epsilon hL₂_ep).1)
  constructor
  · intro hkap
    have hlh : lhVal L < L₂ :=
      (RnAnswerCoreReduction.kappaVal_eq_self_iff hR hL₂_lim hL₂A).1 hkap L (lt_nextEps L)
    obtain ⟨a1, ai⟩ := admissible_epsilon hL_ep
    have hμ_le : muVal R L ≤ lhVal L :=
      (le_nuVal hR hLA hL_ep _ le_rfl).trans (nuVal_mem_nuSet hR a1 hLA ai le_rfl).1.2
    exact hμ_le.trans_lt hlh
  · intro hμ_lt
    refine (native_stops_above_chain3_of_mu_lt hR hL₂A hL₂_ep (lt_nextEps L) ?_).1
    intro β hβ_gt hβ_lt hβ_ep
    have hL_le : L ≤ β := nextEps_le_of_lt_eps hβ_gt hβ_ep
    have hβ_le : β ≤ L := by
      by_contra hgt
      push Not at hgt
      exact hβ_lt.not_ge (nextEps_le_of_lt_eps hgt hβ_ep)
    have hEq : β = L := le_antisymm hβ_le hL_le
    subst hEq
    exact hμ_lt

/-- **Unconditional `α₁⁺⁺` dichotomy:**
either `muVal R α₁⁺ < α₁⁺⁺` (and `α₁⁺⁺ > chainValue 3` is a native `κ`-fixed `Min1`/`OpenWall`/`Stops`
ordinal `≤ coreBound`) or `α₁⁺⁺ ≤ muVal R α₁⁺` (and `α₁⁺⁺ ≤ lhVal α₁⁺ < coreBound`, with
`kappaVal R α₁⁺⁺ ≠ α₁⁺⁺`). -/
theorem nextEps_nextEps_stops_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R) :
    let L := nextEps (nativeChainIndex 1)
    let L₂ := nextEps L
    (muVal R L < L₂ ∧ chainValue 3 < L₂ ∧
      kappaVal R L₂ = L₂ ∧ Min1 (R 1) L₂ ∧ OpenWall R L₂ ∧
      RoadmapHeight.Stops R L₂ ∧ L₂ ≤ coreBound) ∨
    (L₂ ≤ muVal R L ∧ L₂ ≤ lhVal L ∧ lhVal L < coreBound ∧ kappaVal R L₂ ≠ L₂) := by
  intro L L₂
  rcases lt_or_ge (muVal R L) L₂ with hlt | hge
  · left
    have hcv := chainValue_three_lt_nextEps_nextEps hR (fun β _ e =>
      firstLevelRelUpTo_of_pair (pairUpTo_all _) β le_rfl e)
    have hS := native_stops_above_chain3_of_mu_lt hR
      (nextEps_nextEps_nativeChainIndex_one_lt_A hR) (nextEps_isEps L) (lt_nextEps L)
      (fun β hβ_gt hβ_lt hβ_ep => by
        have h1 : L ≤ β := nextEps_le_of_lt_eps hβ_gt hβ_ep
        have h2 : β ≤ L := by
          by_contra hg; push Not at hg
          exact hβ_lt.not_ge (nextEps_le_of_lt_eps hg hβ_ep)
        rw [le_antisymm h2 h1]; exact hlt)
    exact ⟨hlt, hcv, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2⟩
  · right
    have hLA : L < A := nextEps_nativeChainIndex_one_lt_A hR
    have hL_ep : (ω : O) ^ L = L := nextEps_isEps (nativeChainIndex 1)
    obtain ⟨a1, ai⟩ := admissible_epsilon hL_ep
    have hμ_le : muVal R L ≤ lhVal L :=
      (le_nuVal hR hLA hL_ep _ le_rfl).trans (nuVal_mem_nuSet hR a1 hLA ai le_rfl).1.2
    have hne : kappaVal R L₂ ≠ L₂ := fun hk =>
      hge.not_gt ((kappaVal_nextEps_nextEps_eq_self_iff hR).1 hk)
    exact ⟨hge, hge.trans hμ_le, lhVal_lt_coreBound hLA, hne⟩

end PostChainThreeCharacterization

/-! ### 4. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.1 1 .zero, by decide⟩
private def nOmegaPlusOne : NONote := ⟨.oadd nOne.1 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.1 1 .zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote :=
  ⟨.oadd nOmega.1 1 (.oadd nOne.1 1 (.oadd .zero 1 .zero)), by decide⟩
private def nOmegaPowOmegaPlusOne : NONote := ⟨.oadd nOmegaPlusOne.1 1 .zero, by decide⟩
private def nOmegaPowOmegaPlusOneEnd : NONote :=
  ⟨.oadd nOmegaPlusOne.1 1 (.oadd nOne.1 1 (.oadd .zero 2 .zero)), by decide⟩

/-- `endpoint (ω ^ ω) = ω ^ ω + ω + 1`. -/
theorem r1_endpoint_omega_opow_omega :
    endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by
  decide

/-- `ω ^ ω ≤₁ ω ^ ω + ω + 1`. -/
theorem r1_interval_omega_opow_omega :
    intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by
  decide

/-- `endpoint (ω ^ (ω + 1)) = ω ^ (ω + 1) + ω + 2`. -/
theorem r1_endpoint_omega_opow_omega_add_one :
    endpoint nOmegaPowOmegaPlusOne.val = nOmegaPowOmegaPlusOneEnd.val := by
  decide

/-- `ω ^ (ω + 1) ≤₁ ω ^ (ω + 1) + ω + 2`. -/
theorem r1_interval_omega_opow_omega_add_one :
    intervalCheck nOmegaPowOmegaPlusOne nOmegaPowOmegaPlusOneEnd = true := by
  decide

end R1CalculatorChecks

#print axioms firstChartBeyondPolyCycles_le_nativeChainIndex_one
#print axioms lhVal_lt_eps_of_le_nativeChainIndex_one
#print axioms native_stops_through_nativeChainIndex_one
#print axioms nativeChainIndex_one_is_native_wall
#print axioms nativeChainIndex_strictMono
#print axioms nextEps_nativeChainIndex_one_lt_A
#print axioms nextEps_nextEps_nativeChainIndex_one_lt_A
#print axioms lhVal_nativeChainIndex_one_eq_chainValue_three
#print axioms rel1_nativeChainIndex_one_chainValue_three
#print axioms rel1_nativeChainIndex_one_nextEps
#print axioms not_min1_nextEps_nativeChainIndex_one
#print axioms not_openWall_nextEps_nativeChainIndex_one
#print axioms not_stops_nextEps_nativeChainIndex_one
#print axioms kappaVal_nativeChainIndex_one_succ
#print axioms chainValue_three_wall_status
#print axioms nextEps_lt_kappaVal_nextEps
#print axioms isLeast_eps_not_min1
#print axioms isLeast_eps_not_openWall
#print axioms isLeast_eps_not_stops
#print axioms isLeast_eps_kappa_ne_self
#print axioms native_stops_at_kappa_limit_above_chain3
#print axioms native_stops_above_chain3_of_mu_lt
#print axioms kappaVal_nextEps_nextEps_eq_self_iff
#print axioms nextEps_nextEps_stops_dichotomy
#print axioms r1_endpoint_omega_opow_omega
#print axioms r1_interval_omega_opow_omega
#print axioms r1_endpoint_omega_opow_omega_add_one
#print axioms r1_interval_omega_opow_omega_add_one

end LogicUnity.CrossRepo.HeightStopsThroughChain3
