import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.HeightStopsTerminalCaps
import LogicUnity.CrossRepo.DotWilkenHeightTerminalChainRecursion
import R1Calculator

/-!
# HEIGHT (`Stops`): Exact Least Epsilon Failure of `Stops`/`κ`-Fixity at `α₁⁺`,
Cofinal Non-`TerminalCapClosed` Epsilons, Relative `Stops`, and Suprema Structure

Advances `ROADMAP.md` Queue Target 1 (`HEIGHT`, `C = W`, **Stops** priority) against unmodified
repo HEAD `d9c248f`:

1. **`Stops R` suprema closure & exact `(0, A) → (0, coreBound)` parameterization:**
   - `stops_sSup`, `stops_iSup`: `Stops R` is closed under arbitrary suprema.
   - `not_stops_in_component_gap`: no ordinal in `(kappaVal R ξ, lhVal ξ]` satisfies `Stops R`,
     `Min1 (R 1)`, or `OpenWall R`.
   - `stops_pos_lt_coreBound_iff_omega_mul`: the positive `Stops` points below `coreBound` are
     exactly `{kappaVal R (ω * η) | 0 < η ∧ η < A}` (strictly monotone, continuous, unique `η`).

2. **Exact least epsilon failure at `α₁⁺ = nextEps (nativeChainIndex 1)` (unconditional):**
   - `alpha1_eps_fixed_and_stops`: every epsilon `β ≤ nativeChainIndex 1` satisfies `β < A`,
     `kappaVal R β = β`, `TerminalCapClosed R β`, `Min1 (R 1) β`, `OpenWall R β`, `Stops R β`,
     and `β < coreBound`.
   - `not_stops_alpha1Plus`: `α₁⁺ ∈ (kappaVal R α₁, lhVal α₁]`, so `α₁⁺` fails `Stops R`,
     `OpenWall R`, `Min1 (R 1)`, `TerminalCapClosed R`, and `kappaVal R β = β`.
   - `alpha1Plus_isLeast_not_stops_eps`, `alpha1Plus_isLeast_not_openWall_eps`,
     `alpha1Plus_isLeast_not_min1_eps`, `alpha1Plus_isLeast_not_kappaFixed_eps`,
     `alpha1Plus_isLeast_not_terminalCapClosed_eps`: `α₁⁺` is unconditionally the exact least
     epsilon ordinal where each of the five properties fails.

3. **Cofinal-in-`A` non-`κ`-fixed / non-`TerminalCapClosed` epsilon family (unconditional):**
   - For every `n : ℕ`, `E_n := nextEps (nativeChainIndex (n + 1))` satisfies `E_n < A`,
     `⨆ n, E_n = A`, `E_n < E_n * (ω + 1) ≤ lhVal (nativeChainIndex (n + 1)) < kappaVal R E_n`,
     and `¬ TerminalCapClosed R E_n`.
   - Conditionally, whenever `kappaVal R (nativeChainIndex (n + 1)) < E_n` (e.g. when
     `nativeChainIndex (n + 1)` is `κ`-fixed), `¬ Stops R E_n`, `¬ OpenWall R E_n`, and
     `¬ Min1 (R 1) E_n`.

4. **Relative `Stops` (`RelStops ρ`) and pure-vs-relative separation at `α₁⁺` (unconditional):**
   - `relStops_nextEps`: for every additively indecomposable `ρ` and `NextEps ρ l`, `RelStops ρ l`.
   - `relStops_relKappa_limit_below_nextEps` & `not_relStops_in_component_gap_below_nextEps`:
     limit relative `κ` values below `l` satisfy `RelStops ρ`, while component gaps
     `(relKappa ρ ξ, relLh ρ (relKappa ρ ξ)]` fail `RelStops ρ`.
   - `not_relStops_firstPair_gap`: for every epsilon `α`, every `L ∈ (nextEps α, nextEps α * (ω + 1)]`
     fails `RelStops α L`.
   - `pure_vs_relative_stops_separation_alpha1Plus`: `RelStops α₁ α₁⁺ ∧ ¬ Stops R α₁⁺`, showing
     that `liftChart` does not preserve `Stops` at `α₁⁺`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightStopsEpsilonBoundary

open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A rel1 rel2 rel1_le rel2_le_rel1 rel1_laws
  admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight (nativeChainIndex nativeChainIndex_lt_A
  iSup_nativeChainIndex iSup_nativeChainRoots terminal_data_for_native_chain expand_root
  lowerChart liftChart chart_strictMono RelativeChainTop relRoot relRoot_reaches relRoot_le
  relRoot_minimal)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy (min1_iff_openWall stops_of_min1_of_isSuccLimit
  stops_iff_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (TerminalCapClosed nextEps
  lhVal_closed_iff_terminalCapClosed kappaVal_eq_self_iff_terminalCapClosed
  stops_and_walls_of_terminalCapClosed_le)
open LogicUnity.CrossRepo.NativeMuFirstLevel (nextEps_spec nativeChainIndex_one_isLeast_mu
  kappa_nativeChainIndex_one_fixed nativeChainIndex_one_data chainValue_three
  firstRelativePair_eps rail_firstEps firstEpsOver_nextEps)
open LogicUnity.CrossRepo.RelativeBelowEpsilon (NextEps nextEps_le eps_isSuccLimit
  has_below_nextEps relLh_lt_nextEps relKappa_nextEps min1_short_below_nextEps
  component_lt_nextEps)
open LogicUnity.CrossRepo.RelativeBelowEpsilonCaps (addIndec_of_eps
  kappa_fixed_of_charts_below_nextEps)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence (relKappa relLh relLh_spec relKappa_limit
  relKappa_succ relKappa_min1 relKappa_le_relLh relKappa_strictMono relKappa_eq_of_isKappaIndex
  exists_isKappaIndex_of_min1)
open LogicUnity.CrossRepo.RnCarlson2016Part1Sec2 (AddIndec)
open LogicUnity.CrossRepo.RnCarlsonRecurrence (isSuccLimit_omega0_opow omega_lt_canonicalAnswer_two)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal nuVal nuVal_mem_nuSet
  nuVal_le_lh2_le_lhVal)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue chainCanon)
open LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure (canonicalAnswer_two_mul_lt)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh BoundedReach laws)
open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal kappaVal_spec kappaVal_zero kappaVal_succ
  kappaVal_limit kappaVal_strictMono kappaVal_lt_coreBound le_kappaVal lhVal
  lhVal_valueIndex lhVal_strictMono lhVal_lt_kappaVal_of_lt
  isLeast_min1_gt_of_isLh)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops stops_upper)

/-! ### 1. `Stops R` suprema closure, component gaps, and exact `(0, A)` parameterization -/

/-- `Stops R` is closed under arbitrary bounded suprema of sets of ordinals. -/
theorem stops_sSup {R : Rows} {S : Set O} (hBdd : BddAbove S) (hS : ∀ L ∈ S, Stops R L) :
    Stops R (sSup S) := by
  intro x hx
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, csSup_empty] at hx
    exact (not_lt_of_ge (bot_le : (0 : O) ≤ x)) hx
  obtain ⟨L, hLS, hxL⟩ := exists_lt_of_lt_csSup hne hx
  obtain ⟨y, hxy, hyL, hnr⟩ := hS L hLS x hxL
  exact ⟨y, hxy, hyL.trans_le (le_csSup hBdd hLS), hnr⟩

/-- `Stops R` is closed under arbitrary indexed suprema. -/
theorem stops_iSup {R : Rows} {ι : Type*} [Small.{0} ι] {f : ι → O}
    (hf : ∀ i, Stops R (f i)) :
    Stops R (⨆ i, f i) := by
  intro x hx
  obtain ⟨i, hxi⟩ := Ordinal.lt_iSup_iff.1 hx
  obtain ⟨y, hxy, hyi, hnr⟩ := hf i x hxi
  exact ⟨y, hxy, hyi.trans_le (Ordinal.le_iSup f i), hnr⟩

/-- Convexity exclusion: no ordinal strictly inside a component `(kappaVal R ξ, lhVal ξ]`
satisfies `Min1 (R 1)`, `OpenWall R`, or `Stops R`. -/
theorem not_stops_in_component_gap {R : Rows} (hR : presents (· ≤ 2) false R)
    {ξ L : O} (hξ : ξ < A) (hlo : kappaVal R ξ < L) (hhi : L ≤ lhVal ξ) :
    ¬ Min1 (R 1) L ∧ ¬ OpenWall R L ∧ ¬ Stops R L := by
  have h1LH : R 1 (kappaVal R ξ) (lhVal ξ) := (kappaVal_spec hR hξ).2.1.1
  have h1KL : R 1 (kappaVal R ξ) L :=
    (laws hR).between h1LH hlo.le hhi
  have hnotMin : ¬ Min1 (R 1) L := fun hM => hM _ hlo h1KL
  have hnotOpen : ¬ OpenWall R L := fun hO => hnotMin ((min1_iff_openWall hR L).2 hO)
  have hnotStops : ¬ Stops R L := by
    intro hS
    obtain ⟨y, hky, hyL, hnr⟩ := hS (kappaVal R ξ) hlo
    exact hnr ((laws hR).between h1LH hky.le (hyL.le.trans hhi))
  exact ⟨hnotMin, hnotOpen, hnotStops⟩

/-- For every `0 < η < A`, `kappaVal R (ω * η)` is a limit `< coreBound` satisfying
`Min1 (R 1)`, `OpenWall R`, and `Stops R`. -/
theorem stops_of_omega_mul {R : Rows} (hR : presents (· ≤ 2) false R)
    {η : O} (hpos : 0 < η) (hη : η < A) :
    let L := kappaVal R (ω * η)
    Order.IsSuccLimit L ∧ L < coreBound ∧ Min1 (R 1) L ∧ OpenWall R L ∧ Stops R L := by
  have hA : ω * η < A := canonicalAnswer_two_mul_lt omega_lt_canonicalAnswer_two hη
  have hlim_idx : Order.IsSuccLimit (ω * η) :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hpos
  have hlim_L : Order.IsSuccLimit (kappaVal R (ω * η)) := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit (kappaVal R (ω * η)) with h0 | ⟨x, hx⟩ | hlim
    · exfalso
      have hposK : kappaVal R 0 < kappaVal R (ω * η) :=
        kappaVal_strictMono hR hlim_idx.bot_lt hA
      rw [h0] at hposK
      exact (not_lt_of_ge (bot_le : (0 : O) ≤ kappaVal R 0)) hposK
    · exfalso
      have hxlt : x < kappaVal R (ω * η) := hx.symm ▸ Order.lt_succ x
      rw [kappaVal_limit hR hlim_idx hA] at hxlt
      obtain ⟨⟨β, hβ⟩, hxβ⟩ := Ordinal.lt_iSup_iff.1 hxlt
      have hβ1 : β + 1 < ω * η := hlim_idx.add_one_lt hβ
      have hle1 : Order.succ x ≤ kappaVal R β := Order.succ_le_of_lt hxβ
      have hlt2 : kappaVal R β < kappaVal R (β + 1) :=
        kappaVal_strictMono hR (lt_add_one β) (hβ1.trans hA)
      have hle3 : kappaVal R (β + 1) ≤ kappaVal R (ω * η) := by
        rw [kappaVal_limit hR hlim_idx hA]
        exact Ordinal.le_iSup (fun γ : Set.Iio (ω * η) => kappaVal R γ.1) ⟨β + 1, hβ1⟩
      exact (hx.symm ▸ (hle1.trans_lt (hlt2.trans_le hle3))).false
    · exact hlim
  have hmin : Min1 (R 1) (kappaVal R (ω * η)) := (kappaVal_spec hR hA).1
  have hopen : OpenWall R (kappaVal R (ω * η)) := (min1_iff_openWall hR _).1 hmin
  have hstops : Stops R (kappaVal R (ω * η)) := stops_of_min1_of_isSuccLimit hR hlim_L hmin
  exact ⟨hlim_L, kappaVal_lt_coreBound hR hA, hmin, hopen, hstops⟩

/-- Helper: every `L < coreBound` with `Min1 (R 1) L` is `kappaVal R ξ` for some `ξ < A`. -/
private theorem exists_kappaVal_eq_of_min1_lt_coreBound {R : Rows}
    (hR : presents (· ≤ 2) false R) {L : O} (hL : L < coreBound) (hM : Min1 (R 1) L) :
    ∃ ξ < A, kappaVal R ξ = L := by
  let S := {ξ : O | ξ < A ∧ L ≤ kappaVal R ξ}
  have hne : S.Nonempty := by
    rw [← iSup_nativeChainRoots hR] at hL
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hL
    exact ⟨nativeChainIndex n, nativeChainIndex_lt_A n, hn.le⟩
  let ξ := sInf S
  have hξmem : ξ ∈ S := csInf_mem hne
  refine ⟨ξ, hξmem.1, le_antisymm ?_ hξmem.2⟩
  by_contra! hlt
  rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with h0 | ⟨η, hη⟩ | hlim
  · rw [h0, kappaVal_zero hR] at hlt
    exact (not_lt_of_ge (bot_le : (0 : O) ≤ L)) hlt
  · have hηlt : η < ξ := hη ▸ Order.lt_succ η
    have hηA : η < A := hηlt.trans hξmem.1
    have hKη_lt : kappaVal R η < L := by
      by_contra! hge
      exact hηlt.not_ge (csInf_le' (s := S) ⟨hηA, hge⟩)
    have hKsucc : kappaVal R ξ = lhVal η + 1 := by
      rw [← hη, Order.succ_eq_add_one]
      exact kappaVal_succ hR (Order.succ_eq_add_one η ▸ hη.symm ▸ hξmem.1)
    have hleast := isLeast_min1_gt_of_isLh (laws hR) (kappaVal_spec hR hηA).1
      (kappaVal_spec hR hηA).2.1
    have hle : lhVal η + 1 ≤ L := hleast.2 ⟨hM, hKη_lt⟩
    exact hlt.not_ge (hKsucc ▸ hle)
  · rw [kappaVal_limit hR hlim hξmem.1] at hlt
    obtain ⟨⟨η, hηξ⟩, hLη⟩ := Ordinal.lt_iSup_iff.1 hlt
    exact hηξ.not_ge (csInf_le' (s := S) ⟨hηξ.trans hξmem.1, hLη.le⟩)

/-- Helper: every limit ordinal is divisible by `ω`. -/
private theorem omega0_dvd_of_isSuccLimit {ξ : O} (hlim : Order.IsSuccLimit ξ) :
    ∃ η : O, 0 < η ∧ ξ = ω * η := by
  have hdiv := Ordinal.div_add_mod ξ ω
  have hrem_lt : ξ % ω < ω := Ordinal.mod_lt ξ Ordinal.omega0_pos.ne'
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hrem_lt
  cases k with
  | zero =>
    have hrem0 : ξ % ω = 0 := by simpa using hk
    rw [hrem0, add_zero] at hdiv
    have hpos : 0 < ξ / ω := by
      rcases eq_zero_or_pos (ξ / ω) with hz | hp
      · rw [hz, mul_zero] at hdiv; exact (hlim.bot_lt.ne hdiv).elim
      · exact hp
    exact ⟨ξ / ω, hpos, hdiv.symm⟩
  | succ m =>
    exfalso
    have heq : ξ = Order.succ (ω * (ξ / ω) + (m : O)) := by
      rw [Order.succ_eq_add_one, add_assoc, ← Nat.cast_succ, ← hk, hdiv]
    exact (Order.not_isSuccLimit_succ _) (heq ▸ hlim)

/-- **Exact `(0, A)` parameterization of positive `Stops` points below `coreBound`:**
for every `0 < L < coreBound`, `Stops R L ↔ ∃! η, 0 < η ∧ η < A ∧ kappaVal R (ω * η) = L`. -/
theorem stops_pos_lt_coreBound_iff_omega_mul {R : Rows} (hR : presents (· ≤ 2) false R)
    {L : O} (hpos : 0 < L) (hL : L < coreBound) :
    Stops R L ↔ ∃! η : O, 0 < η ∧ η < A ∧ kappaVal R (ω * η) = L := by
  constructor
  · intro hS
    have hlimL : Order.IsSuccLimit L := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit L with rfl | ⟨x, rfl⟩ | hlim
      · exact (lt_irrefl 0 hpos).elim
      · exfalso
        obtain ⟨y, hxy, hy, _⟩ := hS x (Order.lt_succ x)
        exact (Order.succ_le_of_lt hxy).not_gt hy
      · exact hlim
    have hM : Min1 (R 1) L := (stops_iff_min1_of_isSuccLimit hR hlimL).1 hS
    obtain ⟨ξ, hξA, hKξ⟩ := exists_kappaVal_eq_of_min1_lt_coreBound hR hL hM
    have hlimξ : Order.IsSuccLimit ξ := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with rfl | ⟨η, rfl⟩ | hlim
      · rw [kappaVal_zero hR] at hKξ; exact (hpos.ne hKξ).elim
      · exfalso
        have hsucc : kappaVal R (Order.succ η) = lhVal η + 1 := by
          rw [Order.succ_eq_add_one]
          exact kappaVal_succ hR (Order.succ_eq_add_one η ▸ hξA)
        rw [hsucc, ← Order.succ_eq_add_one] at hKξ
        exact (Order.not_isSuccLimit_succ (lhVal η)) (hKξ ▸ hlimL)
      · exact hlim
    obtain ⟨η, hηpos, hηeq⟩ := omega0_dvd_of_isSuccLimit hlimξ
    have hηA : η < A := by
      have hle : η ≤ ω * η := by
        simpa only [one_mul] using mul_le_mul_left (Order.one_le_iff_pos.2 Ordinal.omega0_pos) η
      exact hle.trans_lt (hηeq ▸ hξA)
    refine ⟨η, ⟨hηpos, hηA, hηeq ▸ hKξ⟩, ?_⟩
    rintro η' ⟨_, hη'A, hKη'⟩
    have hA1 : ω * η < A := hηeq ▸ hξA
    have hA2 : ω * η' < A := canonicalAnswer_two_mul_lt omega_lt_canonicalAnswer_two hη'A
    have heq_mul : ω * η' = ω * η := by
      rcases lt_trichotomy (ω * η') (ω * η) with hlt | heq | hgt
      · exfalso
        exact (kappaVal_strictMono hR hlt hA1).ne (hKη'.trans (hηeq ▸ hKξ).symm)
      · exact heq
      · exfalso
        exact (kappaVal_strictMono hR hgt hA2).ne ((hηeq ▸ hKξ).trans hKη'.symm)
    rcases lt_trichotomy η' η with hlt | heq | hgt
    · exact (((mul_lt_mul_iff_right₀ Ordinal.omega0_pos).2 hlt).ne heq_mul).elim
    · exact heq
    · exact (((mul_lt_mul_iff_right₀ Ordinal.omega0_pos).2 hgt).ne' heq_mul).elim
  · rintro ⟨η, ⟨hηpos, hηA, rfl⟩, _⟩
    exact (stops_of_omega_mul hR hηpos hηA).2.2.2.2

/-! ### 2. Exact least epsilon failure of `Stops`, `OpenWall`, `Min1`, `TerminalCapClosed`, and `κ`-fixity at `α₁⁺` -/

/-- Every epsilon ordinal `β ≤ nativeChainIndex 1` satisfies `β < A`, `kappaVal R β = β`,
`TerminalCapClosed R β`, `Min1 (R 1) β`, `OpenWall R β`, `Stops R β`, and `β < coreBound`. -/
theorem alpha1_eps_fixed_and_stops {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (ep : (ω : O) ^ β = β) (hβ : β ≤ nativeChainIndex 1) :
    β < A ∧ kappaVal R β = β ∧ TerminalCapClosed R β ∧
      Min1 (R 1) β ∧ OpenWall R β ∧ Stops R β ∧ β < coreBound := by
  have hL := nativeChainIndex_one_isLeast_mu hR
  have hβA : β < A := hβ.trans_lt hL.1.1
  have hkap : kappaVal R β = β := by
    apply kappa_fixed_of_charts_below_nextEps hR hβA ep
    intro γ hγβ hγep l hl
    have hγA : γ < A := hγβ.trans hβA
    have hγlt : γ < nativeChainIndex 1 := hγβ.trans_le hβ
    have hl_eq : l = nextEps γ :=
      RelativeBelowEpsilon.nextEps_unique hl (nextEps_spec γ)
    rw [hl_eq]
    by_contra! hge
    exact hγlt.not_ge (hL.2 ⟨hγA, hγep, hge⟩)
  have hTC : TerminalCapClosed R β :=
    (kappaVal_eq_self_iff_terminalCapClosed hR hβA ep).1 hkap
  have hmin : Min1 (R 1) β := hkap ▸ (kappaVal_spec hR hβA).1
  have hopen : OpenWall R β := (min1_iff_openWall hR β).1 hmin
  have hlim : Order.IsSuccLimit β := eps_isSuccLimit ep
  have hstops : Stops R β := stops_of_min1_of_isSuccLimit hR hlim hmin
  have hcore : β < coreBound := hkap ▸ kappaVal_lt_coreBound hR hβA
  exact ⟨hβA, hkap, hTC, hmin, hopen, hstops, hcore⟩

/-- Helper: `nextEps x < A` for every `x < A`. -/
private theorem nextEps_lt_A_of_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    {x : O} (hx : x < A) : nextEps x < A := by
  rw [← iSup_nativeChainIndex] at hx
  obtain ⟨n, hxn⟩ := Ordinal.lt_iSup_iff.1 hx
  have hlt1 : x < nativeChainIndex (n + 1) := by
    have hinc : nativeChainIndex n < nativeChainIndex (n + 1) := by
      apply (RnCanonicalValueLimit.valueIndex_lt_iff _ _).2
      exact HeightChainReachUpsilon.chainValue_lt_succ n
    exact hxn.trans hinc
  have hep : (ω : O) ^ (nativeChainIndex (n + 1)) = nativeChainIndex (n + 1) :=
    (terminal_data_for_native_chain hR n).1
  exact (nextEps_le (nextEps_spec x) hlt1 hep).trans_lt (nativeChainIndex_lt_A (n + 1))

/-- At `α₁⁺ = nextEps (nativeChainIndex 1)`, `α₁⁺` lies strictly inside the component
`(kappaVal R α₁, lhVal α₁]`, so it fails `Min1 (R 1)`, `OpenWall R`, `Stops R`,
`TerminalCapClosed R`, and `kappaVal R β = β`. -/
theorem not_stops_alpha1Plus {R : Rows} (hR : presents (· ≤ 2) false R) :
    let α₁ := nativeChainIndex 1
    let L := nextEps α₁
    L < A ∧ α₁ < L ∧ L < lhVal α₁ ∧ lhVal α₁ < kappaVal R L ∧
      ¬ Min1 (R 1) L ∧ ¬ OpenWall R L ∧ ¬ Stops R L ∧
      ¬ TerminalCapClosed R L ∧ kappaVal R L ≠ L := by
  let α₁ := nativeChainIndex 1
  let L := nextEps α₁
  have hα₁A : α₁ < A := nativeChainIndex_lt_A 1
  have hLA : L < A := nextEps_lt_A_of_lt hR hα₁A
  have hspec := nextEps_spec α₁
  have hα₁L : α₁ < L := hspec.1
  have hLep : (ω : O) ^ L = L := hspec.2.1
  have hLpos : 0 < L := zero_lt_one.trans (admissible_epsilon hLep).1
  obtain ⟨hkap, _, _, _, hLh⟩ := nativeChainIndex_one_data hR
  have hL_lt_Lh : L < lhVal α₁ := by
    rw [hLh]
    have h1 : L < L * (ω + 1) := by
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ hLpos).2
        (Ordinal.one_lt_omega0.trans (lt_add_one ω))
    exact h1.trans_le le_add_self
  have hLh_lt_K : lhVal α₁ < kappaVal R L := lhVal_lt_kappaVal_of_lt hR hα₁L hLA
  have hgap := not_stops_in_component_gap hR hα₁A (hkap.symm ▸ hα₁L) hL_lt_Lh.le
  have hkne : kappaVal R L ≠ L := (hL_lt_Lh.trans hLh_lt_K).ne'
  have hnotTC : ¬ TerminalCapClosed R L := fun hTC =>
    hkne ((kappaVal_eq_self_iff_terminalCapClosed hR hLA hLep).2 hTC)
  exact ⟨hLA, hα₁L, hL_lt_Lh, hLh_lt_K, hgap.1, hgap.2.1, hgap.2.2, hnotTC, hkne⟩

/-- Every epsilon ordinal strictly below `nextEps (nativeChainIndex 1)` is `≤ nativeChainIndex 1`. -/
private theorem eps_le_alpha1_of_lt_alpha1Plus {β : O} (ep : (ω : O) ^ β = β)
    (hβ : β < nextEps (nativeChainIndex 1)) : β ≤ nativeChainIndex 1 := by
  by_contra! hgt
  exact (nextEps_spec (nativeChainIndex 1)).2.2 β hgt hβ ep

/-- **Unconditional exact least epsilon failure of `Stops R`:**
`nextEps (nativeChainIndex 1)` is the least epsilon ordinal failing `Stops R`. -/
theorem alpha1Plus_isLeast_not_stops_eps {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {β : O | (ω : O) ^ β = β ∧ ¬ Stops R β} (nextEps (nativeChainIndex 1)) := by
  refine ⟨⟨(nextEps_spec _).2.1, (not_stops_alpha1Plus hR).2.2.2.2.2.2.1⟩, ?_⟩
  rintro β ⟨ep, hns⟩
  by_contra! hlt
  exact hns (alpha1_eps_fixed_and_stops hR ep (eps_le_alpha1_of_lt_alpha1Plus ep hlt)).2.2.2.2.2.1

/-- **Unconditional exact least epsilon failure of `OpenWall R`:**
`nextEps (nativeChainIndex 1)` is the least epsilon ordinal failing `OpenWall R`. -/
theorem alpha1Plus_isLeast_not_openWall_eps {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {β : O | (ω : O) ^ β = β ∧ ¬ OpenWall R β} (nextEps (nativeChainIndex 1)) := by
  refine ⟨⟨(nextEps_spec _).2.1, (not_stops_alpha1Plus hR).2.2.2.2.2.1⟩, ?_⟩
  rintro β ⟨ep, hno⟩
  by_contra! hlt
  exact hno (alpha1_eps_fixed_and_stops hR ep (eps_le_alpha1_of_lt_alpha1Plus ep hlt)).2.2.2.2.1

/-- **Unconditional exact least epsilon failure of `Min1 (R 1)`:**
`nextEps (nativeChainIndex 1)` is the least epsilon ordinal failing `Min1 (R 1)`. -/
theorem alpha1Plus_isLeast_not_min1_eps {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {β : O | (ω : O) ^ β = β ∧ ¬ Min1 (R 1) β} (nextEps (nativeChainIndex 1)) := by
  refine ⟨⟨(nextEps_spec _).2.1, (not_stops_alpha1Plus hR).2.2.2.2.1⟩, ?_⟩
  rintro β ⟨ep, hnm⟩
  by_contra! hlt
  exact hnm (alpha1_eps_fixed_and_stops hR ep (eps_le_alpha1_of_lt_alpha1Plus ep hlt)).2.2.2.1

/-- **Unconditional exact least epsilon failure of `kappaVal R β = β`:**
`nextEps (nativeChainIndex 1)` is the least epsilon ordinal `< A` with `kappaVal R β ≠ β`. -/
theorem alpha1Plus_isLeast_not_kappaFixed_eps {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {β : O | β < A ∧ (ω : O) ^ β = β ∧ kappaVal R β ≠ β}
      (nextEps (nativeChainIndex 1)) := by
  have h := not_stops_alpha1Plus hR
  refine ⟨⟨h.1, (nextEps_spec _).2.1, h.2.2.2.2.2.2.2.2⟩, ?_⟩
  rintro β ⟨_, ep, hne⟩
  by_contra! hlt
  exact hne (alpha1_eps_fixed_and_stops hR ep (eps_le_alpha1_of_lt_alpha1Plus ep hlt)).2.1

/-- **Unconditional exact least epsilon failure of `TerminalCapClosed R`:**
`nextEps (nativeChainIndex 1)` is the least epsilon ordinal `≤ A` failing `TerminalCapClosed R`. -/
theorem alpha1Plus_isLeast_not_terminalCapClosed_eps {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {β : O | β ≤ A ∧ (ω : O) ^ β = β ∧ ¬ TerminalCapClosed R β}
      (nextEps (nativeChainIndex 1)) := by
  have h := not_stops_alpha1Plus hR
  refine ⟨⟨h.1.le, (nextEps_spec _).2.1, h.2.2.2.2.2.2.2.1⟩, ?_⟩
  rintro β ⟨_, ep, hntc⟩
  by_contra! hlt
  exact hntc (alpha1_eps_fixed_and_stops hR ep (eps_le_alpha1_of_lt_alpha1Plus ep hlt)).2.2.1

/-! ### 3. Cofinal-in-`A` non-`κ`-fixed and non-`TerminalCapClosed` epsilon family -/

/-- For every `n : ℕ`, `nextEps (nativeChainIndex (n + 1)) * (ω + 1) ≤ lhVal (nativeChainIndex (n + 1))`. -/
theorem nextEps_mul_omega_add_one_le_lhVal_nativeChainIndex_succ {R : Rows}
    (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let α := nativeChainIndex (n + 1)
    let E := nextEps α
    E < E * (ω + 1) ∧ E * (ω + 1) ≤ lhVal α := by
  let α := nativeChainIndex (n + 1)
  let E := nextEps α
  have hαA : α < A := nativeChainIndex_lt_A (n + 1)
  obtain ⟨ep, lh, ⟨f, hfS, hfE, hfLast⟩⟩ := terminal_data_for_native_chain hR n
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have hEspec := nextEps_spec α
  have hEep : (ω : O) ^ E = E := hEspec.2.1
  have hEpos : 0 < E := zero_lt_one.trans (admissible_epsilon hEep).1
  have hE_lt : E < E * (ω + 1) := by
    simpa only [mul_one] using (mul_lt_mul_iff_right₀ hEpos).2
      (Ordinal.one_lt_omega0.trans (lt_add_one ω))
  -- `f 0 < f 1` is a proper `rel2 α` pair with `f 1 ≤ lowerChart R α v (lhVal α)`
  have h01 : (⟨0, by omega⟩ : Fin (n + 2)) < ⟨1, by omega⟩ := by
    change (0 : ℕ) < 1; decide
  have hf01_lt : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hfS h01
  have hf01_r2 : rel2 α (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := hfE _ _ h01.le
  have hfp := firstRelativePair_eps ep
  have hEω1_le_f1 : E * (ω + 1) ≤ f ⟨1, by omega⟩ :=
    hfp.first_pair _ _ hf01_lt hf01_r2
  have hf1_le_last : f ⟨1, by omega⟩ ≤ lowerChart R α (nuVal R α (muVal R α)) (lhVal α) := by
    rw [← hfLast]
    exact hfS.monotone (Fin.mk_le_mk.2 (by omega))
  -- `lowerChart ≤ liftChart (lowerChart) = lhVal α`
  let v := nuVal R α (muVal R α)
  have hV := nuVal_mem_nuSet hR a1 hαA ai (show muVal R α ≤ muVal R α from le_rfl)
  have hD : kappaVal R α ∣ lhVal α :=
    lh ▸ (nuVal_le_lh2_le_lhVal hR a1 hαA ai (show muVal R α ≤ muVal R α from le_rfl)).2.2
  have hchart : liftChart R α v (lowerChart R α v (lhVal α)) = lhVal α :=
    (expand_root hR hαA ep hV.2.1 hV.1.2 hD id).1
  have hle_lift : ∀ x : O, x ≤ liftChart R α v x :=
    (chart_strictMono (v := v) hR hαA ep).id_le
  have hT_le_lh : lowerChart R α v (lhVal α) ≤ lhVal α :=
    (hle_lift _).trans_eq hchart
  exact ⟨hE_lt, hEω1_le_f1.trans (hf1_le_last.trans hT_le_lh)⟩

/-- **Cofinal-in-`A` non-`κ`-fixed and non-`TerminalCapClosed` epsilon family (unconditional):**
for every `n : ℕ`, `E_n := nextEps (nativeChainIndex (n + 1))` satisfies `E_n < A`,
`E_n < lhVal (nativeChainIndex (n + 1)) < kappaVal R E_n`, `kappaVal R E_n ≠ E_n`,
and `¬ TerminalCapClosed R E_n`, and `⨆ n, E_n = A`. -/
theorem nextEps_nativeChainIndex_cofinal_non_fixed {R : Rows} (hR : presents (· ≤ 2) false R) :
    (∀ n : ℕ,
      let E := nextEps (nativeChainIndex (n + 1))
      E < A ∧ (ω : O) ^ E = E ∧
        E < lhVal (nativeChainIndex (n + 1)) ∧
        lhVal (nativeChainIndex (n + 1)) < kappaVal R E ∧
        kappaVal R E ≠ E ∧ ¬ TerminalCapClosed R E) ∧
    (⨆ n : ℕ, nextEps (nativeChainIndex (n + 1))) = A := by
  constructor
  · intro n
    let α := nativeChainIndex (n + 1)
    let E := nextEps α
    have hαA : α < A := nativeChainIndex_lt_A (n + 1)
    have hEA : E < A := nextEps_lt_A_of_lt hR hαA
    have hEspec := nextEps_spec α
    obtain ⟨hElt, hEle⟩ := nextEps_mul_omega_add_one_le_lhVal_nativeChainIndex_succ hR n
    have hE_lt_lh : E < lhVal α := hElt.trans_le hEle
    have hlh_lt_K : lhVal α < kappaVal R E := lhVal_lt_kappaVal_of_lt hR hEspec.1 hEA
    have hne : kappaVal R E ≠ E := (hE_lt_lh.trans hlh_lt_K).ne'
    have hnotTC : ¬ TerminalCapClosed R E := fun hTC =>
      hne ((kappaVal_eq_self_iff_terminalCapClosed hR hEA hEspec.2.1).2 hTC)
    exact ⟨hEA, hEspec.2.1, hE_lt_lh, hlh_lt_K, hne, hnotTC⟩
  · apply le_antisymm
    · exact Ordinal.iSup_le fun n => (nextEps_lt_A_of_lt hR (nativeChainIndex_lt_A (n + 1))).le
    · rw [← iSup_nativeChainIndex]
      refine Ordinal.iSup_le fun n => ?_
      have hinc : nativeChainIndex n < nativeChainIndex (n + 1) := by
        apply (RnCanonicalValueLimit.valueIndex_lt_iff _ _).2
        exact HeightChainReachUpsilon.chainValue_lt_succ n
      have hlt : nativeChainIndex n < nextEps (nativeChainIndex (n + 1)) :=
        hinc.trans (nextEps_spec (nativeChainIndex (n + 1))).1
      exact hlt.le.trans (Ordinal.le_iSup (fun k : ℕ => nextEps (nativeChainIndex (k + 1))) n)

/-- **Conditional non-`Stops` at `nextEps (nativeChainIndex (n + 1))`:**
whenever `kappaVal R (nativeChainIndex (n + 1)) < nextEps (nativeChainIndex (n + 1))`
(in particular whenever `nativeChainIndex (n + 1)` is `κ`-fixed), `nextEps (nativeChainIndex (n + 1))`
lies in the component gap and fails `Min1 (R 1)`, `OpenWall R`, and `Stops R`. -/
theorem not_stops_nextEps_nativeChainIndex_of_kappaVal_lt {R : Rows}
    (hR : presents (· ≤ 2) false R) (n : ℕ)
    (hkap : kappaVal R (nativeChainIndex (n + 1)) < nextEps (nativeChainIndex (n + 1))) :
    let E := nextEps (nativeChainIndex (n + 1))
    ¬ Min1 (R 1) E ∧ ¬ OpenWall R E ∧ ¬ Stops R E := by
  obtain ⟨hElt, hEle⟩ := nextEps_mul_omega_add_one_le_lhVal_nativeChainIndex_succ hR n
  exact not_stops_in_component_gap hR (nativeChainIndex_lt_A (n + 1)) hkap (hElt.trans_le hEle).le

/-! ### 4. Relative `Stops` (`RelStops ρ`) through `nextEps ρ * (ω + 1)` and pure-vs-relative separation -/

/-- Relative `Stops` predicate for the first relative row `rel1 ρ`:
every `x < L` has a strictly larger `y < L` with `¬ rel1 ρ x y`. -/
def RelStops (ρ L : O) : Prop :=
  ∀ x < L, ∃ y, x < y ∧ y < L ∧ ¬ rel1 ρ x y

/-- `RelStops ρ` is closed under arbitrary bounded suprema of sets of ordinals. -/
theorem relStops_sSup {ρ : O} {S : Set O} (hBdd : BddAbove S) (hS : ∀ L ∈ S, RelStops ρ L) :
    RelStops ρ (sSup S) := by
  intro x hx
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, csSup_empty] at hx
    exact (not_lt_of_ge (bot_le : (0 : O) ≤ x)) hx
  obtain ⟨L, hLS, hxL⟩ := exists_lt_of_lt_csSup hne hx
  obtain ⟨y, hxy, hyL, hnr⟩ := hS L hLS x hxL
  exact ⟨y, hxy, hyL.trans_le (le_csSup hBdd hLS), hnr⟩

/-- `RelStops ρ` is closed under arbitrary indexed suprema. -/
theorem relStops_iSup {ρ : O} {ι : Type*} [Small.{0} ι] {f : ι → O}
    (hf : ∀ i, RelStops ρ (f i)) :
    RelStops ρ (⨆ i, f i) := by
  intro x hx
  obtain ⟨i, hxi⟩ := Ordinal.lt_iSup_iff.1 hx
  obtain ⟨y, hxy, hyi, hnr⟩ := hf i x hxi
  exact ⟨y, hxy, hyi.trans_le (Ordinal.le_iSup f i), hnr⟩

/-- **Relative `Stops` at `nextEps ρ` (unconditional):**
for every additively indecomposable `ρ` and `hl : NextEps ρ l`, `RelStops ρ l` holds. -/
theorem relStops_nextEps {ρ l : O} (hρ : AddIndec ρ) (hl : NextEps ρ l) :
    RelStops ρ l := by
  have hlim : Order.IsSuccLimit l := eps_isSuccLimit hl.2.1
  intro x hx
  have hrx : relRoot ρ x ≤ x := relRoot_le ((rel1_laws hρ.pos).refl x)
  obtain ⟨hLh, hLh_lt, -⟩ :=
    min1_short_below_nextEps hρ hl (relRoot_minimal hρ.pos) (hrx.trans_lt hx)
  let y := relLh ρ (relRoot ρ x) + 1
  have hxy : x < y := (hLh.2 (relRoot_reaches ρ x)).trans_lt (lt_add_one _)
  have hyl : y < l := hlim.add_one_lt hLh_lt
  have hnr : ¬ rel1 ρ x y := fun h1 =>
    (lt_add_one (relLh ρ (relRoot ρ x))).not_ge
      (hLh.2 ((rel1_laws hρ.pos).trans (relRoot_reaches ρ x) h1))
  exact ⟨y, hxy, hyl, hnr⟩

/-- **Relative `Stops` at every limit `relKappa ρ ξ` below `nextEps ρ` (unconditional):** -/
theorem relStops_relKappa_limit_below_nextEps {ρ l ξ : O} (hρ : AddIndec ρ) (hl : NextEps ρ l)
    (hξl : ξ < l) (hlim : Order.IsSuccLimit ξ) :
    RelStops ρ (relKappa ρ ξ) := by
  have hbelow : ∀ η < ξ, RelativeKappaWallRecurrence.HasRelKappa ρ η :=
    fun η hη => (has_below_nextEps hρ hl (hη.trans hξl)).1
  intro x hx
  rw [relKappa_limit hlim hbelow] at hx
  obtain ⟨⟨η, hηξ⟩, hxη⟩ := Ordinal.lt_iSup_iff.1 hx
  obtain ⟨Hη, _⟩ := has_below_nextEps hρ hl (hηξ.trans hξl)
  have hKmin : Min1 (rel1 ρ) (relKappa ρ η) := relKappa_min1 Hη
  exact ⟨relKappa ρ η, hxη, relKappa_strictMono (has_below_nextEps hρ hl hξl).1 hηξ,
    fun h1 => hKmin x hxη h1⟩

/-- **Relative component `Stops`-gaps below `nextEps ρ` (unconditional):**
no `L ∈ (relKappa ρ ξ, relLh ρ (relKappa ρ ξ)]` (`ξ < l`) satisfies `RelStops ρ L`. -/
theorem not_relStops_in_component_gap_below_nextEps {ρ l ξ L : O} (hρ : AddIndec ρ)
    (hl : NextEps ρ l) (hξl : ξ < l)
    (hlo : relKappa ρ ξ < L) (hhi : L ≤ relLh ρ (relKappa ρ ξ)) :
    ¬ RelStops ρ L := by
  obtain ⟨_, Bξ⟩ := has_below_nextEps hρ hl hξl
  have h1KH : rel1 ρ (relKappa ρ ξ) (relLh ρ (relKappa ρ ξ)) := (relLh_spec hρ.pos Bξ).1
  intro hS
  obtain ⟨y, hky, hyL, hnr⟩ := hS (relKappa ρ ξ) hlo
  exact hnr ((rel1_laws hρ.pos).between h1KH hky.le (hyL.le.trans hhi))

/-- **Relative `Stops` failure across the first relative pair gap `(nextEps α, nextEps α * (ω + 1)]`:**
for every epsilon ordinal `α`, no `L ∈ (nextEps α, nextEps α * (ω + 1)]` satisfies `RelStops α L`. -/
theorem not_relStops_firstPair_gap {α L : O} (ep : (ω : O) ^ α = α)
    (hlo : nextEps α < L) (hhi : L ≤ nextEps α * (ω + 1)) :
    ¬ RelStops α L := by
  have hρ := addIndec_of_eps ep
  have hfp := firstRelativePair_eps ep
  have h1top : rel1 α (nextEps α) (nextEps α * (ω + 1)) := hfp.reach_top
  intro hS
  obtain ⟨y, hly, hyL, hnr⟩ := hS (nextEps α) hlo
  exact hnr ((rel1_laws hρ.pos).between h1top hly.le (hyL.le.trans hhi))

/-- **Exact pure-vs-relative `Stops` separation at `α₁⁺` (unconditional):**
at `α₁ := nativeChainIndex 1` and `α₁⁺ := nextEps α₁`, `α₁⁺` satisfies relative `Stops`
in `rel1 α₁` (`RelStops α₁ α₁⁺`) while failing pure `Stops` in `R` (`¬ Stops R α₁⁺`). -/
theorem pure_vs_relative_stops_separation_alpha1Plus {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    let α₁ := nativeChainIndex 1
    let L := nextEps α₁
    RelStops α₁ L ∧ ¬ Stops R L ∧ ¬ TerminalCapClosed R L := by
  have hep : (ω : O) ^ (nativeChainIndex 1) = nativeChainIndex 1 :=
    (nativeChainIndex_one_isLeast_mu hR).1.2.1
  have hrel : RelStops (nativeChainIndex 1) (nextEps (nativeChainIndex 1)) :=
    relStops_nextEps (addIndec_of_eps hep) (nextEps_spec (nativeChainIndex 1))
  have hnot := not_stops_alpha1Plus hR
  exact ⟨hrel, hnot.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.1⟩

/-- For every `n : ℕ`, `E_n := nextEps (nativeChainIndex (n + 1))` satisfies relative `Stops`
in `rel1 (nativeChainIndex (n + 1))` while failing `TerminalCapClosed R` and `κ`-fixity in pure `R`. -/
theorem pure_vs_relative_all_n_separation {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let α := nativeChainIndex (n + 1)
    let E := nextEps α
    RelStops α E ∧ kappaVal R E ≠ E ∧ ¬ TerminalCapClosed R E := by
  have hep : (ω : O) ^ (nativeChainIndex (n + 1)) = nativeChainIndex (n + 1) :=
    (terminal_data_for_native_chain hR n).1
  have hrel := relStops_nextEps (addIndec_of_eps hep) (nextEps_spec (nativeChainIndex (n + 1)))
  have hnf := (nextEps_nativeChainIndex_cofinal_non_fixed hR).1 n
  exact ⟨hrel, hnf.2.2.2.2.1, hnf.2.2.2.2.2⟩

/-! ### 5. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks
open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nFour : NONote := ⟨.oadd .zero 4 .zero, by decide⟩
private def nFive : NONote := ⟨.oadd .zero 5 .zero, by decide⟩
private def nOmegaPow4 : NONote := ⟨.oadd nFour.val 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaPowOmegaPlus1 : NONote := ⟨.oadd nOmegaPlus1.val 1 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω^4) = ω^4 + 4`. -/
theorem r1calc_endpoint_omegaPow4 :
    endpoint nOmegaPow4.val = .oadd nFour.val 1 nFour.val := by decide

theorem r1calc_interval_omegaPow4_true :
    intervalCheck nOmegaPow4 ⟨.oadd nFour.val 1 nFour.val, by decide⟩ = true := by decide

theorem r1calc_interval_omegaPow4_false :
    intervalCheck nOmegaPow4 ⟨.oadd nFour.val 1 nFive.val, by decide⟩ = false := by decide

/-- Below `ε₀`: `endpoint (ω^(ω + 1)) = ω^(ω + 1) + ω + 2`. -/
theorem r1calc_endpoint_omegaPowOmegaAdd1 :
    endpoint nOmegaPowOmegaPlus1.val =
      .oadd nOmegaPlus1.val 1 (.oadd nOne.val 1 nTwo.val) := by decide

theorem r1calc_interval_omegaPowOmegaAdd1_true :
    intervalCheck nOmegaPowOmegaPlus1
      ⟨.oadd nOmegaPlus1.val 1 (.oadd nOne.val 1 nTwo.val), by decide⟩ = true := by decide

theorem r1calc_interval_omegaPowOmegaAdd1_false :
    intervalCheck nOmegaPowOmegaPlus1
      ⟨.oadd nOmegaPlus1.val 1 (.oadd nOne.val 1 (.oadd .zero 3 .zero)), by decide⟩ =
        false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightStopsEpsilonBoundary

#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.stops_sSup
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.stops_iSup
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.not_stops_in_component_gap
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.stops_of_omega_mul
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.stops_pos_lt_coreBound_iff_omega_mul
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.alpha1_eps_fixed_and_stops
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.not_stops_alpha1Plus
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.alpha1Plus_isLeast_not_stops_eps
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.alpha1Plus_isLeast_not_openWall_eps
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.alpha1Plus_isLeast_not_min1_eps
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.alpha1Plus_isLeast_not_kappaFixed_eps
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.alpha1Plus_isLeast_not_terminalCapClosed_eps
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.nextEps_mul_omega_add_one_le_lhVal_nativeChainIndex_succ
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.nextEps_nativeChainIndex_cofinal_non_fixed
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.not_stops_nextEps_nativeChainIndex_of_kappaVal_lt
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.relStops_sSup
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.relStops_iSup
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.relStops_nextEps
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.relStops_relKappa_limit_below_nextEps
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.not_relStops_in_component_gap_below_nextEps
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.not_relStops_firstPair_gap
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.pure_vs_relative_stops_separation_alpha1Plus
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.pure_vs_relative_all_n_separation
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.r1calc_endpoint_omegaPow4
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.r1calc_interval_omegaPow4_true
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.r1calc_interval_omegaPow4_false
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.r1calc_endpoint_omegaPowOmegaAdd1
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.r1calc_interval_omegaPowOmegaAdd1_true
#print axioms LogicUnity.CrossRepo.HeightStopsEpsilonBoundary.r1calc_interval_omegaPowOmegaAdd1_false
