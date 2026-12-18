import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.DotWilkenHeightTerminalChainRecursion
import LogicUnity.CrossRepo.DotWilkenHeightUniformChainIndex
import LogicUnity.CrossRepo.RnAnswerCoreReduction
import LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure
import LogicUnity.CrossRepo.RelativeBelowEpsilonCaps
import LogicUnity.CrossRepo.HeightCoreThetaDichotomy
import R1Calculator

/-!
# HEIGHT (`Stops`): Exact Transfinite `κ(nextEps α) = (nextEps α)^(log + 1)` Law,
# Unconditional `α₁⁺⁺` Evaluation, and Iterated `nextEps` `Stops` Chain

Advances `ROADMAP.md` Queue Target 1 (`HEIGHT`, `C = W`, **Stops** priority) at the open branch
of `HeightStopsExactKappaAlpha1Plus.alpha1Plus2_kappa_mu_dichotomy`.

## Main Results (all unconditional in pure `R₂`, `hR : presents (· ≤ 2) false R`)

1. **General transfinite power wall closure (`lhVal_lt_eps_opow_succ`, `kappaVal_le_eps_opow_succ`):**
   For any epsilon ordinal `E < A` (`ω ^ E = E`) and **any ordinal `q : O`**, if every epsilon
   ordinal `β < E` satisfies `lhVal β < E ^ (q + 1)`, then every ordinal `ξ < E` satisfies
   `lhVal ξ < E ^ (q + 1)` and `kappaVal R E ≤ E ^ (q + 1)`.
   This generalizes the finite-`k` theorem `HeightStopsExactKappaAlpha1Plus.lhVal_lt_eps_pow_succ`
   to arbitrary ordinals `q : O` (including `q = 0`, all finite `k`, and all transfinite `q`).

2. **Exact `κ(nextEps α)` law (`kappaVal_nextEps_eq_opow_succ`, `kappaVal_nextEps_eq_log_succ`):**
   For any epsilon ordinal `α < A`, setting `E := nextEps α` and `q := Ordinal.log E (lhVal α)`:
   if every epsilon `β < α` satisfies `lhVal β < E ^ (q + 1)`, then
   - `∀ ξ < E, lhVal ξ < E ^ (q + 1)`,
   - **`kappaVal R E = E ^ (q + 1)`**,
   - `Min1 (R 1) (E ^ (q + 1))`, `OpenWall R (E ^ (q + 1))`, `Stops R (E ^ (q + 1))`, and
     `E ^ (q + 1) < coreBound`.

3. **Unconditional exact evaluation at `α₁⁺⁺ := nextEps (nextEps (nativeChainIndex 1))`
   (`exact_kappa_and_stops_alpha1Plus2`):**
   Without assuming `muVal R α₁⁺ < α₁⁺⁺` or any bound on `lhVal α₁⁺`,
   `kappaVal R α₁⁺⁺ = α₁⁺⁺ ^ (Ordinal.log α₁⁺⁺ (lhVal α₁⁺) + 1)`, with `Min1`, `OpenWall`,
   and `Stops` at that ordinal, and `< coreBound`. Moreover:
   - `kappaVal R α₁⁺⁺ = α₁⁺⁺ ↔ Ordinal.log α₁⁺⁺ (lhVal α₁⁺) = 0 ↔ lhVal α₁⁺ < α₁⁺⁺`.
   - `1 ≤ Ordinal.log α₁⁺⁺ (lhVal α₁⁺) ↔ α₁⁺⁺ ≤ lhVal α₁⁺ → α₁⁺⁺ ≤ muVal R α₁⁺`.

4. **Iterated `nextEps` `Stops` propagation (`stops_nextEps_iter_of_mu_lt`,
   `stops_nextEps_iter_alpha1Plus_of_mu_lt`):**
   For any epsilon `α < A` with `kappaVal R α < nextEps α` and any `n : ℕ`, if
   `∀ k < n, muVal R (nextEps^[k] α) < nextEps^[k + 1] α`, then every `nextEps^[k] α`
   (`1 ≤ k ≤ n`) is a fixed point of `kappaVal R`, and `Min1`, `OpenWall`, `Stops` hold at
   `nextEps^[n] α < A ≤ coreBound`.

5. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu

open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight
  (nativeChainIndex nativeChainIndex_lt_A iSup_nativeChainIndex terminal_data_for_native_chain)
open LogicUnity.CrossRepo.AnswerCoreChainFixed (nativeChainIndex_strictMono)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.NativeMuFirstLevel
  (nextEps_spec nativeChainIndex_one_data chainValue_three)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal kappaVal_spec kappaVal_lt_coreBound le_kappaVal kappaVal_le_lhVal
   lhVal lhVal_zero lhVal_add lhVal_strictMono iSup_lhVal_eq_kappaVal_limit)
open LogicUnity.CrossRepo.RnCarlsonRecurrence
  (isSuccLimit_omega0_opow exists_add_opow_last)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnAnswerCoreReduction (lhVal_opow_le answer_le_coreBound)
open LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure (lhVal_mul_le)
open LogicUnity.CrossRepo.RelativeBelowEpsilonCaps (wall_lt_eps_of_mu_lt_nextEps)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_of_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)

/-! ### 1. Basic epsilon-ordinal helpers (self-contained against repo) -/

private theorem nextEps_lt_A {R : Rows} (hR : presents (· ≤ 2) false R) {x : O} (hx : x < A) :
    nextEps x < A := by
  rw [← iSup_nativeChainIndex] at hx
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
  have hlt : x < nativeChainIndex (n + 1) :=
    hn.trans (nativeChainIndex_strictMono (Nat.lt_succ_self n))
  have hep : (ω : O) ^ nativeChainIndex (n + 1) = nativeChainIndex (n + 1) :=
    (terminal_data_for_native_chain hR n).1
  exact (nextEps_le_of_lt_eps hlt hep).trans_lt (nativeChainIndex_lt_A (n + 1))

private theorem eps_basic {E : O} (ep : (ω : O) ^ E = E) :
    (1 : O) < E ∧ (0 : O) < E ∧ Order.IsSuccLimit E ∧
      IsPrincipal (· + ·) E ∧ IsPrincipal (· * ·) E ∧ (ω : O) < E ∧ (2 : O) < E := by
  have h1 : (1 : O) < E := (admissible_epsilon ep).1
  have h0 : (0 : O) < E := zero_lt_one.trans h1
  have hlim : Order.IsSuccLimit E := ep ▸ isSuccLimit_omega0_opow h0
  have hadd : IsPrincipal (· + ·) E := ep ▸ Ordinal.isPrincipal_add_omega0_opow E
  have hmul : IsPrincipal (· * ·) E := by
    have U : (ω : O) ^ ((ω : O) ^ E) = E := by rw [ep, ep]
    exact U ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E
  have hω : (ω : O) < E := by
    have hlt := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1
    rwa [Ordinal.opow_one, ep] at hlt
  have h2 : (2 : O) < E := (Ordinal.natCast_lt_omega0 2).trans hω
  exact ⟨h1, h0, hlim, hadd, hmul, hω, h2⟩

private theorem eps_opow_eq_omega0_opow {E : O} (ep : (ω : O) ^ E = E) (q : O) :
    E ^ q = (ω : O) ^ (E * q) := by
  calc E ^ q = ((ω : O) ^ E) ^ q := by rw [ep]
    _ = (ω : O) ^ (E * q) := (Ordinal.opow_mul ω E q).symm

private theorem one_le_eps_opow {E : O} (ep : (ω : O) ^ E = E) (q : O) :
    (1 : O) ≤ E ^ q := by
  have h0 : (0 : O) < E := (eps_basic ep).2.1
  simpa [Ordinal.opow_zero] using Ordinal.opow_le_opow_right h0 (zero_le (a := q))

private theorem lhVal_ge_self {R : Rows} (hR : presents (· ≤ 2) false R) {α : O}
    (hα : α < A) : α ≤ lhVal α :=
  (le_kappaVal hR hα).trans (kappaVal_le_lhVal hR hα)

/-! ### 2. General transfinite power wall closure -/

section TransfinitePowerClosure

/-- **General transfinite power wall closure:**
For any epsilon ordinal `E < A` (`ω ^ E = E`) and any ordinal `q : O`, if every epsilon ordinal
`β < E` satisfies `lhVal β < E ^ (q + 1)`, then every ordinal `ξ < E` satisfies
`lhVal ξ < E ^ (q + 1)`. -/
theorem lhVal_lt_eps_opow_succ {E : O} (hEA : E < A) (ep : (ω : O) ^ E = E) (q : O)
    (heps : ∀ β < E, (ω : O) ^ β = β → lhVal β < E ^ (q + 1)) :
    ∀ ξ < E, lhVal ξ < E ^ (q + 1) := by
  obtain ⟨_, hE0, hElim, _, hEmul, _, h2E⟩ := eps_basic ep
  have h1Eq : (1 : O) ≤ E ^ q := one_le_eps_opow ep q
  have hEq0 : (0 : O) < E ^ q := zero_lt_one.trans_le h1Eq
  have hEq1_pos : (0 : O) < E ^ (q + 1) := zero_lt_one.trans_le (one_le_eps_opow ep (q + 1))
  have haddEq1 : IsPrincipal (· + ·) (E ^ (q + 1)) := by
    rw [eps_opow_eq_omega0_opow ep (q + 1)]
    exact Ordinal.isPrincipal_add_omega0_opow (E * (q + 1))
  have hsplit : E ^ (q + 1) = E ^ q * E := by
    rw [Ordinal.opow_add, Ordinal.opow_one]
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hξE
    by_cases hξ0 : ξ = 0
    · rw [hξ0, lhVal_zero]; exact hEq1_pos
    by_cases hξep : (ω : O) ^ ξ = ξ
    · exact heps ξ hξE hξep
    obtain ⟨γ, β, hξ_eq, hβ_le⟩ := exists_add_opow_last ξ (pos_iff_ne_zero.2 hξ0)
    rcases lt_or_eq_of_le hβ_le with hωβ_lt | hωβ_eq
    · have hωβ_pos : (0 : O) < (ω : O) ^ β := Ordinal.opow_pos β Ordinal.omega0_pos
      have hγ_lt : γ < ξ := hξ_eq ▸ lt_add_of_pos_right γ hωβ_pos
      have hihγ : lhVal γ < E ^ (q + 1) := ih γ hγ_lt (hγ_lt.trans hξE)
      have hihωβ : lhVal ((ω : O) ^ β) < E ^ (q + 1) := ih ((ω : O) ^ β) hωβ_lt (hωβ_lt.trans hξE)
      rw [hξ_eq, lhVal_add (hγ_lt.trans (hξE.trans hEA)) (hωβ_lt.trans (hξE.trans hEA))]
      exact haddEq1 hihγ hihωβ
    · have hξ_opow : ξ = (ω : O) ^ β := hωβ_eq.symm
      have hβ_lt_ξ : β < ξ := by
        rcases lt_or_eq_of_le (Ordinal.right_le_opow β Ordinal.one_lt_omega0) with hlt | heq
        · exact hlt.trans_eq hξ_opow.symm
        · exfalso
          exact hξep (by rw [hξ_opow]; exact congrArg ((ω : O) ^ ·) heq.symm)
      have hβ_lt_E : β < E := hβ_lt_ξ.trans hξE
      have hihβ : lhVal β < E ^ q * E := hsplit ▸ ih β hβ_lt_ξ hβ_lt_E
      have hnorm := (Order.isNormal_iff.1 (Ordinal.isNormal_mul_right hEq0)).2 E hElim
      have hex_c : ∃ c < E, lhVal β < E ^ q * c := by
        by_contra hall
        push Not at hall
        exact hihβ.not_ge (hnorm (lhVal β) fun c hc => hall c hc)
      obtain ⟨c, hcE, hβ_lt_c⟩ := hex_c
      let M : O := E ^ q * (c + 1)
      have h1c : (1 : O) ≤ c + 1 := le_add_self
      have h1M : (1 : O) ≤ M :=
        calc (1 : O) = 1 * 1 := by simp
          _ ≤ E ^ q * (c + 1) := mul_le_mul' h1Eq h1c
      have hβM : lhVal β ≤ M :=
        hβ_lt_c.le.trans (mul_le_mul_right (le_of_lt (lt_add_one c)) (E ^ q))
      have hbound := lhVal_opow_le h1M β (hξ_opow ▸ hξE.trans hEA) hβM
      have hc1E : c + 1 < E := hElim.add_one_lt hcE
      have hprod_lt : (c + 1) * ξ * 2 < E :=
        hEmul (hEmul hc1E hξE) h2E
      calc lhVal ξ
          = lhVal ((ω : O) ^ β) := by rw [hξ_opow]
        _ ≤ M * (ω : O) ^ β * 2 := hbound
        _ = E ^ q * ((c + 1) * ξ * 2) := by
            simp only [M, ← hξ_opow, mul_assoc]
        _ < E ^ q * E := (Ordinal.isNormal_mul_right hEq0).strictMono hprod_lt
        _ = E ^ (q + 1) := hsplit.symm

/-- Upper bound `kappaVal R E ≤ E ^ (q + 1)` from epsilon walls below `E`. -/
theorem kappaVal_le_eps_opow_succ {R : Rows} (hR : presents (· ≤ 2) false R)
    {E : O} (hEA : E < A) (ep : (ω : O) ^ E = E) (q : O)
    (heps : ∀ β < E, (ω : O) ^ β = β → lhVal β < E ^ (q + 1)) :
    kappaVal R E ≤ E ^ (q + 1) := by
  haveI : Small.{0} (Set.Iio E) := small_Iio E
  haveI : Nonempty (Set.Iio E) := ⟨⟨0, (eps_basic ep).2.1⟩⟩
  rw [← iSup_lhVal_eq_kappaVal_limit hR (eps_basic ep).2.2.1 hEA]
  exact ciSup_le fun ξ : Set.Iio E => (lhVal_lt_eps_opow_succ hEA ep q heps ξ.1 ξ.2).le

/-- Exact `κ`-fixedness criterion (`q = 0`): for any epsilon `E < A`,
`kappaVal R E = E ↔ ∀ β < E, ω ^ β = β → lhVal β < E`. -/
theorem kappaVal_eq_self_iff_eps_walls_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    {E : O} (hEA : E < A) (ep : (ω : O) ^ E = E) :
    kappaVal R E = E ↔ ∀ β < E, (ω : O) ^ β = β → lhVal β < E := by
  constructor
  · intro hkap β hβE _
    haveI : Small.{0} (Set.Iio E) := small_Iio E
    have hβ1E : β + 1 < E := (eps_basic ep).2.2.1.add_one_lt hβE
    have hle : lhVal (β + 1) ≤ kappaVal R E := by
      rw [← iSup_lhVal_eq_kappaVal_limit hR (eps_basic ep).2.2.1 hEA]
      exact Ordinal.le_iSup (fun ξ : Set.Iio E => lhVal ξ.1) ⟨β + 1, hβ1E⟩
    exact ((lhVal_strictMono (lt_add_one β) (hβ1E.trans hEA)).trans_le hle).trans_eq hkap
  · intro heps
    have hle : kappaVal R E ≤ E := by
      simpa using kappaVal_le_eps_opow_succ hR hEA ep 0 (by simpa using heps)
    exact le_antisymm hle (le_kappaVal hR hEA)

/-- **Exact transfinite `κ(nextEps α)` law:**
For any epsilon `α < A`, setting `E := nextEps α` and any ordinal `q : O`:
if `∀ β < α, ω ^ β = β → lhVal β < E ^ (q + 1)` and `E ^ q ≤ lhVal α < E ^ (q + 1)`, then:
- `∀ ξ < E, lhVal ξ < E ^ (q + 1)`,
- **`kappaVal R E = E ^ (q + 1)`**,
- `Min1 (R 1) (E ^ (q + 1))`, `OpenWall R (E ^ (q + 1))`, `Stops R (E ^ (q + 1))`,
  and `E ^ (q + 1) < coreBound`. -/
theorem kappaVal_nextEps_eq_opow_succ {R : Rows} (hR : presents (· ≤ 2) false R)
    {α q : O} (hαA : α < A) (epα : (ω : O) ^ α = α)
    (hprev : ∀ β < α, (ω : O) ^ β = β → lhVal β < nextEps α ^ (q + 1))
    (hlo : nextEps α ^ q ≤ lhVal α) (hhi : lhVal α < nextEps α ^ (q + 1)) :
    let E := nextEps α
    (∀ ξ < E, lhVal ξ < E ^ (q + 1)) ∧
      kappaVal R E = E ^ (q + 1) ∧
      Min1 (R 1) (E ^ (q + 1)) ∧
      OpenWall R (E ^ (q + 1)) ∧
      Stops R (E ^ (q + 1)) ∧
      E ^ (q + 1) < coreBound := by
  let E := nextEps α
  have hEA : E < A := nextEps_lt_A hR hαA
  have epE : (ω : O) ^ E = E := nextEps_isEps α
  have hαE : α < E := lt_nextEps α
  obtain ⟨_, hE0, hElim, _, hEmul, _, _⟩ := eps_basic epE
  have hEq0 : (0 : O) < E ^ q := zero_lt_one.trans_le (one_le_eps_opow epE q)
  have hsplit : E ^ (q + 1) = E ^ q * E := by
    rw [Ordinal.opow_add, Ordinal.opow_one]
  have heps : ∀ β < E, (ω : O) ^ β = β → lhVal β < E ^ (q + 1) := by
    intro β hβE epβ
    have hβα : β ≤ α := by
      by_contra hlt
      push Not at hlt
      exact hβE.not_ge (nextEps_le_of_lt_eps hlt epβ)
    rcases lt_or_eq_of_le hβα with hlt | rfl
    · exact hprev β hlt epβ
    · exact hhi
  have hwalls : ∀ ξ < E, lhVal ξ < E ^ (q + 1) :=
    lhVal_lt_eps_opow_succ hEA epE q heps
  have hupper : kappaVal R E ≤ E ^ (q + 1) :=
    kappaVal_le_eps_opow_succ hR hEA epE q heps
  have hlower : E ^ (q + 1) ≤ kappaVal R E := by
    haveI : Small.{0} (Set.Iio E) := small_Iio E
    rw [hsplit, ← iSup_lhVal_eq_kappaVal_limit hR hElim hEA]
    refine (Order.isNormal_iff.1 (Ordinal.isNormal_mul_right hEq0)).2 E hElim _ fun γ hγE => ?_
    have hαγE : α * γ < E := hEmul hαE hγE
    calc E ^ q * γ
        ≤ lhVal α * γ := mul_le_mul_left hlo γ
      _ ≤ lhVal (α * γ) := lhVal_mul_le hαA (hγE.trans hEA)
      _ ≤ ⨆ ξ : Set.Iio E, lhVal ξ.1 :=
          Ordinal.le_iSup (fun ξ : Set.Iio E => lhVal ξ.1) ⟨α * γ, hαγE⟩
  have hkap : kappaVal R E = E ^ (q + 1) := le_antisymm hupper hlower
  have hmin : Min1 (R 1) (E ^ (q + 1)) := hkap ▸ (kappaVal_spec hR hEA).1
  have hopen : OpenWall R (E ^ (q + 1)) := (min1_iff_openWall hR _).1 hmin
  have hlimPow : Order.IsSuccLimit (E ^ (q + 1)) :=
    hsplit ▸ Ordinal.isSuccLimit_mul_right hEq0 hElim
  have hstops : Stops R (E ^ (q + 1)) := stops_of_min1_of_isSuccLimit hR hlimPow hmin
  have hcb : E ^ (q + 1) < coreBound := hkap ▸ kappaVal_lt_coreBound hR hEA
  exact ⟨hwalls, hkap, hmin, hopen, hstops, hcb⟩

/-- **`Ordinal.log` form of the exact `κ(nextEps α)` law.** -/
theorem kappaVal_nextEps_eq_log_succ {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α)
    (hprev : ∀ β < α, (ω : O) ^ β = β →
      lhVal β < nextEps α ^ (Ordinal.log (nextEps α) (lhVal α) + 1)) :
    let E := nextEps α
    let q := Ordinal.log E (lhVal α)
    (∀ ξ < E, lhVal ξ < E ^ (q + 1)) ∧
      kappaVal R E = E ^ (q + 1) ∧
      Min1 (R 1) (E ^ (q + 1)) ∧
      OpenWall R (E ^ (q + 1)) ∧
      Stops R (E ^ (q + 1)) ∧
      E ^ (q + 1) < coreBound := by
  let E := nextEps α
  have epE : (ω : O) ^ E = E := nextEps_isEps α
  have h1E : (1 : O) < E := (eps_basic epE).1
  have hα0 : (0 : O) < α := (eps_basic epα).2.1
  have hlh_ne : lhVal α ≠ 0 := (hα0.trans_le (lhVal_ge_self hR hαA)).ne'
  have hlo : E ^ Ordinal.log E (lhVal α) ≤ lhVal α :=
    Ordinal.opow_log_le_self E hlh_ne
  have hhi : lhVal α < E ^ (Ordinal.log E (lhVal α) + 1) :=
    Ordinal.lt_opow_succ_log_self h1E (lhVal α)
  exact kappaVal_nextEps_eq_opow_succ hR hαA epα hprev hlo hhi

end TransfinitePowerClosure

/-! ### 3. Unconditional exact evaluation at `α₁⁺⁺ := nextEps (nextEps (nativeChainIndex 1))` -/

section Alpha1Plus2Exact

/-- **Exact unconditional evaluation at `α₁⁺⁺ := nextEps (nextEps (nativeChainIndex 1))`:**
without any hypothesis on `muVal R α₁⁺` or `lhVal α₁⁺`, letting
`q := Ordinal.log α₁⁺⁺ (lhVal α₁⁺)`, we get:
- `∀ ξ < α₁⁺⁺, lhVal ξ < α₁⁺⁺ ^ (q + 1)`,
- **`kappaVal R α₁⁺⁺ = α₁⁺⁺ ^ (q + 1)`**,
- `Min1 (R 1) (α₁⁺⁺ ^ (q + 1))`, `OpenWall R (α₁⁺⁺ ^ (q + 1))`, `Stops R (α₁⁺⁺ ^ (q + 1))`,
- `α₁⁺⁺ ^ (q + 1) < coreBound`. -/
theorem exact_kappa_and_stops_alpha1Plus2 {R : Rows} (hR : presents (· ≤ 2) false R) :
    let a1Plus := nextEps (nativeChainIndex 1)
    let a1Plus2 := nextEps a1Plus
    let q := Ordinal.log a1Plus2 (lhVal a1Plus)
    (∀ ξ < a1Plus2, lhVal ξ < a1Plus2 ^ (q + 1)) ∧
      kappaVal R a1Plus2 = a1Plus2 ^ (q + 1) ∧
      Min1 (R 1) (a1Plus2 ^ (q + 1)) ∧
      OpenWall R (a1Plus2 ^ (q + 1)) ∧
      Stops R (a1Plus2 ^ (q + 1)) ∧
      a1Plus2 ^ (q + 1) < coreBound := by
  let a1 := nativeChainIndex 1
  let a1Plus := nextEps a1
  let a1Plus2 := nextEps a1Plus
  let q := Ordinal.log a1Plus2 (lhVal a1Plus)
  have hα₁A : a1 < A := nativeChainIndex_lt_A 1
  have ha1PlusA : a1Plus < A := nextEps_lt_A hR hα₁A
  have epα₁ : (ω : O) ^ a1 = a1 := (terminal_data_for_native_chain hR 0).1
  have ep1 : (ω : O) ^ a1Plus = a1Plus := nextEps_isEps a1
  have ep2 : (ω : O) ^ a1Plus2 = a1Plus2 := nextEps_isEps a1Plus
  obtain ⟨hkapα₁, _, _, _, hlhα₁_raw⟩ := nativeChainIndex_one_data hR
  have h1ω : (1 : O) + ω = ω := by simp
  have hlhα₁ : lhVal a1 = a1Plus * (ω + 1) := by
    rw [hlhα₁_raw]
    calc a1Plus + a1Plus * (ω + 1)
        = a1Plus * 1 + a1Plus * (ω + 1) := by rw [mul_one]
      _ = a1Plus * (1 + (ω + 1)) := (mul_add _ _ _).symm
      _ = a1Plus * ((1 + ω) + 1) := by rw [add_assoc]
      _ = a1Plus * (ω + 1) := by rw [h1ω]
  have hprev1 : ∀ β < a1Plus, (ω : O) ^ β = β → lhVal β < a1Plus2 := by
    intro β hβ1 epβ
    have hβ_le : β ≤ a1 := by
      by_contra hlt
      push Not at hlt
      exact hβ1.not_ge (nextEps_le_of_lt_eps hlt epβ)
    rcases lt_or_eq_of_le hβ_le with hlt | rfl
    · have hlhβ : lhVal β < a1 :=
        (kappaVal_eq_self_iff_eps_walls_lt hR hα₁A epα₁).1 hkapα₁ β hlt epβ
      exact hlhβ.trans ((lt_nextEps a1).trans (lt_nextEps a1Plus))
    · rw [hlhα₁]
      have hω1lt : (ω : O) + 1 < a1Plus2 := (eps_basic ep2).2.2.1.add_one_lt (eps_basic ep2).2.2.2.2.2.1
      exact (eps_basic ep2).2.2.2.2.1 (lt_nextEps a1Plus) hω1lt
  have hpow_ge : a1Plus2 ≤ a1Plus2 ^ (q + 1) := by
    simpa [Ordinal.opow_one] using
      Ordinal.opow_le_opow_right (eps_basic ep2).2.1
        (Order.one_le_iff_pos.2 (lt_of_le_of_lt (zero_le (a := q)) (lt_add_one q)))
  have hprev : ∀ β < a1Plus, (ω : O) ^ β = β → lhVal β < a1Plus2 ^ (q + 1) :=
    fun β hβ1 epβ => (hprev1 β hβ1 epβ).trans_le hpow_ge
  exact kappaVal_nextEps_eq_log_succ hR ha1PlusA ep1 hprev

/-- `kappaVal R α₁⁺⁺ = α₁⁺⁺` iff `Ordinal.log α₁⁺⁺ (lhVal α₁⁺) = 0` iff `lhVal α₁⁺ < α₁⁺⁺`. -/
theorem kappaVal_alpha1Plus2_eq_self_iff_log_zero {R : Rows} (hR : presents (· ≤ 2) false R) :
    let a1Plus := nextEps (nativeChainIndex 1)
    let a1Plus2 := nextEps a1Plus
    kappaVal R a1Plus2 = a1Plus2 ↔ Ordinal.log a1Plus2 (lhVal a1Plus) = 0 := by
  let a1Plus := nextEps (nativeChainIndex 1)
  let a1Plus2 := nextEps a1Plus
  obtain ⟨_, hkap, _, _, _, _⟩ := exact_kappa_and_stops_alpha1Plus2 hR
  have ep2 : (ω : O) ^ a1Plus2 = a1Plus2 := nextEps_isEps a1Plus
  have h1E : (1 : O) < a1Plus2 := (eps_basic ep2).1
  dsimp only
  rw [hkap]
  constructor
  · intro heq
    have hpow : a1Plus2 ^ (Ordinal.log a1Plus2 (lhVal a1Plus) + 1) = a1Plus2 ^ (1 : O) := by
      simpa [Ordinal.opow_one] using heq
    have hinj := (Ordinal.isNormal_opow h1E).strictMono.injective hpow
    have hzero : Ordinal.log a1Plus2 (lhVal a1Plus) + 1 = 0 + 1 := by simpa using hinj
    exact Order.succ_injective hzero
  · intro hlog
    simp [hlog]

/-- Contrapositive link to `muVal R α₁⁺`: if `1 ≤ Ordinal.log α₁⁺⁺ (lhVal α₁⁺)`
(equivalently `α₁⁺⁺ ≤ lhVal α₁⁺`), then `α₁⁺⁺ ≤ muVal R α₁⁺`. -/
theorem alpha1Plus2_le_muVal_of_log_pos {R : Rows} (hR : presents (· ≤ 2) false R)
    (hlog : 1 ≤ Ordinal.log (nextEps (nextEps (nativeChainIndex 1)))
      (lhVal (nextEps (nativeChainIndex 1)))) :
    nextEps (nextEps (nativeChainIndex 1)) ≤ muVal R (nextEps (nativeChainIndex 1)) := by
  let a1 := nativeChainIndex 1
  let a1Plus := nextEps a1
  let a1Plus2 := nextEps a1Plus
  have ha1PlusA : a1Plus < A := nextEps_lt_A hR (nativeChainIndex_lt_A 1)
  have ep1 : (ω : O) ^ a1Plus = a1Plus := nextEps_isEps a1
  have ep2 : (ω : O) ^ a1Plus2 = a1Plus2 := nextEps_isEps a1Plus
  by_contra hlt
  push Not at hlt
  have hkap_lt : kappaVal R a1Plus < a1Plus2 := by
    -- Directly: `lhVal β < a1Plus2` for all `β < a1Plus` implies `kappaVal R a1Plus ≤ a1Plus * a1Plus < a1Plus2`
    have hα₁A : a1 < A := nativeChainIndex_lt_A 1
    have epα₁ : (ω : O) ^ a1 = a1 := (terminal_data_for_native_chain hR 0).1
    obtain ⟨hkapα₁, _, _, _, hlhα₁_raw⟩ := nativeChainIndex_one_data hR
    have h1ω : (1 : O) + ω = ω := by simp
    have hlhα₁ : lhVal a1 = a1Plus * (ω + 1) := by
      rw [hlhα₁_raw]
      calc a1Plus + a1Plus * (ω + 1)
          = a1Plus * 1 + a1Plus * (ω + 1) := by rw [mul_one]
        _ = a1Plus * (1 + (ω + 1)) := (mul_add _ _ _).symm
        _ = a1Plus * ((1 + ω) + 1) := by rw [add_assoc]
        _ = a1Plus * (ω + 1) := by rw [h1ω]
    have hsq : a1Plus ^ ((1 : O) + 1) = a1Plus * a1Plus := by
      rw [Ordinal.opow_add, Ordinal.opow_one]
    have heps : ∀ β < a1Plus, (ω : O) ^ β = β → lhVal β < a1Plus ^ ((1 : O) + 1) := by
      intro β hβ1 epβ
      have hβ_le : β ≤ a1 := by
        by_contra hgt; push Not at hgt
        exact hβ1.not_ge (nextEps_le_of_lt_eps hgt epβ)
      rw [hsq]
      rcases lt_or_eq_of_le hβ_le with hltβ | rfl
      · have hlhβ : lhVal β < a1 :=
          (kappaVal_eq_self_iff_eps_walls_lt hR hα₁A epα₁).1 hkapα₁ β hltβ epβ
        have hlt1 : a1 < a1Plus * a1Plus :=
          (lt_nextEps a1).trans_le (by simpa [mul_one] using mul_le_mul_right (eps_basic ep1).1.le a1Plus)
        exact hlhβ.trans hlt1
      · rw [hlhα₁]
        exact (Ordinal.isNormal_mul_right (eps_basic ep1).2.1).strictMono
          ((eps_basic ep1).2.2.1.add_one_lt (eps_basic ep1).2.2.2.2.2.1)
    have hle := kappaVal_le_eps_opow_succ hR ha1PlusA ep1 (1 : O) heps
    exact (hle.trans_eq hsq).trans_lt
      ((eps_basic ep2).2.2.2.2.1 (lt_nextEps a1Plus) (lt_nextEps a1Plus))
  have hlh_lt : lhVal a1Plus < a1Plus2 :=
    wall_lt_eps_of_mu_lt_nextEps hR ha1PlusA ep1 (nextEps_spec a1Plus) hlt ep2 hkap_lt
  have hlog_eq : Ordinal.log a1Plus2 (lhVal a1Plus) = 0 := by
    refine le_antisymm ?_ zero_le
    by_contra hgt
    push Not at hgt
    have hlh_ne : lhVal a1Plus ≠ 0 :=
      ((eps_basic ep1).2.1.trans_le (lhVal_ge_self hR ha1PlusA)).ne'
    have h1 := Ordinal.opow_log_le_self a1Plus2 hlh_ne
    have h2 : a1Plus2 ≤ a1Plus2 ^ Ordinal.log a1Plus2 (lhVal a1Plus) := by
      simpa [Ordinal.opow_one] using
        Ordinal.opow_le_opow_right (eps_basic ep2).2.1 (Order.one_le_iff_pos.2 hgt)
    exact hlh_lt.not_ge (h2.trans h1)
  rw [hlog_eq] at hlog
  exact not_le_of_gt zero_lt_one hlog

end Alpha1Plus2Exact

/-! ### 4. Iterated `nextEps` `Stops` propagation -/

section IteratedNextEpsStops

/-- **Iterated `nextEps` `Stops` propagation:**
For any epsilon ordinal `α < A` with `kappaVal R α < nextEps α` and any `n : ℕ`, if
`∀ k < n, muVal R (nextEps^[k] α) < nextEps^[k + 1] α`, then:
- for all `k < n`, `lhVal (nextEps^[k] α) < nextEps^[k + 1] α`,
- for all `k : ℕ`, `1 ≤ k ≤ n → kappaVal R (nextEps^[k] α) = nextEps^[k] α`,
- `Min1 (R 1) (nextEps^[n] α)`, `OpenWall R (nextEps^[n] α)`, `Stops R (nextEps^[n] α)`,
  and `nextEps^[n] α < A ≤ coreBound`. -/
theorem stops_nextEps_iter_of_mu_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α) (hkap0 : kappaVal R α < nextEps α) :
    ∀ n : ℕ, (∀ k < n, muVal R (nextEps^[k] α) < nextEps^[k + 1] α) →
      (∀ k < n, lhVal (nextEps^[k] α) < nextEps^[k + 1] α) ∧
      (∀ k, 1 ≤ k → k ≤ n → kappaVal R (nextEps^[k] α) = nextEps^[k] α) ∧
      (nextEps^[n] α < A) ∧
      (1 ≤ n → Min1 (R 1) (nextEps^[n] α) ∧ OpenWall R (nextEps^[n] α) ∧
        Stops R (nextEps^[n] α) ∧ nextEps^[n] α < coreBound)
  | 0, _ => by
    exact ⟨fun _ hk => absurd hk (Nat.not_lt_zero _),
      fun _ h1 h0 => absurd (h1.trans h0) (by decide),
      hαA, fun h1 => absurd h1 (by decide)⟩
  | n + 1, hmu => by
    have ih := stops_nextEps_iter_of_mu_lt hR hαA epα hkap0 n
      (fun k hk => hmu k (Nat.lt_succ_of_lt hk))
    obtain ⟨hwalls_prev, hkap_prev, hltA_n, _⟩ := ih
    let En := nextEps^[n] α
    let En1 := nextEps^[n + 1] α
    have hEn1_eq : En1 = nextEps En := Function.iterate_succ_apply' nextEps n α
    have epEn : (ω : O) ^ En = En := by
      cases n with
      | zero => exact epα
      | succ m =>
        show (ω : O) ^ (nextEps^[m + 1] α) = nextEps^[m + 1] α
        rw [Function.iterate_succ_apply']
        exact nextEps_isEps _
    have epEn1 : (ω : O) ^ En1 = En1 := hEn1_eq ▸ nextEps_isEps En
    have hltA_n1 : En1 < A := hEn1_eq ▸ nextEps_lt_A hR hltA_n
    have hkap_lt : kappaVal R En < En1 := by
      cases n with
      | zero => exact hkap0
      | succ m =>
        rw [hkap_prev (m + 1) (Nat.succ_pos m) le_rfl]
        exact hEn1_eq ▸ lt_nextEps En
    have hNext : RelativeBelowEpsilon.NextEps En En1 := by
      rw [hEn1_eq]; exact nextEps_spec En
    have hlh_n : lhVal En < En1 :=
      wall_lt_eps_of_mu_lt_nextEps hR hltA_n epEn hNext
        (hmu n (Nat.lt_succ_self n)) epEn1 hkap_lt
    have hwalls_all : ∀ k < n + 1, lhVal (nextEps^[k] α) < nextEps^[k + 1] α := by
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
      · exact hwalls_prev k hlt
      · exact hlh_n
    have hkap_n1 : kappaVal R En1 = En1 := by
      rw [kappaVal_eq_self_iff_eps_walls_lt hR hltA_n1 epEn1]
      intro β hβ epβ
      have hβ_le_En : β ≤ En := by
        by_contra hgt; push Not at hgt
        exact hβ.not_ge (hEn1_eq ▸ nextEps_le_of_lt_eps hgt epβ)
      -- Since `nextEps^[k] α` is strictly increasing, find the least `j ≤ n` with `β ≤ nextEps^[j] α`
      have hex_j : ∃ j ≤ n, β ≤ nextEps^[j] α := ⟨n, le_rfl, hβ_le_En⟩
      let j := Nat.find hex_j
      have hj_spec : j ≤ n ∧ β ≤ nextEps^[j] α := Nat.find_spec hex_j
      have hmono : ∀ a b, a ≤ b → nextEps^[a] α ≤ nextEps^[b] α := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ihs =>
          refine ihs.trans ?_
          rw [Function.iterate_succ_apply']
          exact (lt_nextEps _).le
      rcases eq_or_lt_of_le hj_spec.2 with heq_β | hβ_lt
      · rw [heq_β]
        exact (hwalls_all j (Nat.lt_succ_of_le hj_spec.1)).trans_le
          (hmono (j + 1) (n + 1) (Nat.succ_le_succ hj_spec.1))
      · cases hj0 : j with
        | zero =>
          have hβ_lt_α : β < α := by simpa [hj0] using hβ_lt
          have hstep : lhVal β < kappaVal R α := by
            haveI : Small.{0} (Set.Iio α) := small_Iio α
            have hβ1α : β + 1 < α := (eps_basic epα).2.2.1.add_one_lt hβ_lt_α
            have hle : lhVal (β + 1) ≤ kappaVal R α := by
              rw [← iSup_lhVal_eq_kappaVal_limit hR (eps_basic epα).2.2.1 hαA]
              exact Ordinal.le_iSup (fun ξ : Set.Iio α => lhVal ξ.1) ⟨β + 1, hβ1α⟩
            exact (lhVal_strictMono (lt_add_one β) (hβ1α.trans hαA)).trans_le hle
          exact (hstep.trans hkap0).trans_le (hmono 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
        | succ m =>
          have hm_not : ¬ (m ≤ n ∧ β ≤ nextEps^[m] α) :=
            Nat.find_min hex_j (by omega)
          have hβ_gt_m : nextEps^[m] α < β := lt_of_not_ge fun hle => hm_not ⟨by omega, hle⟩
          have hge : nextEps^[m + 1] α ≤ β := by
            rw [Function.iterate_succ_apply']
            exact nextEps_le_of_lt_eps hβ_gt_m epβ
          exact absurd (hj0 ▸ hβ_lt) (not_lt_of_ge hge)
    have hkap_all : ∀ k, 1 ≤ k → k ≤ n + 1 → kappaVal R (nextEps^[k] α) = nextEps^[k] α := by
      intro k hk1 hkn
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hkn) with hlt | rfl
      · exact hkap_prev k hk1 (Nat.le_of_lt_succ hlt)
      · exact hkap_n1
    have hmin : Min1 (R 1) En1 := hkap_n1 ▸ (kappaVal_spec hR hltA_n1).1
    have hopen : OpenWall R En1 := (min1_iff_openWall hR _).1 hmin
    have hstops : Stops R En1 := stops_of_min1_of_isSuccLimit hR (eps_basic epEn1).2.2.1 hmin
    have hcb : En1 < coreBound := hkap_n1 ▸ kappaVal_lt_coreBound hR hltA_n1
    exact ⟨hwalls_all, hkap_all, hltA_n1, fun _ => ⟨hmin, hopen, hstops, hcb⟩⟩

/-- Specialization of `stops_nextEps_iter_of_mu_lt` to `α₁ = nativeChainIndex 1`
(using `κ(α₁) = α₁ < α₁⁺` unconditionally from `NativeMuFirstLevel`). -/
theorem stops_nextEps_iter_alpha1_of_mu_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hmu : ∀ k < n, muVal R (nextEps^[k] (nativeChainIndex 1)) <
      nextEps^[k + 1] (nativeChainIndex 1)) :
    (∀ k, 1 ≤ k → k ≤ n → kappaVal R (nextEps^[k] (nativeChainIndex 1)) =
      nextEps^[k] (nativeChainIndex 1)) ∧
    (nextEps^[n] (nativeChainIndex 1) < A) ∧
    (1 ≤ n → Min1 (R 1) (nextEps^[n] (nativeChainIndex 1)) ∧
      OpenWall R (nextEps^[n] (nativeChainIndex 1)) ∧
      Stops R (nextEps^[n] (nativeChainIndex 1)) ∧
      nextEps^[n] (nativeChainIndex 1) < coreBound) := by
  have hα₁A : nativeChainIndex 1 < A := nativeChainIndex_lt_A 1
  have epα₁ : (ω : O) ^ nativeChainIndex 1 = nativeChainIndex 1 :=
    (terminal_data_for_native_chain hR 0).1
  obtain ⟨hkapα₁, _, _, _, _⟩ := nativeChainIndex_one_data hR
  have hkap0 : kappaVal R (nativeChainIndex 1) < nextEps (nativeChainIndex 1) :=
    hkapα₁.trans_lt (lt_nextEps _)
  have h := stops_nextEps_iter_of_mu_lt hR hα₁A epα₁ hkap0 n hmu
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

end IteratedNextEpsStops

/-! ### 5. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.val 1 .zero, by decide⟩

theorem r1calc_endpoint_omegaPowOmega :
    R1Calculator.endpoint nOmegaPowOmega.val =
      .oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val) := by
  decide

theorem r1calc_interval_omegaPowOmega_true :
    R1Calculator.intervalCheck nOmegaPowOmega
      ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩ = true := by
  decide

theorem r1calc_interval_omegaPowOmega_false :
    R1Calculator.intervalCheck nOmegaPowOmega
      ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nTwo.val), by decide⟩ = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu

#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.lhVal_lt_eps_opow_succ
#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.kappaVal_le_eps_opow_succ
#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.kappaVal_eq_self_iff_eps_walls_lt
#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.kappaVal_nextEps_eq_opow_succ
#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.kappaVal_nextEps_eq_log_succ
#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.exact_kappa_and_stops_alpha1Plus2
#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.kappaVal_alpha1Plus2_eq_self_iff_log_zero
#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.alpha1Plus2_le_muVal_of_log_pos
#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.stops_nextEps_iter_of_mu_lt
#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.stops_nextEps_iter_alpha1_of_mu_lt
#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.r1calc_endpoint_omegaPowOmega
#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.r1calc_interval_omegaPowOmega_true
#print axioms LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu.r1calc_interval_omegaPowOmega_false
