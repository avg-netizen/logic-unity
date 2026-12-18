import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.AnswerCoreChainFixed
import LogicUnity.CrossRepo.DotWilkenHeightTerminalChainRecursion
import LogicUnity.CrossRepo.DotWilkenHeightUniformChainIndex
import LogicUnity.CrossRepo.RnAnswerCoreReduction
import LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure
import LogicUnity.CrossRepo.RelativeBelowEpsilonCaps
import LogicUnity.CrossRepo.HeightCoreThetaDichotomy
import R1Calculator

/-!
# HEIGHT (`Stops`): Exact `κ(α₁⁺) = α₁⁺ · α₁⁺`, Multiplicative-Power Wall Closure, and `α₁⁺⁺` Dichotomy

Advances `ROADMAP.md` Queue Target 1 (`HEIGHT`, `C = W`, **Stops** priority) and resolves the
open question left in `2026-12-18-0501-height-stops-above-chain3.md` §3 on whether
`kappaVal R (nextEps (nativeChainIndex 1))` stays strictly below `nextEps (nextEps (nativeChainIndex 1))`
or equals it.

## Main Results (all unconditional in pure `R₂`, `hR : presents (· ≤ 2) false R`)

1. **General multiplicative-power wall closure (`lhVal_lt_eps_pow_succ`, `kappaVal_le_eps_pow_succ`):**
   For any epsilon ordinal `E < A` (`ω ^ E = E`) and any `k : ℕ`, if every epsilon ordinal
   `β < E` satisfies `lhVal β < E ^ (k + 1)`, then **every** ordinal `ξ < E` satisfies
   `lhVal ξ < E ^ (k + 1)`, and hence `kappaVal R E ≤ E ^ (k + 1)`.
   - At `k = 0`: `kappaVal_eq_self_iff_eps_walls_lt` (`kappaVal R E = E ↔ ∀ β < E, ω ^ β = β → lhVal β < E`).
   - At `k = 1`: `kappaVal_nextEps_eq_mul_self` — whenever `α < A` is an epsilon ordinal with
     earlier epsilon walls `< nextEps α * nextEps α` and `nextEps α ≤ lhVal α < nextEps α * nextEps α`,
     we get the **exact** value `kappaVal R (nextEps α) = nextEps α * nextEps α` together with
     `Min1`, `OpenWall`, and `Stops` at `nextEps α * nextEps α`.

2. **Exact unconditional evaluation at `α₁⁺ := nextEps (nativeChainIndex 1)`:**
   - `lhVal_nativeChainIndex_one_eq`: `lhVal α₁ = α₁⁺ * (ω + 1) = chainValue 3`.
   - `lhVal_lt_alpha1Plus_mul_self`: `∀ ξ < α₁⁺, lhVal ξ < α₁⁺ * α₁⁺`.
   - `kappaVal_alpha1Plus_eq`: **`kappaVal R α₁⁺ = α₁⁺ * α₁⁺`** (strictly below `α₁⁺⁺ := nextEps α₁⁺`).
   - `stops_alpha1Plus_mul_self`: `chainValue 3 < α₁⁺ * α₁⁺ < α₁⁺⁺ < A ≤ coreBound`,
     `Min1 (R 1) (α₁⁺ * α₁⁺)`, `OpenWall R (α₁⁺ * α₁⁺)`, and `Stops R (α₁⁺ * α₁⁺)`.

3. **Unconditional `α₁⁺⁺` `κ`-fixedness / `μ`-growth dichotomy (`alpha1Plus2_kappa_mu_dichotomy`):**
   - `kappaVal_alpha1Plus2_eq_self_iff`: `kappaVal R α₁⁺⁺ = α₁⁺⁺ ↔ lhVal α₁⁺ < α₁⁺⁺`.
   - `stops_alpha1Plus2_of_mu_lt`: if `muVal R α₁⁺ < α₁⁺⁺`, then `lhVal α₁⁺ < α₁⁺⁺`,
     `kappaVal R α₁⁺⁺ = α₁⁺⁺` (a new `κ`-fixed point strictly above `chainValue 3` and `α₁⁺ * α₁⁺`),
     `Min1 (R 1) α₁⁺⁺`, `OpenWall R α₁⁺⁺`, `Stops R α₁⁺⁺`, and `α₁⁺⁺ < coreBound`.
   - `alpha1Plus2_kappa_mu_dichotomy`: unconditionally, either
     `kappaVal R α₁⁺⁺ = α₁⁺⁺ ∧ Min1 (R 1) α₁⁺⁺ ∧ OpenWall R α₁⁺⁺ ∧ Stops R α₁⁺⁺`
     or `α₁⁺⁺ ≤ muVal R α₁⁺`.

4. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus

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
  (kappaVal kappaVal_spec kappaVal_lt_coreBound le_kappaVal
   lhVal lhVal_zero lhVal_add lhVal_strictMono iSup_lhVal_eq_kappaVal_limit)
open LogicUnity.CrossRepo.RnCarlsonRecurrence
  (isSuccLimit_omega0_opow exists_add_opow_last)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnAnswerCoreReduction (lhVal_opow_le answer_le_coreBound)
open LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure (lhVal_mul_le canonicalAnswer_two_mul_lt)
open LogicUnity.CrossRepo.RelativeBelowEpsilonCaps (wall_lt_eps_of_mu_lt_nextEps)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_of_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)

/-! ### 1. Basic epsilon-power arithmetic and closure of `A` under `nextEps` -/

section Helpers

/-- `A = canonicalAnswer 2` is closed under `nextEps`. -/
theorem nextEps_lt_A {R : Rows} (hR : presents (· ≤ 2) false R) {x : O} (hx : x < A) :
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

/-- For an epsilon ordinal `E` (`ω ^ E = E`) and `n : ℕ`, `E ^ n = ω ^ (E * n)`. -/
private theorem eps_pow_eq_omega0_opow {E : O} (ep : (ω : O) ^ E = E) :
    ∀ n : ℕ, E ^ n = (ω : O) ^ (E * (n : O))
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, eps_pow_eq_omega0_opow ep n, Nat.cast_succ, mul_add_one,
      Ordinal.opow_add, ep]

/-- For an epsilon ordinal `E` and `n : ℕ`, `1 ≤ E ^ n`. -/
private theorem one_le_eps_pow {E : O} (ep : (ω : O) ^ E = E) :
    ∀ n : ℕ, (1 : O) ≤ E ^ n
  | 0 => by simp
  | n + 1 => by
    have h1 : (1 : O) ≤ E := (eps_basic ep).1.le
    rw [pow_succ]
    calc (1 : O) = 1 * 1 := (mul_one 1).symm
      _ ≤ E ^ n * E := mul_le_mul' (one_le_eps_pow ep n) h1

/-- For an epsilon ordinal `E` and `k : ℕ`, `E ^ (k + 1)` is additively principal. -/
private theorem isPrincipal_add_eps_pow_succ {E : O} (ep : (ω : O) ^ E = E) (k : ℕ) :
    IsPrincipal (· + ·) (E ^ (k + 1)) := by
  rw [eps_pow_eq_omega0_opow ep (k + 1)]
  exact Ordinal.isPrincipal_add_omega0_opow (E * ((k + 1 : ℕ) : O))

/-- Any ordinal `< E ^ (k + 1)` lies strictly below `E ^ k * c` for some `c < E`. -/
private theorem exists_lt_eps_pow_mul {E : O} (ep : (ω : O) ^ E = E) (k : ℕ)
    {x : O} (hx : x < E ^ (k + 1)) : ∃ c < E, x < E ^ k * c := by
  have hEkpos : (0 : O) < E ^ k := zero_lt_one.trans_le (one_le_eps_pow ep k)
  have hlim : Order.IsSuccLimit E := (eps_basic ep).2.2.1
  by_contra hall
  push Not at hall
  have hle : E ^ k * E ≤ x :=
    (Order.isNormal_iff.1 (Ordinal.isNormal_mul_right hEkpos)).2 E hlim x hall
  rw [← pow_succ] at hle
  exact hx.not_ge hle

end Helpers

/-! ### 2. General multiplicative-power wall closure and exact `κ`-jump at `nextEps` -/

section MultiplicativePowerClosure

/-- **General multiplicative-power wall closure (`lhVal`):**
if `E < A` is an epsilon ordinal (`ω ^ E = E`), `k : ℕ`, and every epsilon ordinal `β < E`
satisfies `lhVal β < E ^ (k + 1)`, then **every** ordinal `ξ < E` satisfies
`lhVal ξ < E ^ (k + 1)`. -/
theorem lhVal_lt_eps_pow_succ {E : O} (hEA : E < A) (ep : (ω : O) ^ E = E) (k : ℕ)
    (heps : ∀ β < E, (ω : O) ^ β = β → lhVal β < E ^ (k + 1)) :
    ∀ ξ < E, lhVal ξ < E ^ (k + 1) := by
  obtain ⟨_, _, hlim, _, hmul, _, h2⟩ := eps_basic ep
  have hadd : IsPrincipal (· + ·) (E ^ (k + 1)) := isPrincipal_add_eps_pow_succ ep k
  have hEk1 : (1 : O) ≤ E ^ k := one_le_eps_pow ep k
  have hEkpos : (0 : O) < E ^ k := zero_lt_one.trans_le hEk1
  have hEkp1pos : (0 : O) < E ^ (k + 1) := zero_lt_one.trans_le (one_le_eps_pow ep (k + 1))
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hξE
    rcases eq_or_ne ξ 0 with rfl | hξ0
    · simpa [lhVal_zero] using hEkp1pos
    by_cases hξep : (ω : O) ^ ξ = ξ
    · exact heps ξ hξE hξep
    · obtain ⟨γ, β, hξeq, hpow_le⟩ := exists_add_opow_last ξ (pos_iff_ne_zero.2 hξ0)
      rcases lt_or_eq_of_le hpow_le with hpow_lt | hpow_eq
      · -- Proper additive decomposition `ξ = γ + ω ^ β` with both summands `< ξ`.
        have hγ_lt : γ < ξ := by
          have hpow_pos : (0 : O) < (ω : O) ^ β := Ordinal.opow_pos β Ordinal.omega0_pos
          have hlt : γ + 0 < γ + (ω : O) ^ β := (add_lt_add_iff_left γ).2 hpow_pos
          simpa [hξeq] using hlt
        have hγA : γ < A := (hγ_lt.trans hξE).trans hEA
        have hpowA : (ω : O) ^ β < A := (hpow_lt.trans hξE).trans hEA
        rw [hξeq, lhVal_add hγA hpowA]
        exact hadd (ih γ hγ_lt (hγ_lt.trans hξE)) (ih ((ω : O) ^ β) hpow_lt (hpow_lt.trans hξE))
      · -- Additively principal non-epsilon `ξ = ω ^ β`, so `β < ξ`.
        have hβ_lt : β < ξ := by
          have hle : β ≤ ξ := (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans_eq hpow_eq
          refine lt_of_le_of_ne hle ?_
          intro hEq
          rw [hEq] at hpow_eq
          exact hξep hpow_eq
        have hlhβ : lhVal β < E ^ (k + 1) := ih β hβ_lt (hβ_lt.trans hξE)
        obtain ⟨c, hcE, hlhβ_lt⟩ := exists_lt_eps_pow_mul ep k hlhβ
        have hc1E : c + 1 < E := hlim.add_one_lt hcE
        let M : O := E ^ k * (c + 1)
        have hM1 : (1 : O) ≤ M := by
          calc (1 : O) = 1 * 1 := (mul_one 1).symm
            _ ≤ E ^ k * (c + 1) := mul_le_mul' hEk1 le_add_self
        have hlhβ_le : lhVal β ≤ M :=
          hlhβ_lt.le.trans (mul_le_mul_right (Order.le_succ c) (E ^ k))
        have hpowA : (ω : O) ^ β < A := hpow_eq.symm ▸ (hξE.trans hEA)
        have hbound := lhVal_opow_le hM1 β hpowA hlhβ_le
        rw [← hpow_eq]
        calc lhVal ((ω : O) ^ β)
            ≤ M * (ω : O) ^ β * 2 := hbound
          _ = E ^ k * ((c + 1) * (ω : O) ^ β * 2) := by
              simp only [M, mul_assoc]
          _ < E ^ k * E := by
              have hprod : (c + 1) * (ω : O) ^ β * 2 < E :=
                hmul (hmul hc1E (hpow_eq.symm ▸ hξE)) h2
              exact (Ordinal.isNormal_mul_right hEkpos).strictMono hprod
          _ = E ^ (k + 1) := (pow_succ E k).symm

/-- **General multiplicative-power `κ` upper bound:**
if `E < A` is an epsilon ordinal (`ω ^ E = E`), `k : ℕ`, and every epsilon ordinal `β < E`
satisfies `lhVal β < E ^ (k + 1)`, then `kappaVal R E ≤ E ^ (k + 1)`. -/
theorem kappaVal_le_eps_pow_succ {R : Rows} (hR : presents (· ≤ 2) false R)
    {E : O} (hEA : E < A) (ep : (ω : O) ^ E = E) (k : ℕ)
    (heps : ∀ β < E, (ω : O) ^ β = β → lhVal β < E ^ (k + 1)) :
    kappaVal R E ≤ E ^ (k + 1) := by
  have hlim : Order.IsSuccLimit E := (eps_basic ep).2.2.1
  haveI : Small.{0} (Set.Iio E) := small_Iio E
  rw [← iSup_lhVal_eq_kappaVal_limit hR hlim hEA]
  exact Ordinal.iSup_le fun ξ => (lhVal_lt_eps_pow_succ hEA ep k heps ξ.1 ξ.2).le

/-- **Exact `κ`-fixedness criterion at any epsilon ordinal `E < A`** (`k = 0` case):
`kappaVal R E = E` iff every earlier epsilon ordinal `β < E` has `lhVal β < E`. -/
theorem kappaVal_eq_self_iff_eps_walls_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    {E : O} (hEA : E < A) (ep : (ω : O) ^ E = E) :
    kappaVal R E = E ↔ ∀ β < E, (ω : O) ^ β = β → lhVal β < E := by
  constructor
  · intro hkap β hβE _
    have hlim : Order.IsSuccLimit E := (eps_basic ep).2.2.1
    haveI : Small.{0} (Set.Iio E) := small_Iio E
    have hβ1E : β + 1 < E := hlim.add_one_lt hβE
    calc lhVal β
        < lhVal (β + 1) := lhVal_strictMono (Order.lt_succ β) (hβ1E.trans hEA)
      _ ≤ ⨆ ξ : Set.Iio E, lhVal ξ.1 := Ordinal.le_iSup (fun ξ : Set.Iio E => lhVal ξ.1) ⟨β + 1, hβ1E⟩
      _ = kappaVal R E := iSup_lhVal_eq_kappaVal_limit hR hlim hEA
      _ = E := hkap
  · intro heps
    apply le_antisymm
    · simpa [pow_one] using kappaVal_le_eps_pow_succ hR hEA ep 0 (by simpa [pow_one] using heps)
    · exact le_kappaVal hR hEA

/-- **General exact `κ`-jump theorem at `nextEps α`** (`k = 1` case):
for any epsilon ordinal `α < A` whose earlier epsilon walls stay below `nextEps α * nextEps α`
and whose own wall satisfies `nextEps α ≤ lhVal α < nextEps α * nextEps α`, we obtain
unconditionally:
- `∀ ξ < nextEps α, lhVal ξ < nextEps α * nextEps α`,
- `kappaVal R (nextEps α) = nextEps α * nextEps α`,
- `Min1 (R 1) (nextEps α * nextEps α)`, `OpenWall R (nextEps α * nextEps α)`,
  `Stops R (nextEps α * nextEps α)`, and `nextEps α * nextEps α < coreBound`. -/
theorem kappaVal_nextEps_eq_mul_self {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α)
    (hprev : ∀ β < α, (ω : O) ^ β = β → lhVal β < nextEps α * nextEps α)
    (hlo : nextEps α ≤ lhVal α) (hhi : lhVal α < nextEps α * nextEps α) :
    let E := nextEps α
    (∀ ξ < E, lhVal ξ < E * E) ∧
      kappaVal R E = E * E ∧
      Min1 (R 1) (E * E) ∧ OpenWall R (E * E) ∧ Stops R (E * E) ∧ E * E < coreBound := by
  let E := nextEps α
  have hEA : E < A := nextEps_lt_A hR hαA
  have epE : (ω : O) ^ E = E := nextEps_isEps α
  have hαE : α < E := lt_nextEps α
  obtain ⟨_, hE0, hElim, _, hEmul, _, _⟩ := eps_basic epE
  have heps : ∀ β < E, (ω : O) ^ β = β → lhVal β < E ^ 2 := by
    intro β hβE epβ
    have hβα : β ≤ α := by
      by_contra hlt
      push Not at hlt
      exact hβE.not_ge (nextEps_le_of_lt_eps hlt epβ)
    rw [sq]
    rcases lt_or_eq_of_le hβα with hlt | rfl
    · exact hprev β hlt epβ
    · exact hhi
  have hwalls : ∀ ξ < E, lhVal ξ < E * E := by
    intro ξ hξE
    simpa [sq] using lhVal_lt_eps_pow_succ hEA epE 1 heps ξ hξE
  have hupper : kappaVal R E ≤ E * E := by
    simpa [sq] using kappaVal_le_eps_pow_succ hR hEA epE 1 heps
  have hlower : E * E ≤ kappaVal R E := by
    haveI : Small.{0} (Set.Iio E) := small_Iio E
    rw [← iSup_lhVal_eq_kappaVal_limit hR hElim hEA]
    refine (Order.isNormal_iff.1 (Ordinal.isNormal_mul_right hE0)).2 E hElim _ fun γ hγE => ?_
    have hαγE : α * γ < E := hEmul hαE hγE
    calc E * γ
        ≤ lhVal α * γ := mul_le_mul_left hlo γ
      _ ≤ lhVal (α * γ) := lhVal_mul_le hαA (hγE.trans hEA)
      _ ≤ ⨆ ξ : Set.Iio E, lhVal ξ.1 :=
          Ordinal.le_iSup (fun ξ : Set.Iio E => lhVal ξ.1) ⟨α * γ, hαγE⟩
  have hkap : kappaVal R E = E * E := le_antisymm hupper hlower
  have hmin : Min1 (R 1) (E * E) := hkap ▸ (kappaVal_spec hR hEA).1
  have hopen : OpenWall R (E * E) := (min1_iff_openWall hR _).1 hmin
  have hlimEE : Order.IsSuccLimit (E * E) := Ordinal.isSuccLimit_mul_right hE0 hElim
  have hstops : Stops R (E * E) := stops_of_min1_of_isSuccLimit hR hlimEE hmin
  have hcb : E * E < coreBound := hkap ▸ kappaVal_lt_coreBound hR hEA
  exact ⟨hwalls, hkap, hmin, hopen, hstops, hcb⟩

end MultiplicativePowerClosure

/-! ### 3. Exact unconditional evaluation at `α₁⁺ = nextEps (nativeChainIndex 1)` -/

section Alpha1PlusExact

/-- Exact simplified form of `lhVal (nativeChainIndex 1)`:
`lhVal α₁ = α₁⁺ * (ω + 1) = chainValue 3`. -/
theorem lhVal_nativeChainIndex_one_eq {R : Rows} (hR : presents (· ≤ 2) false R) :
    lhVal (nativeChainIndex 1) = nextEps (nativeChainIndex 1) * (ω + 1) ∧
      lhVal (nativeChainIndex 1) = chainValue 3 := by
  obtain ⟨_, _, _, _, hlh⟩ := nativeChainIndex_one_data hR
  have h1ω : (1 : O) + ω = ω := by simp
  have hsimp : nextEps (nativeChainIndex 1) + nextEps (nativeChainIndex 1) * (ω + 1) =
      nextEps (nativeChainIndex 1) * (ω + 1) := by
    calc nextEps (nativeChainIndex 1) + nextEps (nativeChainIndex 1) * (ω + 1)
        = nextEps (nativeChainIndex 1) * 1 + nextEps (nativeChainIndex 1) * (ω + 1) := by
            rw [mul_one]
      _ = nextEps (nativeChainIndex 1) * (1 + (ω + 1)) := (mul_add _ _ _).symm
      _ = nextEps (nativeChainIndex 1) * ((1 + ω) + 1) := by rw [add_assoc]
      _ = nextEps (nativeChainIndex 1) * (ω + 1) := by rw [h1ω]
  have heq : lhVal (nativeChainIndex 1) = nextEps (nativeChainIndex 1) * (ω + 1) :=
    hlh.trans hsimp
  exact ⟨heq, heq.trans (chainValue_three hR).symm⟩

/-- **Exact unconditional evaluation at `α₁⁺ := nextEps (nativeChainIndex 1)`:**
resolves the open question from `2026-12-18-0501-height-stops-above-chain3.md` §3:
- `∀ ξ < α₁⁺, lhVal ξ < α₁⁺ * α₁⁺`,
- **`kappaVal R α₁⁺ = α₁⁺ * α₁⁺`**,
- `chainValue 3 < α₁⁺ * α₁⁺ < α₁⁺⁺ < A ≤ coreBound`,
- `Min1 (R 1) (α₁⁺ * α₁⁺)`, `OpenWall R (α₁⁺ * α₁⁺)`, and `Stops R (α₁⁺ * α₁⁺)`. -/
theorem exact_kappa_and_stops_alpha1Plus {R : Rows} (hR : presents (· ≤ 2) false R) :
    let a1 := nativeChainIndex 1
    let a1Plus := nextEps a1
    let a1Plus2 := nextEps a1Plus
    (∀ ξ < a1Plus, lhVal ξ < a1Plus * a1Plus) ∧
      kappaVal R a1Plus = a1Plus * a1Plus ∧
      chainValue 3 < a1Plus * a1Plus ∧
      a1Plus * a1Plus < a1Plus2 ∧
      a1Plus2 < A ∧
      A ≤ coreBound ∧
      Min1 (R 1) (a1Plus * a1Plus) ∧
      OpenWall R (a1Plus * a1Plus) ∧
      Stops R (a1Plus * a1Plus) := by
  let a1 := nativeChainIndex 1
  let a1Plus := nextEps a1
  let a1Plus2 := nextEps a1Plus
  have hα₁A : a1 < A := nativeChainIndex_lt_A 1
  have epα₁ : (ω : O) ^ a1 = a1 := (terminal_data_for_native_chain hR 0).1
  obtain ⟨hkapα₁, _, _, _, _⟩ := nativeChainIndex_one_data hR
  obtain ⟨hlhα₁, _⟩ := lhVal_nativeChainIndex_one_eq hR
  have hα₁lt : a1 < a1Plus := lt_nextEps a1
  have ep1 : (ω : O) ^ a1Plus = a1Plus := nextEps_isEps a1
  obtain ⟨h1_1, h0_1, hlim1, _, _, hω1, _⟩ := eps_basic ep1
  have ha1PlusA : a1Plus < A := nextEps_lt_A hR hα₁A
  have ha1Plus2A : a1Plus2 < A := nextEps_lt_A hR ha1PlusA
  have hprev : ∀ β < a1, (ω : O) ^ β = β → lhVal β < a1Plus * a1Plus := by
    intro β hβα₁ epβ
    have hlhβ : lhVal β < a1 := (kappaVal_eq_self_iff_eps_walls_lt hR hα₁A epα₁).1 hkapα₁ β hβα₁ epβ
    have hlt1 : a1 < a1Plus * a1Plus :=
      hα₁lt.trans_le (by simpa [mul_one] using mul_le_mul_right h1_1.le a1Plus)
    exact hlhβ.trans hlt1
  have hlo : a1Plus ≤ lhVal a1 := by
    rw [hlhα₁]
    have h1le : (1 : O) ≤ ω + 1 :=
      le_trans Ordinal.one_lt_omega0.le le_self_add
    simpa [mul_one] using mul_le_mul_right h1le a1Plus
  have hω1lt : (ω : O) + 1 < a1Plus := hlim1.add_one_lt hω1
  have hhi : lhVal a1 < a1Plus * a1Plus := by
    rw [hlhα₁]
    exact (Ordinal.isNormal_mul_right h0_1).strictMono hω1lt
  obtain ⟨hwalls, hkap, hmin, hopen, hstops, _⟩ :=
    kappaVal_nextEps_eq_mul_self hR hα₁A epα₁ hprev hlo hhi
  have hc3_lt : chainValue 3 < a1Plus * a1Plus := by
    rw [chainValue_three hR]
    exact (Ordinal.isNormal_mul_right h0_1).strictMono hω1lt
  have hsq_lt : a1Plus * a1Plus < a1Plus2 := by
    have ep2 : (ω : O) ^ a1Plus2 = a1Plus2 := nextEps_isEps a1Plus
    exact (eps_basic ep2).2.2.2.2.1 (lt_nextEps a1Plus) (lt_nextEps a1Plus)
  exact ⟨hwalls, hkap, hc3_lt, hsq_lt, ha1Plus2A, answer_le_coreBound, hmin, hopen, hstops⟩

end Alpha1PlusExact

/-! ### 4. Unconditional `α₁⁺⁺` `κ`-fixedness / `μ`-growth dichotomy -/

section Alpha1Plus2Dichotomy

/-- **Exact equivalence at `α₁⁺⁺ := nextEps (nextEps (nativeChainIndex 1))`:**
`kappaVal R α₁⁺⁺ = α₁⁺⁺` iff `lhVal α₁⁺ < α₁⁺⁺`. -/
theorem kappaVal_alpha1Plus2_eq_self_iff {R : Rows} (hR : presents (· ≤ 2) false R) :
    let a1Plus := nextEps (nativeChainIndex 1)
    let a1Plus2 := nextEps a1Plus
    kappaVal R a1Plus2 = a1Plus2 ↔ lhVal a1Plus < a1Plus2 := by
  let a1Plus := nextEps (nativeChainIndex 1)
  let a1Plus2 := nextEps a1Plus
  obtain ⟨hwalls, _, _, hsq_lt, ha1Plus2A, _, _, _, _⟩ := exact_kappa_and_stops_alpha1Plus hR
  have ep1 : (ω : O) ^ a1Plus = a1Plus := nextEps_isEps (nativeChainIndex 1)
  have ep2 : (ω : O) ^ a1Plus2 = a1Plus2 := nextEps_isEps a1Plus
  dsimp only
  rw [kappaVal_eq_self_iff_eps_walls_lt hR ha1Plus2A ep2]
  constructor
  · intro hall
    exact hall a1Plus (lt_nextEps a1Plus) ep1
  · intro h1 β hβ2 epβ
    have hβle : β ≤ a1Plus := by
      by_contra hlt
      push Not at hlt
      exact hβ2.not_ge (nextEps_le_of_lt_eps hlt epβ)
    rcases lt_or_eq_of_le hβle with hlt | rfl
    · exact (hwalls β hlt).trans hsq_lt
    · exact h1

/-- If `muVal R α₁⁺ < α₁⁺⁺`, then `α₁⁺⁺` is unconditionally a new `κ`-fixed point,
`Min1`, `OpenWall`, and `Stops` witness strictly above `chainValue 3` and `α₁⁺ * α₁⁺`. -/
theorem stops_alpha1Plus2_of_mu_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    (hμ : muVal R (nextEps (nativeChainIndex 1)) < nextEps (nextEps (nativeChainIndex 1))) :
    let a1Plus := nextEps (nativeChainIndex 1)
    let a1Plus2 := nextEps a1Plus
    lhVal a1Plus < a1Plus2 ∧
      kappaVal R a1Plus2 = a1Plus2 ∧
      Min1 (R 1) a1Plus2 ∧
      OpenWall R a1Plus2 ∧
      Stops R a1Plus2 ∧
      a1Plus2 < coreBound := by
  let a1Plus := nextEps (nativeChainIndex 1)
  let a1Plus2 := nextEps a1Plus
  obtain ⟨_, hkap1, _, hsq_lt, ha1Plus2A, _, _, _, _⟩ := exact_kappa_and_stops_alpha1Plus hR
  have ha1PlusA : a1Plus < A := (lt_nextEps a1Plus).trans ha1Plus2A
  have ep1 : (ω : O) ^ a1Plus = a1Plus := nextEps_isEps (nativeChainIndex 1)
  have ep2 : (ω : O) ^ a1Plus2 = a1Plus2 := nextEps_isEps a1Plus
  have hkap_lt : kappaVal R a1Plus < a1Plus2 := hkap1.symm ▸ hsq_lt
  have hlh1 : lhVal a1Plus < a1Plus2 :=
    wall_lt_eps_of_mu_lt_nextEps hR ha1PlusA ep1 (nextEps_spec a1Plus) hμ ep2 hkap_lt
  have hkap2 : kappaVal R a1Plus2 = a1Plus2 :=
    (kappaVal_alpha1Plus2_eq_self_iff hR).2 hlh1
  have hmin2 : Min1 (R 1) a1Plus2 := hkap2 ▸ (kappaVal_spec hR ha1Plus2A).1
  have hopen2 : OpenWall R a1Plus2 := (min1_iff_openWall hR _).1 hmin2
  have hlim2 : Order.IsSuccLimit a1Plus2 := (eps_basic ep2).2.2.1
  have hstops2 : Stops R a1Plus2 := stops_of_min1_of_isSuccLimit hR hlim2 hmin2
  have hcb2 : a1Plus2 < coreBound := hkap2 ▸ kappaVal_lt_coreBound hR ha1Plus2A
  exact ⟨hlh1, hkap2, hmin2, hopen2, hstops2, hcb2⟩

/-- **Unconditional `α₁⁺⁺` `κ`-fixedness / `μ`-growth dichotomy:**
either `α₁⁺⁺` is a new `κ`-fixed point with `Stops R α₁⁺⁺` (and `lhVal α₁⁺ < α₁⁺⁺`),
or `α₁⁺⁺ ≤ muVal R α₁⁺` (so `α₁⁺` is a second epsilon index whose `μ` reaches its
next epsilon number). -/
theorem alpha1Plus2_kappa_mu_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R) :
    let a1Plus := nextEps (nativeChainIndex 1)
    let a1Plus2 := nextEps a1Plus
    (lhVal a1Plus < a1Plus2 ∧ kappaVal R a1Plus2 = a1Plus2 ∧
      Min1 (R 1) a1Plus2 ∧ OpenWall R a1Plus2 ∧ Stops R a1Plus2 ∧ a1Plus2 < coreBound) ∨
      a1Plus2 ≤ muVal R a1Plus := by
  by_cases hμ : muVal R (nextEps (nativeChainIndex 1)) < nextEps (nextEps (nativeChainIndex 1))
  · exact Or.inl (stops_alpha1Plus2_of_mu_lt hR hμ)
  · exact Or.inr (not_lt.1 hμ)

end Alpha1Plus2Dichotomy

/-! ### 5. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.val 1 .zero, by decide⟩
private def nOmegaPowOmegaPlus1 : NONote := ⟨.oadd nOmegaPlus1.val 1 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ ω) = ω ^ ω + ω + 1`. -/
theorem r1calc_endpoint_omegaPowOmega :
    endpoint nOmegaPowOmega.val = .oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val) := by decide

/-- Below `ε₀`: `ω ^ ω + ω + 1` lies inside the `≤₁`-interval of `ω ^ ω`. -/
theorem r1calc_interval_omegaPowOmega_at_wall :
    intervalCheck nOmegaPowOmega
      ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩ = true := by decide

/-- Below `ε₀`: `ω ^ ω + ω + 2` is strictly past the wall of `ω ^ ω`. -/
theorem r1calc_interval_omegaPowOmega_past_wall :
    intervalCheck nOmegaPowOmega
      ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nTwo.val), by decide⟩ = false := by decide

/-- Below `ε₀`: `endpoint (ω ^ (ω + 1)) = ω ^ (ω + 1) + ω + 2`. -/
theorem r1calc_endpoint_omegaPowOmegaPlus1 :
    endpoint nOmegaPowOmegaPlus1.val =
      .oadd nOmegaPlus1.val 1 (.oadd nOne.val 1 nTwo.val) := by decide

/-- Below `ε₀`: `ω ^ (ω + 1) + ω + 2` lies inside the `≤₁`-interval of `ω ^ (ω + 1)`. -/
theorem r1calc_interval_omegaPowOmegaPlus1_at_wall :
    intervalCheck nOmegaPowOmegaPlus1
      ⟨.oadd nOmegaPlus1.val 1 (.oadd nOne.val 1 nTwo.val), by decide⟩ = true := by decide

/-- Below `ε₀`: `ω ^ (ω + 1) + ω + 3` is strictly past the wall of `ω ^ (ω + 1)`. -/
theorem r1calc_interval_omegaPowOmegaPlus1_past_wall :
    intervalCheck nOmegaPowOmegaPlus1
      ⟨.oadd nOmegaPlus1.val 1 (.oadd nOne.val 1 (.oadd .zero 3 .zero)), by decide⟩ =
        false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus

#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.nextEps_lt_A
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.lhVal_lt_eps_pow_succ
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.kappaVal_le_eps_pow_succ
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.kappaVal_eq_self_iff_eps_walls_lt
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.kappaVal_nextEps_eq_mul_self
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.lhVal_nativeChainIndex_one_eq
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.exact_kappa_and_stops_alpha1Plus
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.kappaVal_alpha1Plus2_eq_self_iff
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.stops_alpha1Plus2_of_mu_lt
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.alpha1Plus2_kappa_mu_dichotomy
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.r1calc_endpoint_omegaPowOmega
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.r1calc_interval_omegaPowOmega_at_wall
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.r1calc_interval_omegaPowOmega_past_wall
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.r1calc_endpoint_omegaPowOmegaPlus1
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.r1calc_interval_omegaPowOmegaPlus1_at_wall
#print axioms LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus.r1calc_interval_omegaPowOmegaPlus1_past_wall
