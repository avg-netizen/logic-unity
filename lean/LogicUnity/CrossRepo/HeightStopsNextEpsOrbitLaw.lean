import LogicUnity.CrossRepo.HeightStopsSmallMuClosure
import LogicUnity.CrossRepo.HeightStopsNextEpsTower
import LogicUnity.CrossRepo.HeightStopsBandPowerLaw
import LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
import LogicUnity.CrossRepo.HeightStopsChainTower
import LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge
import LogicUnity.CrossRepo.HeightRichChain3Tower
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
import LogicUnity.CrossRepo.DotWilkenBridgeSquareThreshold
import R1Calculator

/-!
# HEIGHT (`Stops`): Unconditional Exact `nextEps`-Orbit Multiplicative Law,
`nextEpsLimit` `κ`-Formula & `Stops` Equivalence, All-Level `nativeChainIndex` Orbit Tower,
and `nextEpsLimit`-Closure of Wilken's Tower

Advances `ROADMAP.md` Queue #1 (`HEIGHT`, `C = W`, **Stops** priority) unconditionally
in pure `R₂` (`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`:

1. **Unconditional exact `nextEps`-orbit multiplicative & `Ordinal.log` law (every epsilon `α < A`):**
   Removing the `kappaVal R (nextEps α) < nextEps (nextEps α)` hypothesis from
   `HeightStopsNextEpsTower` via `DotWilkenBridgeNativeMu.pureMu_eq_omega_at_nextEps`:
   - `kappaVal_nextEps_iter_eq_lhVal_mul`: for **every** epsilon `α < A` and **every** `k : ℕ`,
     **`kappaVal R (nextEps^[k + 1] α) = lhVal α * nextEps^[k + 1] α`**,
     with `Min1 (R 1)`, `OpenWall R`, `Stops R`, and `< coreBound`.
   - `lhVal_nextEps_iter_lt_lhVal_mul_sq`: for every epsilon `α < A` and `k : ℕ`,
     `lhVal (nextEps^[k + 1] α) < lhVal α * (nextEps^[k + 1] α * nextEps^[k + 1] α)`
     and `lhVal (nextEps^[k + 1] α) < lhVal α * nextEps^[k + 2] α`.
   - `log_nextEps_iter_lhVal_eq`: for every epsilon `α < A` and `k : ℕ`,
     `Ordinal.log (nextEps^[k + 2] α) (lhVal (nextEps^[k + 1] α)) = Ordinal.log (nextEps^[k + 2] α) (lhVal α)`,
     and `kappaVal R (nextEps^[k + 1] α) = (nextEps^[k + 1] α) ^ (Ordinal.log (nextEps^[k + 1] α) (lhVal α) + 1)`.

2. **Unconditional exact `nextEpsLimit` `κ`-formula and `κ`-fixity / `TerminalCapClosed` / `Stops` equivalences:**
   - `kappaVal_nextEpsLimit_eq_lhVal_mul`: for **every** epsilon `α < A`,
     **`kappaVal R (nextEpsLimit α) = lhVal α * nextEpsLimit α`**,
     with `Min1 (R 1)`, `OpenWall R`, `Stops R`, and `< coreBound`.
   - `kappaVal_nextEpsLimit_eq_self_tfae`: for every epsilon `α < A`, letting `L := nextEpsLimit α`,
     the following five conditions are unconditionally equivalent:
     (a) `kappaVal R L = L`,
     (b) `lhVal α < L`,
     (c) `∃ k : ℕ, lhVal α < nextEps^[k + 1] α`,
     (d) `∃ k : ℕ, kappaVal R (nextEps^[k + 1] α) = nextEps^[k + 1] α`,
     (e) `TerminalCapClosed R L`.
   - `stops_nextEps_iter_iff_of_kappa_lt` & `stops_nextEpsLimit_iff_of_kappa_lt`:
     whenever `kappaVal R α < nextEps^[k + 1] α` (resp. `kappaVal R α < nextEpsLimit α`),
     in particular whenever `kappaVal R α = α`, `Stops R` holds at `nextEps^[k + 1] α`
     (resp. `nextEpsLimit α`) **iff** `lhVal α` lies strictly below it; otherwise it falls inside
     the component `Stops`-gap `(kappaVal R α, lhVal α]`.

3. **Unconditional all-level `nativeChainIndex n` orbit & `nextEpsLimit` `Stops` tower (`n : ℕ`):**
   - `kappaVal_nextEps_iter_nativeChainIndex_eq`: for every `n, k : ℕ`,
     `kappaVal R (nextEps^[k + 1] (nativeChainIndex n)) = chainValue (n + 2) * nextEps^[k + 1] (nativeChainIndex n)`,
     with `Min1`, `OpenWall`, `Stops`, `< coreBound`.
   - `kappaVal_nextEpsLimit_nativeChainIndex_eq` & `iSup_chainValue_mul_nextEpsLimit_eq_coreBound`:
     for every `n : ℕ`, `kappaVal R (nextEpsLimit (nativeChainIndex n)) = chainValue (n + 2) * nextEpsLimit (nativeChainIndex n)`
     (`Min1`, `OpenWall`, `Stops`, `< coreBound`), with supremum `coreBound`.
   - `nativeChainIndex_nextEpsLimit_tfae` & `nativeChainIndex_nextEpsLimit_of_chainValue_lt_limit`:
     exact iff characterization of `κ`-fixity / `TerminalCapClosed` at `nextEpsLimit (nativeChainIndex n)`,
     generalizing `HeightStopsNextEpsTower.nativeChainIndex_nextEpsLimit_of_chainValue_lt` from the
     two-step hypothesis `chainValue (n + 2) < nextEps^[2] (nativeChainIndex n)` to the exact
     necessary-and-sufficient condition `chainValue (n + 2) < nextEpsLimit (nativeChainIndex n)`.

4. **`nextEpsLimit`-closure of Wilken's tower levels `towerID (m + 2)` and `oneInf stdΩ`:**
   - `nextEpsLimit_lt_towerID_succ_succ`: `∀ m : ℕ, ∀ α < towerID (m + 2), nextEpsLimit α < towerID (m + 2)`.
   - `nextEpsLimit_lt_oneInf`: `∀ α < oneInf stdΩ, nextEpsLimit α < oneInf stdΩ`.
   - `terminalCapClosed_iff_forall_eps_kappaVal_nextEpsLimit_lt`: for any `IsEpsLimit L ≤ A`
     closed under `nextEpsLimit` (including `oneInf stdΩ`, `towerID (m + 2)`, and `A`),
     `TerminalCapClosed R L ↔ ∀ α < L, (ω : O) ^ α = α → kappaVal R (nextEpsLimit α) < L`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`)** and `#print axioms`.
-/

namespace LogicUnity.CrossRepo.HeightStopsNextEpsOrbitLaw

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight
  (towerID nativeChainIndex nativeChainIndex_lt_A towerID_lt_W iSup_towerID)
open LogicUnity.CrossRepo.AnswerCoreChainFixed (lhVal_nativeChainIndex)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal kappaVal_spec kappaVal_lt_coreBound kappaVal_strictMono
   kappaVal_limit lhVal_lt_kappaVal_of_lt kappaVal_le_lhVal le_kappaVal)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_iff_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps
   kappaVal_eq_self_iff_terminalCapClosed)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
  (IsEpsLimit isEpsLimit_oneInf isEpsLimit_A)
open LogicUnity.CrossRepo.HeightStopsChainTower
  (nativeChainIndex_isEps not_stops_in_component_gap nextEps_lt_A)
open LogicUnity.CrossRepo.HeightStopsBandPowerLaw
  (kappaVal_nextEps_eq_lhVal_mul_nextEps)
open LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
  (kappaVal_nextEps_unconditional terminalCapClosed_tfae_of_isEpsLimit)
open LogicUnity.CrossRepo.HeightStopsSmallMuClosure
  (mul_eps_eq_of_lt kappaVal_nextEps_eq_kappaVal_mul_nextEps_of_mu_le)
open LogicUnity.CrossRepo.HeightStopsNextEpsTower
  (nextEpsLimit nextEps_iter_isEps nextEps_iter_strictMono nextEps_iter_lt_nextEpsLimit
   lt_nextEpsLimit nextEpsLimit_eq_iSup_shift isEpsLimit_nextEpsLimit
   nextEpsLimit_le_of_isEpsLimit nextEpsLimit_lt_A nextEps_iter_lt_A
   nextEpsLimit_nativeChainIndex_le_succ)
open LogicUnity.CrossRepo.HeightRichChain3Tower (nextEps_lt_towerID_succ)
open LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge
  (thetaSup_baseΩ_lt_towerID_succ isEpsLimit_thetaSup_baseΩ_succ)
open LogicUnity.CrossRepo.DotWilkenBridgeNativeMu (pureMu_eq_omega_at_nextEps)
open LogicUnity.CrossRepo.DotWilkenBridgeSquareThreshold (lhVal_lt_kappa_mul_base_of_mu_le)
open LogicUnity.CrossRepo.HeightUniformLevels (coreBound_eq_iSup_chainValue)

/-! ### 0. Auxiliary ordinal helpers -/

section Helpers

private theorem eps_pos {E : O} (hE : (ω : O) ^ E = E) : (0 : O) < E :=
  zero_lt_one.trans (admissible_epsilon hE).1

private theorem eps_isSuccLimit {E : O} (hE : (ω : O) ^ E = E) : IsSuccLimit E :=
  hE ▸ isSuccLimit_omega0_opow (eps_pos hE)

private theorem eps_isPrincipal_mul {E : O} (hE : (ω : O) ^ E = E) :
    IsPrincipal (· * ·) E := by
  have hEE : (ω : O) ^ ((ω : O) ^ E) = E := by rw [hE, hE]
  exact hEE ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E

private theorem omega0_lt_eps {E : O} (hE : (ω : O) ^ E = E) : (ω : O) < E := by
  have h1 : (1 : O) < E := (admissible_epsilon hE).1
  calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one ω).symm
    _ < (ω : O) ^ E := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h1
    _ = E := hE

private theorem isSuccLimit_mul_of_pos {a b : O} (ha : 0 < a) (hb : IsSuccLimit b) :
    IsSuccLimit (a * b) := by
  have hpos : (0 : O) < a * b := mul_pos ha hb.bot_lt
  refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', fun x hx => ?_⟩
  have hlt : x < a * b := hx.lt
  rw [(Ordinal.isNormal_mul_right ha).apply_of_isSuccLimit hb] at hlt
  obtain ⟨⟨y, hy⟩, hxy⟩ := Ordinal.lt_iSup_iff.1 hlt
  have hy1 : y + 1 < b := hb.add_one_lt hy
  have hstep : a * y < a * (y + 1) := (Ordinal.isNormal_mul_right ha).strictMono (lt_add_one y)
  have htop : a * (y + 1) < a * b := (Ordinal.isNormal_mul_right ha).strictMono hy1
  exact hx.2 (hxy.trans hstep) htop

/-- For any epsilon ordinal `E` and `0 < x`, `x * E = E ^ (Ordinal.log E x + 1)`. -/
theorem mul_eps_eq_opow_log_succ {x E : O} (hx : 0 < x) (hE : (ω : O) ^ E = E) :
    x * E = E ^ (Ordinal.log E x + 1) := by
  have h1E : (1 : O) < E := (admissible_epsilon hE).1
  have h0E : (0 : O) < E := zero_lt_one.trans h1E
  set q := Ordinal.log E x
  have hlo : E ^ q ≤ x := Ordinal.opow_log_le_self E hx.ne'
  have hhi : x < E ^ (q + 1) := Ordinal.lt_opow_succ_log_self h1E x
  apply le_antisymm
  · rw [Ordinal.opow_add, Ordinal.opow_one] at hhi ⊢
    have hqpos : (0 : O) < E ^ q := Ordinal.opow_pos q h0E
    have hdiv : x / E ^ q < E := (Ordinal.lt_mul_iff_div_lt hqpos.ne').1 hhi
    have hr : x / E ^ q + 1 < E := (eps_isSuccLimit hE).add_one_lt hdiv
    have hxle : x ≤ E ^ q * (x / E ^ q + 1) := by
      have hdm := (Ordinal.div_add_mod x (E ^ q)).symm
      have hmod : x % E ^ q < E ^ q := Ordinal.mod_lt x hqpos.ne'
      calc x = E ^ q * (x / E ^ q) + x % E ^ q := hdm
        _ ≤ E ^ q * (x / E ^ q) + E ^ q := add_le_add_right hmod.le _
        _ = E ^ q * (x / E ^ q + 1) := by rw [mul_add, mul_one]
    have hrpos : (0 : O) < x / E ^ q + 1 := (zero_le (a := x / E ^ q)).trans_lt (lt_add_one _)
    calc x * E ≤ (E ^ q * (x / E ^ q + 1)) * E := mul_le_mul_left hxle E
      _ = E ^ q * ((x / E ^ q + 1) * E) := mul_assoc _ _ _
      _ = E ^ q * E := by rw [mul_eps_eq_of_lt hrpos hr hE]
  · rw [Ordinal.opow_add, Ordinal.opow_one]
    exact mul_le_mul_left hlo E

private theorem nextEps_iter_pos_mu_le {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (k : ℕ) :
    muVal R (nextEps^[k + 1] α) ≤ nextEps^[k + 1] α := by
  have hkA : nextEps^[k] α < A := nextEps_iter_lt_A hR hαA k
  have hmu : muVal R (nextEps^[k + 1] α) = ω := by
    rw [Function.iterate_succ_apply']
    exact pureMu_eq_omega_at_nextEps hR hkA
  rw [hmu]
  exact (omega0_lt_eps (nextEps_iter_isEps α k)).le

end Helpers

/-! ### 1. Unconditional exact `nextEps`-orbit multiplicative & `Ordinal.log` law -/

section NextEpsOrbitLaw

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

/-- **Unconditional exact `nextEps`-orbit multiplicative law:** for every epsilon ordinal `α < A`
and every `k : ℕ`, `kappaVal R (nextEps^[k + 1] α) = lhVal α * nextEps^[k + 1] α`, with
`Min1 (R 1)`, `OpenWall R`, `Stops R`, and `< coreBound`. -/
theorem kappaVal_nextEps_iter_eq_lhVal_mul {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α)
    (k : ℕ) :
    kappaVal R (nextEps^[k + 1] α) = lhVal α * nextEps^[k + 1] α ∧
      Min1 (R 1) (lhVal α * nextEps^[k + 1] α) ∧
      OpenWall R (lhVal α * nextEps^[k + 1] α) ∧
      Stops R (lhVal α * nextEps^[k + 1] α) ∧
      lhVal α * nextEps^[k + 1] α < coreBound := by
  have heq : ∀ j : ℕ, kappaVal R (nextEps^[j + 1] α) = lhVal α * nextEps^[j + 1] α := by
    intro j
    induction j with
    | zero =>
      simpa using (kappaVal_nextEps_eq_lhVal_mul_nextEps hR hαA hαep).1
    | succ j ih =>
      let E := nextEps^[j + 1] α
      have hEA : E < A := nextEps_iter_lt_A hR hαA (j + 1)
      have hEep : (ω : O) ^ E = E := nextEps_iter_isEps α j
      have hEsm : muVal R E ≤ E := nextEps_iter_pos_mu_le hR hαA j
      have hstep : kappaVal R (nextEps E) = kappaVal R E * nextEps E :=
        kappaVal_nextEps_eq_kappaVal_mul_nextEps_of_mu_le hR hEA hEep hEsm
      have hnext : nextEps^[j + 2] α = nextEps E := Function.iterate_succ_apply' nextEps (j + 1) α
      rw [hnext, hstep, ih, mul_assoc, mul_eps_eq_of_lt (eps_pos hEep) (lt_nextEps E) (nextEps_isEps E)]
  have hk_eq := heq k
  have hkA : nextEps^[k + 1] α < A := nextEps_iter_lt_A hR hαA (k + 1)
  have hmin : Min1 (R 1) (lhVal α * nextEps^[k + 1] α) := hk_eq ▸ (kappaVal_spec hR hkA).1
  have hopen : OpenWall R (lhVal α * nextEps^[k + 1] α) := (min1_iff_openWall hR _).1 hmin
  have hlh_pos : (0 : O) < lhVal α :=
    (eps_pos hαep).trans_le ((le_kappaVal hR hαA).trans (kappaVal_le_lhVal hR hαA))
  have hlim : IsSuccLimit (lhVal α * nextEps^[k + 1] α) :=
    isSuccLimit_mul_of_pos hlh_pos (eps_isSuccLimit (nextEps_iter_isEps α k))
  have hst : Stops R (lhVal α * nextEps^[k + 1] α) :=
    (stops_iff_min1_of_isSuccLimit hR hlim).2 hmin
  have hltc : lhVal α * nextEps^[k + 1] α < coreBound :=
    hk_eq ▸ kappaVal_lt_coreBound hR hkA
  exact ⟨hk_eq, hmin, hopen, hst, hltc⟩

/-- Unconditional `lhVal` envelope along the `nextEps`-orbit: for every epsilon `α < A` and
`k : ℕ`, `lhVal (nextEps^[k + 1] α) < lhVal α * (nextEps^[k + 1] α * nextEps^[k + 1] α) < lhVal α * nextEps^[k + 2] α`. -/
theorem lhVal_nextEps_iter_lt_lhVal_mul_sq {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α)
    (k : ℕ) :
    lhVal (nextEps^[k + 1] α) < lhVal α * (nextEps^[k + 1] α * nextEps^[k + 1] α) ∧
      lhVal (nextEps^[k + 1] α) < lhVal α * nextEps^[k + 2] α := by
  let E₁ := nextEps^[k + 1] α
  let E₂ := nextEps^[k + 2] α
  have hE1A : E₁ < A := nextEps_iter_lt_A hR hαA (k + 1)
  have hE1ep : (ω : O) ^ E₁ = E₁ := nextEps_iter_isEps α k
  have hE1sm : muVal R E₁ ≤ E₁ := nextEps_iter_pos_mu_le hR hαA k
  have hkap : kappaVal R E₁ = lhVal α * E₁ :=
    (kappaVal_nextEps_iter_eq_lhVal_mul hR hαA hαep k).1
  have h1 : lhVal E₁ < lhVal α * (E₁ * E₁) := by
    have hlt := lhVal_lt_kappa_mul_base_of_mu_le hR hE1A hE1ep hE1sm
    rwa [hkap, mul_assoc] at hlt
  have hE2ep : (ω : O) ^ E₂ = E₂ := nextEps_iter_isEps α (k + 1)
  have hE1_lt_E2 : E₁ < E₂ := nextEps_iter_strictMono α (Nat.lt_succ_self (k + 1))
  have hsq_lt : E₁ * E₁ < E₂ := eps_isPrincipal_mul hE2ep hE1_lt_E2 hE1_lt_E2
  have hlh_pos : (0 : O) < lhVal α :=
    (eps_pos hαep).trans_le ((le_kappaVal hR hαA).trans (kappaVal_le_lhVal hR hαA))
  have h2 : lhVal E₁ < lhVal α * E₂ :=
    h1.trans ((Ordinal.isNormal_mul_right hlh_pos).strictMono hsq_lt)
  exact ⟨h1, h2⟩

/-- **Exact `Ordinal.log` invariance along the `nextEps`-orbit:** for every epsilon `α < A` and
`k : ℕ`, `Ordinal.log (nextEps^[k + 2] α) (lhVal (nextEps^[k + 1] α)) = Ordinal.log (nextEps^[k + 2] α) (lhVal α)`,
and `kappaVal R (nextEps^[k + 1] α) = (nextEps^[k + 1] α) ^ (Ordinal.log (nextEps^[k + 1] α) (lhVal α) + 1)`. -/
theorem log_nextEps_iter_lhVal_eq {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α) (k : ℕ) :
    Ordinal.log (nextEps^[k + 2] α) (lhVal (nextEps^[k + 1] α)) =
      Ordinal.log (nextEps^[k + 2] α) (lhVal α) ∧
    kappaVal R (nextEps^[k + 1] α) =
      (nextEps^[k + 1] α) ^ (Ordinal.log (nextEps^[k + 1] α) (lhVal α) + 1) := by
  have hlh_pos : (0 : O) < lhVal α :=
    (eps_pos hαep).trans_le ((le_kappaVal hR hαA).trans (kappaVal_le_lhVal hR hαA))
  have hpow : ∀ j : ℕ, kappaVal R (nextEps^[j + 1] α) =
      (nextEps^[j + 1] α) ^ (Ordinal.log (nextEps^[j + 1] α) (lhVal α) + 1) := fun j => by
    rw [(kappaVal_nextEps_iter_eq_lhVal_mul hR hαA hαep j).1,
      mul_eps_eq_opow_log_succ hlh_pos (nextEps_iter_isEps α j)]
  let E₁ := nextEps^[k + 1] α
  let E₂ := nextEps^[k + 2] α
  have hE1A : E₁ < A := nextEps_iter_lt_A hR hαA (k + 1)
  have hE1ep : (ω : O) ^ E₁ = E₁ := nextEps_iter_isEps α k
  have hE2eq : nextEps E₁ = E₂ := (Function.iterate_succ_apply' nextEps (k + 1) α).symm
  have hkap_uncond : kappaVal R E₂ = E₂ ^ (Ordinal.log E₂ (lhVal E₁) + 1) := by
    simpa [hE2eq] using (kappaVal_nextEps_unconditional hR hE1A hE1ep).2.1
  have hkap_orb : kappaVal R E₂ = E₂ ^ (Ordinal.log E₂ (lhVal α) + 1) := hpow (k + 1)
  have h1E2 : (1 : O) < E₂ := (admissible_epsilon (nextEps_iter_isEps α (k + 1))).1
  have hsucc_eq : Ordinal.log E₂ (lhVal E₁) + 1 = Ordinal.log E₂ (lhVal α) + 1 :=
    (Ordinal.isNormal_opow h1E2).strictMono.injective (hkap_uncond.symm.trans hkap_orb)
  exact ⟨(Ordinal.add_right_cancel (1 : ℕ)).1 (by simpa only [Nat.cast_one] using hsucc_eq), hpow k⟩

end NextEpsOrbitLaw

/-! ### 2. Unconditional exact `nextEpsLimit` `κ`-formula and `κ`-fixity / `Stops` equivalences -/

section NextEpsLimitLaw

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

/-- **Unconditional exact `nextEpsLimit` `κ`-formula:** for every epsilon ordinal `α < A`,
`kappaVal R (nextEpsLimit α) = lhVal α * nextEpsLimit α`, with `Min1`, `OpenWall`, `Stops`,
and `< coreBound`. -/
theorem kappaVal_nextEpsLimit_eq_lhVal_mul {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α) :
    kappaVal R (nextEpsLimit α) = lhVal α * nextEpsLimit α ∧
      Min1 (R 1) (lhVal α * nextEpsLimit α) ∧
      OpenWall R (lhVal α * nextEpsLimit α) ∧
      Stops R (lhVal α * nextEpsLimit α) ∧
      lhVal α * nextEpsLimit α < coreBound := by
  let L := nextEpsLimit α
  have hLA : L < A := nextEpsLimit_lt_A hR hαA
  have hLlim : IsEpsLimit L := isEpsLimit_nextEpsLimit α
  have hLsuccLim : IsSuccLimit L := eps_isSuccLimit hLlim.1
  have hlh_pos : (0 : O) < lhVal α :=
    (eps_pos hαep).trans_le ((le_kappaVal hR hαA).trans (kappaVal_le_lhVal hR hαA))
  have hkeq : kappaVal R L = lhVal α * L := by
    apply le_antisymm
    · rw [kappaVal_limit hR hLsuccLim hLA]
      refine Ordinal.iSup_le fun ⟨x, hxL⟩ => ?_
      have hxL' : x < nextEpsLimit α := hxL
      have hx_shift : x < ⨆ k : ℕ, nextEps^[k + 1] α := by
        simpa only [← nextEpsLimit_eq_iSup_shift α 1] using hxL'
      obtain ⟨k, hxk⟩ := Ordinal.lt_iSup_iff.1 hx_shift
      have hkA : nextEps^[k + 1] α < A := nextEps_iter_lt_A hR hαA (k + 1)
      calc kappaVal R x ≤ kappaVal R (nextEps^[k + 1] α) :=
            (kappaVal_strictMono hR hxk hkA).le
        _ = lhVal α * nextEps^[k + 1] α :=
            (kappaVal_nextEps_iter_eq_lhVal_mul hR hαA hαep k).1
        _ ≤ lhVal α * L :=
            mul_le_mul_right (nextEps_iter_lt_nextEpsLimit α (k + 1)).le _
    · change lhVal α * nextEpsLimit α ≤ kappaVal R L
      rw [nextEpsLimit_eq_iSup_shift α 1,
        (Ordinal.isNormal_mul_right hlh_pos).map_iSup Ordinal.bddAbove_of_small]
      refine Ordinal.iSup_le fun k => ?_
      rw [← (kappaVal_nextEps_iter_eq_lhVal_mul hR hαA hαep k).1]
      exact (kappaVal_strictMono hR (nextEps_iter_lt_nextEpsLimit α (k + 1)) hLA).le
  have hmin : Min1 (R 1) (lhVal α * L) := hkeq ▸ (kappaVal_spec hR hLA).1
  have hopen : OpenWall R (lhVal α * L) := (min1_iff_openWall hR _).1 hmin
  have hlim_prod : IsSuccLimit (lhVal α * L) :=
    isSuccLimit_mul_of_pos hlh_pos hLsuccLim
  have hst : Stops R (lhVal α * L) := (stops_iff_min1_of_isSuccLimit hR hlim_prod).2 hmin
  have hltc : lhVal α * L < coreBound := hkeq ▸ kappaVal_lt_coreBound hR hLA
  exact ⟨hkeq, hmin, hopen, hst, hltc⟩

/-- **Unconditional 5-way equivalence for `κ`-fixity and `TerminalCapClosed` at `nextEpsLimit α`:**
for every epsilon ordinal `α < A`, letting `L := nextEpsLimit α`, the following are equivalent:
1. `kappaVal R L = L`
2. `lhVal α < L`
3. `∃ k : ℕ, lhVal α < nextEps^[k + 1] α`
4. `∃ k : ℕ, kappaVal R (nextEps^[k + 1] α) = nextEps^[k + 1] α`
5. `TerminalCapClosed R L`. -/
theorem kappaVal_nextEpsLimit_eq_self_tfae {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α) :
    let L := nextEpsLimit α
    (kappaVal R L = L ↔ lhVal α < L) ∧
    (lhVal α < L ↔ ∃ k : ℕ, lhVal α < nextEps^[k + 1] α) ∧
    ((∃ k : ℕ, lhVal α < nextEps^[k + 1] α) ↔
      ∃ k : ℕ, kappaVal R (nextEps^[k + 1] α) = nextEps^[k + 1] α) ∧
    (kappaVal R L = L ↔ TerminalCapClosed R L) := by
  intro L
  have hLA : L < A := nextEpsLimit_lt_A hR hαA
  have hLlim : IsEpsLimit L := isEpsLimit_nextEpsLimit α
  have hlh_pos : (0 : O) < lhVal α :=
    (eps_pos hαep).trans_le ((le_kappaVal hR hαA).trans (kappaVal_le_lhVal hR hαA))
  have h12 : kappaVal R L = L ↔ lhVal α < L := by
    constructor
    · intro hfix
      exact (lhVal_lt_kappaVal_of_lt hR (lt_nextEpsLimit α) hLA).trans_eq hfix
    · intro hlt
      rw [(kappaVal_nextEpsLimit_eq_lhVal_mul hR hαA hαep).1]
      exact mul_eps_eq_of_lt hlh_pos hlt hLlim.1
  have h23 : lhVal α < L ↔ ∃ k : ℕ, lhVal α < nextEps^[k + 1] α := by
    change lhVal α < nextEpsLimit α ↔ _
    rw [nextEpsLimit_eq_iSup_shift α 1, Ordinal.lt_iSup_iff]
  have h34 : (∃ k : ℕ, lhVal α < nextEps^[k + 1] α) ↔
      ∃ k : ℕ, kappaVal R (nextEps^[k + 1] α) = nextEps^[k + 1] α := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [(kappaVal_nextEps_iter_eq_lhVal_mul hR hαA hαep k).1]
      exact mul_eps_eq_of_lt hlh_pos hk (nextEps_iter_isEps α k)
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hα_lt : α < nextEps^[k + 1] α :=
        nextEps_iter_strictMono α (Nat.succ_pos k)
      exact (lhVal_lt_kappaVal_of_lt hR hα_lt (nextEps_iter_lt_A hR hαA (k + 1))).trans_eq hk
  have h15 : kappaVal R L = L ↔ TerminalCapClosed R L :=
    kappaVal_eq_self_iff_terminalCapClosed hR hLA hLlim.1
  exact ⟨h12, h23, h34, h15⟩

/-- Sharp `Stops` dichotomy along the `nextEps`-orbit whenever `kappaVal R α < nextEps^[k + 1] α`
(in particular whenever `kappaVal R α = α`): `Stops R (nextEps^[k + 1] α) ↔ lhVal α < nextEps^[k + 1] α ↔ kappaVal R (nextEps^[k + 1] α) = nextEps^[k + 1] α`. -/
theorem stops_nextEps_iter_iff_of_kappa_lt {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α)
    {k : ℕ} (hkap_lt : kappaVal R α < nextEps^[k + 1] α) :
    (Stops R (nextEps^[k + 1] α) ↔ lhVal α < nextEps^[k + 1] α) ∧
    (lhVal α < nextEps^[k + 1] α ↔ kappaVal R (nextEps^[k + 1] α) = nextEps^[k + 1] α) := by
  let E := nextEps^[k + 1] α
  have hEA : E < A := nextEps_iter_lt_A hR hαA (k + 1)
  have hEep : (ω : O) ^ E = E := nextEps_iter_isEps α k
  have hlh_pos : (0 : O) < lhVal α :=
    (eps_pos hαep).trans_le ((le_kappaVal hR hαA).trans (kappaVal_le_lhVal hR hαA))
  have h23 : lhVal α < E ↔ kappaVal R E = E := by
    constructor
    · intro hlt
      rw [(kappaVal_nextEps_iter_eq_lhVal_mul hR hαA hαep k).1]
      exact mul_eps_eq_of_lt hlh_pos hlt hEep
    · intro hfix
      exact (lhVal_lt_kappaVal_of_lt hR (nextEps_iter_strictMono α (Nat.succ_pos k)) hEA).trans_eq hfix
  have h12 : Stops R E ↔ lhVal α < E := by
    constructor
    · intro hst
      by_contra hle
      exact not_stops_in_component_gap hR hαA hkap_lt (not_lt.1 hle) hst
    · intro hlt
      have hfix : kappaVal R E = E := h23.1 hlt
      have hmin : Min1 (R 1) E := hfix ▸ (kappaVal_spec hR hEA).1
      exact (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit hEep)).2 hmin
  exact ⟨h12, h23⟩

/-- Sharp `Stops` dichotomy at `nextEpsLimit α` whenever `kappaVal R α < nextEpsLimit α`
(in particular whenever `kappaVal R α = α`): `Stops R (nextEpsLimit α) ↔ lhVal α < nextEpsLimit α ↔ kappaVal R (nextEpsLimit α) = nextEpsLimit α ↔ TerminalCapClosed R (nextEpsLimit α)`. -/
theorem stops_nextEpsLimit_iff_of_kappa_lt {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α)
    (hkap_lt : kappaVal R α < nextEpsLimit α) :
    (Stops R (nextEpsLimit α) ↔ lhVal α < nextEpsLimit α) ∧
    (Stops R (nextEpsLimit α) ↔ kappaVal R (nextEpsLimit α) = nextEpsLimit α) ∧
    (Stops R (nextEpsLimit α) ↔ TerminalCapClosed R (nextEpsLimit α)) := by
  let L := nextEpsLimit α
  have hLA : L < A := nextEpsLimit_lt_A hR hαA
  have hLlim : IsEpsLimit L := isEpsLimit_nextEpsLimit α
  have htfae := kappaVal_nextEpsLimit_eq_self_tfae hR hαA hαep
  have h12 : Stops R L ↔ lhVal α < L := by
    constructor
    · intro hst
      by_contra hle
      exact not_stops_in_component_gap hR hαA hkap_lt (not_lt.1 hle) hst
    · intro hlt
      have hfix : kappaVal R L = L := htfae.1.2 hlt
      have hmin : Min1 (R 1) L := hfix ▸ (kappaVal_spec hR hLA).1
      exact (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit hLlim.1)).2 hmin
  exact ⟨h12, h12.trans htfae.1.symm, (h12.trans htfae.1.symm).trans htfae.2.2.2⟩

end NextEpsLimitLaw

/-! ### 3. Unconditional all-level `nativeChainIndex n` orbit & `nextEpsLimit` `Stops` tower -/

section NativeChainIndexOrbitTower

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

/-- **Unconditional all-level `nativeChainIndex` orbit evaluation:** for every `n, k : ℕ`,
`kappaVal R (nextEps^[k + 1] (nativeChainIndex n)) = chainValue (n + 2) * nextEps^[k + 1] (nativeChainIndex n)`,
with `Min1`, `OpenWall`, `Stops`, and `< coreBound`. -/
theorem kappaVal_nextEps_iter_nativeChainIndex_eq (n k : ℕ) :
    kappaVal R (nextEps^[k + 1] (nativeChainIndex n)) =
      chainValue (n + 2) * nextEps^[k + 1] (nativeChainIndex n) ∧
    Min1 (R 1) (chainValue (n + 2) * nextEps^[k + 1] (nativeChainIndex n)) ∧
    OpenWall R (chainValue (n + 2) * nextEps^[k + 1] (nativeChainIndex n)) ∧
    Stops R (chainValue (n + 2) * nextEps^[k + 1] (nativeChainIndex n)) ∧
    chainValue (n + 2) * nextEps^[k + 1] (nativeChainIndex n) < coreBound := by
  have h := kappaVal_nextEps_iter_eq_lhVal_mul hR
    (nativeChainIndex_lt_A n) (nativeChainIndex_isEps hR n) k
  rwa [lhVal_nativeChainIndex n] at h

/-- **Unconditional all-level `nativeChainIndex` `nextEpsLimit` evaluation:** for every `n : ℕ`,
`kappaVal R (nextEpsLimit (nativeChainIndex n)) = chainValue (n + 2) * nextEpsLimit (nativeChainIndex n)`,
with `Min1`, `OpenWall`, `Stops`, and `< coreBound`. -/
theorem kappaVal_nextEpsLimit_nativeChainIndex_eq (n : ℕ) :
    kappaVal R (nextEpsLimit (nativeChainIndex n)) =
      chainValue (n + 2) * nextEpsLimit (nativeChainIndex n) ∧
    Min1 (R 1) (chainValue (n + 2) * nextEpsLimit (nativeChainIndex n)) ∧
    OpenWall R (chainValue (n + 2) * nextEpsLimit (nativeChainIndex n)) ∧
    Stops R (chainValue (n + 2) * nextEpsLimit (nativeChainIndex n)) ∧
    chainValue (n + 2) * nextEpsLimit (nativeChainIndex n) < coreBound := by
  have h := kappaVal_nextEpsLimit_eq_lhVal_mul hR
    (nativeChainIndex_lt_A n) (nativeChainIndex_isEps hR n)
  rwa [lhVal_nativeChainIndex n] at h

/-- The unconditional all-level `Stops` family `chainValue (n + 2) * nextEpsLimit (nativeChainIndex n)`
has supremum `coreBound`. -/
theorem iSup_chainValue_mul_nextEpsLimit_eq_coreBound :
    (⨆ n : ℕ, chainValue (n + 2) * nextEpsLimit (nativeChainIndex n)) = coreBound := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => (kappaVal_nextEpsLimit_nativeChainIndex_eq hR n).2.2.2.2.le
  · rw [coreBound_eq_iSup_chainValue]
    refine Ordinal.iSup_le fun n => ?_
    have h1 : (1 : O) ≤ nextEpsLimit (nativeChainIndex n) :=
      (admissible_epsilon (isEpsLimit_nextEpsLimit (nativeChainIndex n)).1).1.le
    have hle : chainValue (n + 2) ≤ chainValue (n + 2) * nextEpsLimit (nativeChainIndex n) := by
      simpa [mul_one] using mul_le_mul_right h1 (chainValue (n + 2))
    exact hle.trans (Ordinal.le_iSup (fun m : ℕ => chainValue (m + 2) * nextEpsLimit (nativeChainIndex m)) n)

/-- Exact 5-way equivalence for `κ`-fixity and `TerminalCapClosed` at `nextEpsLimit (nativeChainIndex n)`
for every `n : ℕ`. -/
theorem nativeChainIndex_nextEpsLimit_tfae (n : ℕ) :
    let α := nativeChainIndex n
    let L := nextEpsLimit α
    (kappaVal R L = L ↔ chainValue (n + 2) < L) ∧
    (chainValue (n + 2) < L ↔ ∃ k : ℕ, chainValue (n + 2) < nextEps^[k + 1] α) ∧
    ((∃ k : ℕ, chainValue (n + 2) < nextEps^[k + 1] α) ↔
      ∃ k : ℕ, kappaVal R (nextEps^[k + 1] α) = nextEps^[k + 1] α) ∧
    (kappaVal R L = L ↔ TerminalCapClosed R L) := by
  have h := kappaVal_nextEpsLimit_eq_self_tfae hR
    (nativeChainIndex_lt_A n) (nativeChainIndex_isEps hR n)
  simpa [lhVal_nativeChainIndex n] using h

/-- Generalizing `HeightStopsNextEpsTower.nativeChainIndex_nextEpsLimit_of_chainValue_lt`:
whenever `chainValue (n + 2) < nextEpsLimit (nativeChainIndex n)`, `L := nextEpsLimit (nativeChainIndex n)`
is a `κ`-fixed `TerminalCapClosed` / `OpenWall` / `Stops` point in `(chainValue (n + 2), nativeChainIndex (n + 1)]`,
and every orbit point `nextEps^[k + 1] (nativeChainIndex n)` strictly above `chainValue (n + 2)` is
likewise `κ`-fixed (`OpenWall`, `Stops`). -/
theorem nativeChainIndex_nextEpsLimit_of_chainValue_lt_limit (n : ℕ)
    (hlt : chainValue (n + 2) < nextEpsLimit (nativeChainIndex n)) :
    let α := nativeChainIndex n
    let L := nextEpsLimit α
    chainValue (n + 2) < L ∧
    L ≤ nativeChainIndex (n + 1) ∧
    IsEpsLimit L ∧
    kappaVal R L = L ∧
    TerminalCapClosed R L ∧
    Min1 (R 1) L ∧
    OpenWall R L ∧
    Stops R L ∧
    L < coreBound ∧
    ∀ k : ℕ, chainValue (n + 2) < nextEps^[k + 1] α →
      kappaVal R (nextEps^[k + 1] α) = nextEps^[k + 1] α ∧
      OpenWall R (nextEps^[k + 1] α) ∧
      Stops R (nextEps^[k + 1] α) := by
  intro α L
  have htfae := nativeChainIndex_nextEpsLimit_tfae hR n
  have hfix : kappaVal R L = L := htfae.1.2 hlt
  have hclosed : TerminalCapClosed R L := htfae.2.2.2.1 hfix
  have hLA : L < A := nextEpsLimit_lt_A hR (nativeChainIndex_lt_A n)
  have hLlim : IsEpsLimit L := isEpsLimit_nextEpsLimit α
  have hmin : Min1 (R 1) L := hfix ▸ (kappaVal_spec hR hLA).1
  have hopen : OpenWall R L := (min1_iff_openWall hR _).1 hmin
  have hst : Stops R L := (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit hLlim.1)).2 hmin
  have hltc : L < coreBound := hfix ▸ kappaVal_lt_coreBound hR hLA
  refine ⟨hlt, nextEpsLimit_nativeChainIndex_le_succ hR n, hLlim, hfix, hclosed, hmin, hopen, hst, hltc, ?_⟩
  intro k hk
  have hαA := nativeChainIndex_lt_A n
  have hαep := nativeChainIndex_isEps hR n
  have hlh_pos : (0 : O) < chainValue (n + 2) := by
    rw [← lhVal_nativeChainIndex n]
    exact (eps_pos hαep).trans_le ((le_kappaVal hR hαA).trans (kappaVal_le_lhVal hR hαA))
  have hk_eq : kappaVal R (nextEps^[k + 1] α) = nextEps^[k + 1] α := by
    rw [(kappaVal_nextEps_iter_nativeChainIndex_eq hR n k).1]
    exact mul_eps_eq_of_lt hlh_pos hk (nextEps_iter_isEps α k)
  have hkA : nextEps^[k + 1] α < A := nextEps_iter_lt_A hR hαA (k + 1)
  have hk_min : Min1 (R 1) (nextEps^[k + 1] α) := hk_eq ▸ (kappaVal_spec hR hkA).1
  have hk_open : OpenWall R (nextEps^[k + 1] α) := (min1_iff_openWall hR _).1 hk_min
  have hk_st : Stops R (nextEps^[k + 1] α) :=
    (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit (nextEps_iter_isEps α k))).2 hk_min
  exact ⟨hk_eq, hk_open, hk_st⟩

end NativeChainIndexOrbitTower

/-! ### 4. `nextEpsLimit`-closure of Wilken's tower levels `towerID (m + 2)` and `oneInf stdΩ` -/

section WilkenNextEpsLimitClosure

/-- Helper: `nextEpsLimit (nextEps α) = nextEpsLimit α`. -/
theorem nextEpsLimit_nextEps (α : O) : nextEpsLimit (nextEps α) = nextEpsLimit α := by
  rw [nextEpsLimit_eq_iSup_shift α 1]
  unfold nextEpsLimit
  refine congrArg iSup (funext fun k => ?_)
  exact (Function.iterate_succ_apply nextEps k α).symm

/-- Every Wilken tower level `towerID (m + 2)` (`m : ℕ`) is closed under `nextEpsLimit`. -/
theorem nextEpsLimit_lt_towerID_succ_succ (m : ℕ) {α : O} (hα : α < towerID (m + 2)) :
    nextEpsLimit α < towerID (m + 2) := by
  let e := nextEps α
  have he_lt : e < towerID (m + 2) := nextEps_lt_towerID_succ (m + 1) hα
  have he_E1 : IsE1 e := Or.inr (nextEps_isEps α)
  have hM := baseLadder he_E1
  have hbound : thetaSup (baseΩ e) 2 0 < towerID (m + 2) :=
    thetaSup_baseΩ_lt_towerID_succ (m := m + 1) (k := 1) (by omega) he_E1 he_lt
  have hlim : IsEpsLimit (thetaSup (baseΩ e) 2 0) := isEpsLimit_thetaSup_baseΩ_succ he_E1 0
  have he_lt_sup : e < thetaSup (baseΩ e) 2 0 := by
    have h1 : thetaSup (baseΩ e) 1 0 = nextEps e :=
      HeightRichWilkenMuTowerExact.thetaSup_baseΩ_one_eq_nextEps (nextEps_isEps α)
    have h2 : thetaSup (baseΩ e) 1 0 < thetaSup (baseΩ e) 2 0 := thetaSup_lt_succ hM (by decide)
    exact (lt_nextEps e).trans (h1 ▸ h2)
  rw [← nextEpsLimit_nextEps α]
  exact (nextEpsLimit_le_of_isEpsLimit hlim he_lt_sup).trans_lt hbound

/-- Wilken's `oneInf stdΩ` is unconditionally closed under `nextEpsLimit`. -/
theorem nextEpsLimit_lt_oneInf {α : O} (hα : α < oneInf stdΩ) :
    nextEpsLimit α < oneInf stdΩ := by
  rw [← iSup_towerID] at hα
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hα
  have hm2 : α < towerID (m + 2) :=
    hm.trans (towerID_lt_W m |>.trans_le le_rfl |> fun _ => by
      have h1 : towerID m < towerID (m + 1) := by
        rw [DotWilkenHeight.towerID_eq_thetaSup, DotWilkenHeight.towerID_eq_thetaSup]
        exact thetaSup_lt_succ stdLadder (by omega)
      have h2 : towerID (m + 1) < towerID (m + 2) := by
        rw [DotWilkenHeight.towerID_eq_thetaSup, DotWilkenHeight.towerID_eq_thetaSup]
        exact thetaSup_lt_succ stdLadder (by omega)
      exact h1.trans h2)
  exact (nextEpsLimit_lt_towerID_succ_succ m hm2).trans (towerID_lt_W (m + 2))

/-- For any `IsEpsLimit L ≤ A` closed under `nextEpsLimit` (including `oneInf stdΩ`,
`towerID (m + 2)`, and `A`), `TerminalCapClosed R L` holds iff every epsilon `α < L` satisfies
`kappaVal R (nextEpsLimit α) < L`. -/
theorem terminalCapClosed_iff_forall_eps_kappaVal_nextEpsLimit_lt
    {R : Rows} (hR : presents (· ≤ 2) false R) {L : O}
    (hLlim : IsEpsLimit L) (hLA : L ≤ A)
    (hLclosed : ∀ α < L, nextEpsLimit α < L) :
    TerminalCapClosed R L ↔
      ∀ α < L, (ω : O) ^ α = α → kappaVal R (nextEpsLimit α) < L := by
  have htfae := terminalCapClosed_tfae_of_isEpsLimit hR hLA hLlim
  constructor
  · intro htc α hαL hαep
    have hlh : lhVal α < L := htfae.2.1.1 (htfae.1.1 htc) α hαL hαep
    rw [(kappaVal_nextEpsLimit_eq_lhVal_mul hR (hαL.trans_le hLA) hαep).1]
    exact eps_isPrincipal_mul hLlim.1 hlh (hLclosed α hαL)
  · intro h
    refine htfae.1.2 (htfae.2.1.2 fun α hαL hαep => ?_)
    have h1 : (1 : O) ≤ nextEpsLimit α :=
      (admissible_epsilon (isEpsLimit_nextEpsLimit α).1).1.le
    have hle : lhVal α ≤ lhVal α * nextEpsLimit α := by
      simpa [mul_one] using mul_le_mul_right h1 (lhVal α)
    rw [← (kappaVal_nextEpsLimit_eq_lhVal_mul hR (hαL.trans_le hLA) hαep).1] at hle
    exact hle.trans_lt (h α hαL hαep)

end WilkenNextEpsLimitClosure

/-! ### 5. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaPowTwo : NONote := ⟨.oadd nTwo.val 1 .zero, by decide⟩
private def nOmegaPowThree : NONote := ⟨.oadd nThree.val 1 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ ω) = ω ^ ω + ω + 1` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmega :
    endpoint (.oadd nOmega.val 1 .zero) =
      .oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val) := by
  decide

/-- Below `ε₀`: `ω ^ ω ≤₁ ω ^ ω + ω + 1` (`by decide`). -/
theorem r1calc_interval_omegaPowOmega_at_wall :
    intervalCheck ⟨.oadd nOmega.val 1 .zero, by decide⟩
      ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩ = true := by
  decide

/-- Below `ε₀`: `¬ (ω ^ ω ≤₁ ω ^ ω + ω + 2)` (`by decide`). -/
theorem r1calc_interval_omegaPowOmega_past_wall :
    intervalCheck ⟨.oadd nOmega.val 1 .zero, by decide⟩
      ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nTwo.val), by decide⟩ = false := by
  decide

end R1CalculatorChecks

#print axioms mul_eps_eq_opow_log_succ
#print axioms kappaVal_nextEps_iter_eq_lhVal_mul
#print axioms lhVal_nextEps_iter_lt_lhVal_mul_sq
#print axioms log_nextEps_iter_lhVal_eq
#print axioms kappaVal_nextEpsLimit_eq_lhVal_mul
#print axioms kappaVal_nextEpsLimit_eq_self_tfae
#print axioms stops_nextEps_iter_iff_of_kappa_lt
#print axioms stops_nextEpsLimit_iff_of_kappa_lt
#print axioms kappaVal_nextEps_iter_nativeChainIndex_eq
#print axioms kappaVal_nextEpsLimit_nativeChainIndex_eq
#print axioms iSup_chainValue_mul_nextEpsLimit_eq_coreBound
#print axioms nativeChainIndex_nextEpsLimit_tfae
#print axioms nativeChainIndex_nextEpsLimit_of_chainValue_lt_limit
#print axioms nextEpsLimit_nextEps
#print axioms nextEpsLimit_lt_towerID_succ_succ
#print axioms nextEpsLimit_lt_oneInf
#print axioms terminalCapClosed_iff_forall_eps_kappaVal_nextEpsLimit_lt
#print axioms r1calc_endpoint_omegaPowOmega
#print axioms r1calc_interval_omegaPowOmega_at_wall
#print axioms r1calc_interval_omegaPowOmega_past_wall

end LogicUnity.CrossRepo.HeightStopsNextEpsOrbitLaw
