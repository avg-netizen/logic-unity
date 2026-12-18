import LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu
import LogicUnity.CrossRepo.HeightStopsKappaOrbits
import LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
import LogicUnity.CrossRepo.HeightRichChainUpper
import LogicUnity.CrossRepo.HeightTowerLocChains
import LogicUnity.CrossRepo.HeightUniformLevels
import LogicUnity.CrossRepo.HeightStopsUniformLower
import R1Calculator

/-!
# HEIGHT (`Stops`): Unconditional Exact `κ(nextEps α) = (nextEps α)^(log + 1)` Power Law,
Quadratic Gap, All-Level `nextEps (nativeChainIndex n)` Jump, and `Ordinal.log` `Stops`/`A = C` Characterizations

Advances `ROADMAP.md` Queue Target 1 (`HEIGHT`, `C = W`, **Stops** priority) unconditionally
in pure `R₂` (`hR : presents (· ≤ 2) false R`):

1. **Unconditional exact successor-epsilon power law for EVERY epsilon ordinal `α < A`:**
   - `kappaVal_nextEps_unconditional`: removes the `hprev` hypothesis from
     `HeightStopsAlpha1PlusMu.kappaVal_nextEps_eq_log_succ` using `lhVal_strictMono`.
     For **every** epsilon ordinal `α < A`, letting `E := nextEps α` and `q := Ordinal.log E (lhVal α)`:
     `(∀ ξ < E, lhVal ξ < E ^ (q + 1))`, **`kappaVal R E = E ^ (q + 1)`**,
     `Min1 (R 1) (E ^ (q + 1))`, `OpenWall R (E ^ (q + 1))`, `Stops R (E ^ (q + 1))`,
     and `E ^ (q + 1) < coreBound`.
   - `kappaVal_nextEps_eq_self_iff_unconditional`:
     `kappaVal R (nextEps α) = nextEps α ↔ lhVal α < nextEps α ↔ Ordinal.log (nextEps α) (lhVal α) = 0`.
   - `kappaVal_nextEps_quadratic_gap`: for every epsilon `α < A`,
     `nextEps α < kappaVal R (nextEps α) ↔ nextEps α ≤ lhVal α ↔ 1 ≤ Ordinal.log (nextEps α) (lhVal α) ↔ nextEps α * nextEps α ≤ kappaVal R (nextEps α)`.
     In particular, `kappaVal R (nextEps α)` can **never** lie in `(nextEps α, nextEps α * nextEps α)`.
   - `kappaVal_nextEps_iter_unconditional`: exact power law and `Stops` for all iterates
     `nextEps^[k + 1] α` (`k : ℕ`, `α < A` epsilon).

2. **Uniform-in-level evaluation and quadratic jump along `nextEps (nativeChainIndex n)` (`n : ℕ`):**
   - `kappaVal_nextEps_nativeChainIndex_eq`: for every `n : ℕ`, with `Eₙ := nextEps (nativeChainIndex n)`
     and `qₙ := Ordinal.log Eₙ (chainValue (n + 2))`,
     `kappaVal R Eₙ = Eₙ ^ (qₙ + 1)`, with `Min1`, `OpenWall`, `Stops`, and `< coreBound`.
   - `kappaVal_nextEps_nativeChainIndex_zero_eq`: exact `n = 0` evaluation (`q₀ = 0`,
     `kappaVal R (nextEps (towerID 0)) = nextEps (towerID 0)`).
   - `kappaVal_nextEps_nativeChainIndex_one_eq`: exact `n = 1` evaluation (`q₁ = 1`,
     `kappaVal R α₁⁺ = α₁⁺ * α₁⁺`), recovered uniformly as a special case.
   - `nextEps_nativeChainIndex_succ_quadratic_jump`: for **every** `n : ℕ` (level `n + 1 ≥ 1`),
     `1 ≤ Ordinal.log E_{n+1} (chainValue (n + 3))`,
     `E_{n+1} < E_{n+1} * E_{n+1} ≤ E_{n+1} ^ (q_{n+1} + 1) = kappaVal R E_{n+1} < coreBound`,
     and `chainValue (n + 3) < E_{n+1} ^ (q_{n+1} + 1)`.
   - `iSup_nextEps_nativeChainIndex_opow_eq_coreBound`:
     `⨆ n : ℕ, (nextEps (nativeChainIndex n)) ^ (Ordinal.log (nextEps (nativeChainIndex n)) (chainValue (n + 2)) + 1) = coreBound`.

3. **Exact `Ordinal.log`-boundedness 5-way TFAE at every `IsEpsLimit L ≤ A` (`W`, `towerID (m + 1)`, `A`):**
   - `eps_opow_lt`: every epsilon ordinal `L` is closed under ordinal exponentiation (`x < L → y < L → x ^ y < L`).
   - `terminalCapClosed_tfae_of_isEpsLimit`: for every `IsEpsLimit L` with `L ≤ A`,
     `TerminalCapClosed R L` ↔ `∀ s < L, lhVal s < L` ↔ `∀ α < L, ω^α = α → lhVal α < L`
     ↔ `∀ α < L, ω^α = α → Ordinal.log (nextEps α) (lhVal α) < L`
     ↔ `∀ α < L, ω^α = α → kappaVal R (nextEps α) < L`.
   - `stops_of_isEpsLimit_log_lt`: explicit cofinal native power-wall `OpenWall`/`Stops`
     witnesses strictly between any `x < L` and `L`, yielding `Stops R L` and `L ≤ coreBound`.
   - `answer_eq_coreBound_iff_forall_eps_log_lt`:
     `A = coreBound ↔ ∀ α < A, (ω : O) ^ α = α → Ordinal.log (nextEps α) (lhVal α) < A`.
   - `stops_oneInf_of_forall_eps_log_lt` & `towerID_succ_kappa_agreement_iff_log_lt`:
     specializations to Wilken's `oneInf stdΩ` (with explicit power-wall witnesses above each
     `towerID m`) and every positive level `towerID (m + 1)`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight
  (towerID nativeChainIndex nativeChainIndex_lt_A iSup_nativeChainIndex towerID_lt_W)
open LogicUnity.CrossRepo.AnswerCoreChainFixed (lhVal_nativeChainIndex)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps
   lhVal_closed_iff_terminalCapClosed stops_and_walls_of_terminalCapClosed_le
   towerID_kappa_agreement_iff_terminalCapClosed)
open LogicUnity.CrossRepo.HeightStopsKappaOrbits
  (nativeChainIndex_isEps nextEps_lt_A)
open LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu
  (kappaVal_nextEps_eq_log_succ)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
  (IsEpsLimit isEpsLimit_towerID_succ isEpsLimit_oneInf isEpsLimit_A
   nextEps_le_lhVal_nativeChainIndex_succ)
open LogicUnity.CrossRepo.HeightRichChainUpper
  (nativeChainIndex_zero_eq_eps0 nativeChainIndex_zero_eq_towerID_zero)
open LogicUnity.CrossRepo.HeightTowerLocChains (chainValue_two_eq)
open LogicUnity.CrossRepo.HeightUniformLevels (coreBound_eq_iSup_chainValue)
open LogicUnity.CrossRepo.HeightStopsUniformLower (stops_oneInf_iff_forall_level_exists_openWall)
open LogicUnity.CrossRepo.NativeMuFirstLevel (chainValue_three)
open LogicUnity.CrossRepo.RnAnswerCoreReduction (answer_eq_coreBound_iff_lhVal)
open LogicUnity.CrossRepo.RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal lhVal_strictMono kappaVal_lt_coreBound)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth (paperGlobalPrincipal)

/-! ### 0. Epsilon ordinal arithmetic helpers -/

section EpsHelpers

private theorem eps_one_lt {E : O} (ep : (ω : O) ^ E = E) : (1 : O) < E :=
  (admissible_epsilon ep).1

private theorem eps_pos {E : O} (ep : (ω : O) ^ E = E) : (0 : O) < E :=
  zero_lt_one.trans (eps_one_lt ep)

private theorem eps_isSuccLimit {E : O} (ep : (ω : O) ^ E = E) : IsSuccLimit E :=
  ep ▸ isSuccLimit_omega0_opow (eps_pos ep)

private theorem eps_principal_mul {E : O} (ep : (ω : O) ^ E = E) : IsPrincipal (· * ·) E := by
  have h : (ω : O) ^ ((ω : O) ^ E) = E := by rw [ep, ep]
  exact h ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E

/-- Every epsilon ordinal `L` (`ω ^ L = L`) is closed under ordinal exponentiation:
if `x < L` and `y < L`, then `x ^ y < L`. -/
theorem eps_opow_lt {L x y : O} (ep : (ω : O) ^ L = L) (hx : x < L) (hy : y < L) :
    x ^ y < L := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases eq_or_ne y 0 with rfl | hy0
    · simpa using eps_one_lt ep
    · rw [Ordinal.zero_opow hy0]; exact eps_pos ep
  · have hx_le : x ≤ (ω : O) ^ x := Ordinal.right_le_opow x Ordinal.one_lt_omega0
    have h1 : x ^ y ≤ ((ω : O) ^ x) ^ y := Ordinal.opow_le_opow_left y hx_le
    rw [← Ordinal.opow_mul] at h1
    have hxy : x * y < L := eps_principal_mul ep hx hy
    have h2 : (ω : O) ^ (x * y) < (ω : O) ^ L :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hxy
    rw [ep] at h2
    exact h1.trans_lt h2

/-- Iterated `nextEps` stays below `A` and remains an epsilon ordinal for every `k : ℕ`. -/
theorem nextEps_iter_lt_A {α : O} (hα : α < A) : ∀ k : ℕ, nextEps^[k] α < A
  | 0 => hα
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact nextEps_lt_A (nextEps_iter_lt_A hα k)

theorem nextEps_iter_isEps {α : O} (ep : (ω : O) ^ α = α) :
    ∀ k : ℕ, (ω : O) ^ (nextEps^[k] α) = nextEps^[k] α
  | 0 => ep
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact nextEps_isEps _

end EpsHelpers

/-! ### 1. Unconditional exact `κ(nextEps α)` power law & quadratic gap -/

section UnconditionalNextEpsLaw

/-- **Unconditional exact `κ(nextEps α)` power law for EVERY epsilon ordinal `α < A`:**
eliminates the `hprev` hypothesis of `HeightStopsAlpha1PlusMu.kappaVal_nextEps_eq_log_succ`
using `lhVal_strictMono`. For `E := nextEps α` and `q := Ordinal.log E (lhVal α)`:
- `∀ ξ < E, lhVal ξ < E ^ (q + 1)`,
- `kappaVal R E = E ^ (q + 1)`,
- `Min1 (R 1) (E ^ (q + 1))`, `OpenWall R (E ^ (q + 1))`, `Stops R (E ^ (q + 1))`,
- `E ^ (q + 1) < coreBound`. -/
theorem kappaVal_nextEps_unconditional {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α) :
    let E := nextEps α
    let q := Ordinal.log E (lhVal α)
    (∀ ξ < E, lhVal ξ < E ^ (q + 1)) ∧
      kappaVal R E = E ^ (q + 1) ∧
      Min1 (R 1) (E ^ (q + 1)) ∧
      OpenWall R (E ^ (q + 1)) ∧
      Stops R (E ^ (q + 1)) ∧
      E ^ (q + 1) < coreBound := by
  have h1E : (1 : O) < nextEps α := eps_one_lt (nextEps_isEps α)
  have hprev : ∀ β < α, (ω : O) ^ β = β →
      lhVal β < nextEps α ^ (Ordinal.log (nextEps α) (lhVal α) + 1) := by
    intro β hβα _
    exact (lhVal_strictMono hβα hαA).trans
      (Ordinal.lt_opow_succ_log_self h1E (lhVal α))
  exact kappaVal_nextEps_eq_log_succ hR hαA epα hprev

/-- Exact `κ`-fixedness equivalence at every successor epsilon `nextEps α` (`α < A` epsilon). -/
theorem kappaVal_nextEps_eq_self_iff_unconditional {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α) :
    let E := nextEps α
    (kappaVal R E = E ↔ lhVal α < E) ∧
    (lhVal α < E ↔ Ordinal.log E (lhVal α) = 0) := by
  let E := nextEps α
  let q := Ordinal.log E (lhVal α)
  have h1E : (1 : O) < E := eps_one_lt (nextEps_isEps α)
  have hkap : kappaVal R E = E ^ (q + 1) := (kappaVal_nextEps_unconditional hR hαA epα).2.1
  have hlog_iff : lhVal α < E ↔ q = 0 := by
    constructor
    · intro hlt
      exact Ordinal.log_eq_zero hlt
    · intro hq
      have := Ordinal.lt_opow_succ_log_self h1E (lhVal α)
      simpa [q, hq, Ordinal.opow_one] using this
  have hkap_iff : kappaVal R E = E ↔ q = 0 := by
    rw [hkap]
    constructor
    · intro heq
      have hpow : E ^ (q + 1) = E ^ (1 : O) := by simpa [Ordinal.opow_one] using heq
      have hinj := (Ordinal.isNormal_opow h1E).strictMono.injective hpow
      have hzero : q + 1 = 0 + 1 := by simpa using hinj
      exact Order.succ_injective hzero
    · intro hq
      simp [hq]
  exact ⟨hkap_iff.trans hlog_iff.symm, hlog_iff⟩

/-- **Unconditional quadratic gap law at every successor epsilon `nextEps α` (`α < A` epsilon):**
either `kappaVal R E = E` (when `lhVal α < E`) or `E * E ≤ kappaVal R E` (when `E ≤ lhVal α`).
No successor epsilon ever lands in `(E, E * E)`. -/
theorem kappaVal_nextEps_quadratic_gap {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α) :
    let E := nextEps α
    let q := Ordinal.log E (lhVal α)
    (E < kappaVal R E ↔ E ≤ lhVal α) ∧
    (E ≤ lhVal α ↔ (1 : O) ≤ q) ∧
    ((1 : O) ≤ q ↔ E * E ≤ kappaVal R E) := by
  let E := nextEps α
  let q := Ordinal.log E (lhVal α)
  have h1E : (1 : O) < E := eps_one_lt (nextEps_isEps α)
  have h0E : (0 : O) < E := zero_lt_one.trans h1E
  have hkap : kappaVal R E = E ^ (q + 1) := (kappaVal_nextEps_unconditional hR hαA epα).2.1
  have hsq : E ^ ((1 : O) + 1) = E * E := by
    rw [Ordinal.opow_add, Ordinal.opow_one]
  have h1 : E < kappaVal R E ↔ E ≤ lhVal α := by
    have heq_iff := (kappaVal_nextEps_eq_self_iff_unconditional hR hαA epα).1
    have hle : E ≤ kappaVal R E := by
      rw [hkap]
      simpa [Ordinal.opow_one] using
        Ordinal.opow_le_opow_right h0E (Order.one_le_iff_pos.2 (lt_of_le_of_lt (zero_le (a := q)) (lt_add_one q)))
    constructor
    · intro hlt
      by_contra hlt_lh
      exact hlt.ne' (heq_iff.2 (lt_of_not_ge hlt_lh))
    · intro hge
      exact hle.lt_of_ne (fun heq => (not_lt_of_ge hge) (heq_iff.1 heq.symm))
  have h2 : E ≤ lhVal α ↔ (1 : O) ≤ q := by
    have hlog0 := (kappaVal_nextEps_eq_self_iff_unconditional hR hαA epα).2
    constructor
    · intro hge
      exact Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 fun hq0 => (not_lt_of_ge hge) (hlog0.2 hq0))
    · intro h1q
      by_contra hlt_lh
      have hq0 : q = 0 := hlog0.1 (lt_of_not_ge hlt_lh)
      rw [hq0] at h1q
      exact not_lt_of_ge h1q zero_lt_one
  have h3 : (1 : O) ≤ q ↔ E * E ≤ kappaVal R E := by
    rw [hkap, ← hsq]
    constructor
    · intro h1q
      exact Ordinal.opow_le_opow_right h0E (Order.succ_le_succ h1q)
    · intro hpow
      by_contra hlt1
      have hq0 : q = 0 := by
        have hlt : q < 1 := lt_of_not_ge hlt1
        exact Order.lt_one_iff.1 hlt
      rw [hq0, zero_add, Ordinal.opow_one] at hpow
      have hlt_sq : E < E * E := by
        simpa [mul_one] using (Ordinal.isNormal_mul_right h0E).strictMono h1E
      rw [hsq] at hpow
      exact not_lt_of_ge hpow hlt_sq
  exact ⟨h1, h2, h3⟩

/-- **No successor epsilon lands in `(E, E * E)`:** direct corollary of `kappaVal_nextEps_quadratic_gap`. -/
theorem not_kappaVal_nextEps_between_self_and_sq {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α) :
    ¬ (nextEps α < kappaVal R (nextEps α) ∧ kappaVal R (nextEps α) < nextEps α * nextEps α) := by
  rintro ⟨hgt, hlt⟩
  obtain ⟨h1, h2, h3⟩ := kappaVal_nextEps_quadratic_gap hR hαA epα
  exact not_le_of_gt hlt (h3.1 (h2.1 (h1.1 hgt)))

/-- **Unconditional exact power law and `Stops` for every iterate `nextEps^[k + 1] α` (`k : ℕ`).** -/
theorem kappaVal_nextEps_iter_unconditional {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α) (k : ℕ) :
    let E := nextEps^[k + 1] α
    let q := Ordinal.log E (lhVal (nextEps^[k] α))
    (∀ ξ < E, lhVal ξ < E ^ (q + 1)) ∧
      kappaVal R E = E ^ (q + 1) ∧
      Min1 (R 1) (E ^ (q + 1)) ∧
      OpenWall R (E ^ (q + 1)) ∧
      Stops R (E ^ (q + 1)) ∧
      E ^ (q + 1) < coreBound := by
  have hkA : nextEps^[k] α < A := nextEps_iter_lt_A hαA k
  have hkEp : (ω : O) ^ (nextEps^[k] α) = nextEps^[k] α := nextEps_iter_isEps epα k
  simpa only [Function.iterate_succ_apply'] using
    kappaVal_nextEps_unconditional hR hkA hkEp

end UnconditionalNextEpsLaw

/-! ### 2. Uniform-in-level evaluation & quadratic jump along `nextEps (nativeChainIndex n)` -/

section CanonicalChainTower

/-- **All-level exact `κ(nextEps (nativeChainIndex n))` power law (`n : ℕ`):**
unconditionally for every `n : ℕ`, with `Eₙ := nextEps (nativeChainIndex n)` and
`qₙ := Ordinal.log Eₙ (chainValue (n + 2))`,
`kappaVal R Eₙ = Eₙ ^ (qₙ + 1)`, with `Min1`, `OpenWall`, `Stops`, and `< coreBound`. -/
theorem kappaVal_nextEps_nativeChainIndex_eq {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let E := nextEps (nativeChainIndex n)
    let q := Ordinal.log E (chainValue (n + 2))
    (∀ ξ < E, lhVal ξ < E ^ (q + 1)) ∧
      kappaVal R E = E ^ (q + 1) ∧
      Min1 (R 1) (E ^ (q + 1)) ∧
      OpenWall R (E ^ (q + 1)) ∧
      Stops R (E ^ (q + 1)) ∧
      E ^ (q + 1) < coreBound := by
  have hαA : nativeChainIndex n < A := nativeChainIndex_lt_A n
  have epα : (ω : O) ^ nativeChainIndex n = nativeChainIndex n := nativeChainIndex_isEps n
  have h := kappaVal_nextEps_unconditional hR hαA epα
  rwa [lhVal_nativeChainIndex n] at h

/-- **Exact `n = 0` evaluation (`towerID 0 = ε₀`):** `q₀ = 0` and
`kappaVal R (nextEps (towerID 0)) = nextEps (towerID 0)` (`ε₁`). -/
theorem kappaVal_nextEps_nativeChainIndex_zero_eq {R : Rows} (hR : presents (· ≤ 2) false R) :
    Ordinal.log (nextEps (towerID 0)) (chainValue 2) = 0 ∧
      kappaVal R (nextEps (towerID 0)) = nextEps (towerID 0) ∧
      Stops R (nextEps (towerID 0)) := by
  have hα0 : nativeChainIndex 0 = towerID 0 := nativeChainIndex_zero_eq_towerID_zero hR
  have hε0 : nativeChainIndex 0 = ε_ 0 := nativeChainIndex_zero_eq_eps0 hR
  have hE0_ep : (ω : O) ^ nextEps (towerID 0) = nextEps (towerID 0) := nextEps_isEps (towerID 0)
  have hE0_mul : IsPrincipal (· * ·) (nextEps (towerID 0)) := eps_principal_mul hE0_ep
  have hE0_lim : IsSuccLimit (nextEps (towerID 0)) := eps_isSuccLimit hE0_ep
  have hω_lt : (ω : O) < nextEps (towerID 0) := by
    have h1 : (1 : O) < nextEps (towerID 0) := eps_one_lt hE0_ep
    simpa [Ordinal.opow_one] using
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1).trans_eq hE0_ep
  have hω1_lt : (ω : O) + 1 < nextEps (towerID 0) := hE0_lim.succ_lt hω_lt
  have hlt_c2 : chainValue 2 < nextEps (towerID 0) := by
    rw [chainValue_two_eq, ← hε0, hα0]
    exact hE0_mul (lt_nextEps (towerID 0)) hω1_lt
  have hq0 : Ordinal.log (nextEps (towerID 0)) (chainValue 2) = 0 :=
    Ordinal.log_eq_zero hlt_c2
  have h0 := kappaVal_nextEps_nativeChainIndex_eq hR 0
  rw [hα0] at h0
  obtain ⟨_, hkap, _, _, hst, _⟩ := h0
  rw [hq0, zero_add, Ordinal.opow_one] at hkap hst
  exact ⟨hq0, hkap, hst⟩

/-- **Exact `n = 1` evaluation (`α₁ = nativeChainIndex 1`):** `q₁ = 1` and
`kappaVal R α₁⁺ = α₁⁺ * α₁⁺`, recovered uniformly from `kappaVal_nextEps_nativeChainIndex_eq`. -/
theorem kappaVal_nextEps_nativeChainIndex_one_eq {R : Rows} (hR : presents (· ≤ 2) false R) :
    let E := nextEps (nativeChainIndex 1)
    Ordinal.log E (chainValue 3) = 1 ∧
      kappaVal R E = E * E ∧
      Stops R (E * E) := by
  let E := nextEps (nativeChainIndex 1)
  have epE : (ω : O) ^ E = E := nextEps_isEps (nativeChainIndex 1)
  have h1E : (1 : O) < E := eps_one_lt epE
  have h0E : (0 : O) < E := zero_lt_one.trans h1E
  have hlimE : IsSuccLimit E := eps_isSuccLimit epE
  have hω_lt : (ω : O) < E := by
    simpa [Ordinal.opow_one] using
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1E).trans_eq epE
  have hω1_lt : (ω : O) + 1 < E := hlimE.succ_lt hω_lt
  have hc3 : chainValue 3 = E * (ω + 1) := chainValue_three hR
  have hge1 : E ^ (1 : O) ≤ chainValue 3 := by
    rw [Ordinal.opow_one, hc3]
    have h1le : (1 : O) ≤ ω + 1 := Order.one_le_iff_pos.2 (Ordinal.omega0_pos.trans (lt_add_one ω))
    simpa [mul_one] using mul_le_mul_right h1le E
  have hlt2 : chainValue 3 < E ^ ((1 : O) + 1) := by
    rw [Ordinal.opow_add, Ordinal.opow_one, hc3]
    exact (Ordinal.isNormal_mul_right h0E).strictMono hω1_lt
  have hq1 : Ordinal.log E (chainValue 3) = 1 := by
    have hc3_ne : chainValue 3 ≠ 0 :=
      (h0E.trans_le (by simpa [Ordinal.opow_one] using hge1)).ne'
    apply le_antisymm
    · by_contra hgt
      have h2le : (1 : O) + 1 ≤ Ordinal.log E (chainValue 3) :=
        Order.add_one_le_of_lt (lt_of_not_ge hgt)
      have hle : E ^ ((1 : O) + 1) ≤ chainValue 3 :=
        (Ordinal.opow_le_opow_right h0E h2le).trans (Ordinal.opow_log_le_self E hc3_ne)
      exact not_lt_of_ge hle hlt2
    · by_contra hlt1
      have hq0 : Ordinal.log E (chainValue 3) = 0 := Order.lt_one_iff.1 (lt_of_not_ge hlt1)
      have hltE : chainValue 3 < E ^ (1 : O) := by
        simpa [hq0] using Ordinal.lt_opow_succ_log_self h1E (chainValue 3)
      exact not_lt_of_ge hge1 hltE
  have h1 := kappaVal_nextEps_nativeChainIndex_eq hR 1
  obtain ⟨_, hkap, _, _, hst, _⟩ := h1
  have hsq : E ^ ((1 : O) + 1) = E * E := by rw [Ordinal.opow_add, Ordinal.opow_one]
  rw [hq1, hsq] at hkap hst
  exact ⟨hq1, hkap, hst⟩

/-- **Uniform-in-level `n ≥ 1` quadratic jump along the entire canonical chain tower:**
for every `n : ℕ`, letting `E := nextEps (nativeChainIndex (n + 1))` and
`q := Ordinal.log E (chainValue (n + 3))`:
- `1 ≤ q`,
- `E < E * E ≤ E ^ (q + 1) = kappaVal R E < coreBound`,
- `chainValue (n + 3) < E ^ (q + 1)`,
- `Stops R (E ^ (q + 1))`. -/
theorem nextEps_nativeChainIndex_succ_quadratic_jump {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) :
    let E := nextEps (nativeChainIndex (n + 1))
    let q := Ordinal.log E (chainValue (n + 3))
    (1 : O) ≤ q ∧
      E < E * E ∧
      E * E ≤ E ^ (q + 1) ∧
      E ^ (q + 1) = kappaVal R E ∧
      chainValue (n + 3) < E ^ (q + 1) ∧
      Stops R (E ^ (q + 1)) ∧
      E ^ (q + 1) < coreBound := by
  let α := nativeChainIndex (n + 1)
  let E := nextEps α
  let q := Ordinal.log E (chainValue (n + 3))
  have hαA : α < A := nativeChainIndex_lt_A (n + 1)
  have epα : (ω : O) ^ α = α := nativeChainIndex_isEps (n + 1)
  have epE : (ω : O) ^ E = E := nextEps_isEps α
  have h1E : (1 : O) < E := eps_one_lt epE
  have h0E : (0 : O) < E := zero_lt_one.trans h1E
  have hEle : E ≤ lhVal α := nextEps_le_lhVal_nativeChainIndex_succ hR n
  obtain ⟨_, h2, h3⟩ := kappaVal_nextEps_quadratic_gap hR hαA epα
  rw [lhVal_nativeChainIndex (n + 1)] at hEle h2 h3
  have h1q : (1 : O) ≤ q := h2.1 hEle
  have hspec := kappaVal_nextEps_nativeChainIndex_eq hR (n + 1)
  obtain ⟨_, hkap, _, _, hst, hcb⟩ := hspec
  have hE_lt_sq : E < E * E := by
    simpa [mul_one] using (Ordinal.isNormal_mul_right h0E).strictMono h1E
  have hsq_le : E * E ≤ E ^ (q + 1) := by
    rw [← hkap]; exact h3.1 h1q
  have hc_lt : chainValue (n + 3) < E ^ (q + 1) :=
    Ordinal.lt_opow_succ_log_self h1E (chainValue (n + 3))
  exact ⟨h1q, hE_lt_sq, hsq_le, hkap.symm, hc_lt, hst, hcb⟩

/-- **Cofinal exact-power `Stops` tower exhausting `coreBound`:**
`⨆ n : ℕ, (nextEps (nativeChainIndex n)) ^ (Ordinal.log ... + 1) = coreBound`. -/
theorem iSup_nextEps_nativeChainIndex_opow_eq_coreBound {R : Rows} (hR : presents (· ≤ 2) false R) :
    (⨆ n : ℕ, (nextEps (nativeChainIndex n)) ^
      (Ordinal.log (nextEps (nativeChainIndex n)) (chainValue (n + 2)) + 1)) = coreBound := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun n => (kappaVal_nextEps_nativeChainIndex_eq hR n).2.2.2.2.2.le
  · rw [coreBound_eq_iSup_chainValue]
    refine Ordinal.iSup_le fun n => ?_
    have h1E : (1 : O) < nextEps (nativeChainIndex n) :=
      eps_one_lt (nextEps_isEps (nativeChainIndex n))
    have hlt : chainValue (n + 2) < (nextEps (nativeChainIndex n)) ^
        (Ordinal.log (nextEps (nativeChainIndex n)) (chainValue (n + 2)) + 1) :=
      Ordinal.lt_opow_succ_log_self h1E (chainValue (n + 2))
    exact hlt.le.trans (Ordinal.le_iSup
      (fun k : ℕ => (nextEps (nativeChainIndex k)) ^
        (Ordinal.log (nextEps (nativeChainIndex k)) (chainValue (k + 2)) + 1)) n)

end CanonicalChainTower

/-! ### 3. Exact `Ordinal.log`-boundedness 5-way TFAE at every `IsEpsLimit L ≤ A` -/

section EpsLimitLogCriteria

/-- **5-way `Ordinal.log`-boundedness TFAE at every `IsEpsLimit L ≤ A`:**
for every epsilon-limit ordinal `L ≤ A` (`ω ^ L = L` and `∀ α < L, nextEps α < L`),
the following five properties are equivalent:
1. `TerminalCapClosed R L`,
2. `∀ s < L, lhVal s < L`,
3. `∀ α < L, (ω : O) ^ α = α → lhVal α < L`,
4. `∀ α < L, (ω : O) ^ α = α → Ordinal.log (nextEps α) (lhVal α) < L`,
5. `∀ α < L, (ω : O) ^ α = α → kappaVal R (nextEps α) < L`. -/
theorem terminalCapClosed_tfae_of_isEpsLimit {R : Rows} (hR : presents (· ≤ 2) false R)
    {L : O} (hLA : L ≤ A) (hL : IsEpsLimit L) :
    (TerminalCapClosed R L ↔ ∀ s < L, lhVal s < L) ∧
    ((∀ s < L, lhVal s < L) ↔ ∀ α < L, (ω : O) ^ α = α → lhVal α < L) ∧
    ((∀ α < L, (ω : O) ^ α = α → lhVal α < L) ↔
      ∀ α < L, (ω : O) ^ α = α → Ordinal.log (nextEps α) (lhVal α) < L) ∧
    ((∀ α < L, (ω : O) ^ α = α → Ordinal.log (nextEps α) (lhVal α) < L) ↔
      ∀ α < L, (ω : O) ^ α = α → kappaVal R (nextEps α) < L) := by
  have hlimL : IsSuccLimit L := eps_isSuccLimit hL.1
  have h12 : TerminalCapClosed R L ↔ ∀ s < L, lhVal s < L :=
    (lhVal_closed_iff_terminalCapClosed hR hLA hL.1).symm
  have h23 : (∀ s < L, lhVal s < L) → ∀ α < L, (ω : O) ^ α = α → lhVal α < L :=
    fun h α hα _ => h α hα
  have h34 : (∀ α < L, (ω : O) ^ α = α → lhVal α < L) →
      ∀ α < L, (ω : O) ^ α = α → Ordinal.log (nextEps α) (lhVal α) < L := by
    intro h α hα epα
    exact (Ordinal.log_le_self (nextEps α) (lhVal α)).trans_lt (h α hα epα)
  have h45 : (∀ α < L, (ω : O) ^ α = α → Ordinal.log (nextEps α) (lhVal α) < L) →
      ∀ α < L, (ω : O) ^ α = α → kappaVal R (nextEps α) < L := by
    intro h α hα epα
    have hkap := (kappaVal_nextEps_unconditional hR (hα.trans_le hLA) epα).2.1
    rw [hkap]
    exact eps_opow_lt hL.1 (hL.2 α hα) (hlimL.succ_lt (h α hα epα))
  have h52 : (∀ α < L, (ω : O) ^ α = α → kappaVal R (nextEps α) < L) →
      ∀ s < L, lhVal s < L := by
    intro h s hs
    let α := nextEps s
    have hαL : α < L := hL.2 s hs
    have epα : (ω : O) ^ α = α := nextEps_isEps s
    have h1E : (1 : O) < nextEps α := eps_one_lt (nextEps_isEps α)
    have hkap := (kappaVal_nextEps_unconditional hR (hαL.trans_le hLA) epα).2.1
    have hlt1 : lhVal s < lhVal α := lhVal_strictMono (lt_nextEps s) (hαL.trans_le hLA)
    have hlt2 : lhVal α < (nextEps α) ^ (Ordinal.log (nextEps α) (lhVal α) + 1) :=
      Ordinal.lt_opow_succ_log_self h1E (lhVal α)
    rw [← hkap] at hlt2
    exact (hlt1.trans hlt2).trans (h α hαL epα)
  exact ⟨h12, ⟨h23, fun h => h52 (h45 (h34 h))⟩, ⟨h34, fun h => h23 (h52 (h45 h))⟩,
    ⟨h45, fun h => h34 (h23 (h52 h))⟩⟩

/-- **Explicit cofinal power-wall `Stops` theorem for any `IsEpsLimit L ≤ A`:**
if `∀ α < L, ω^α = α → Ordinal.log (nextEps α) (lhVal α) < L`, then for every `x < L`
the explicit power ordinal `X := (nextEps (nextEps x)) ^ (Ordinal.log ... + 1)` satisfies
`x < X < L`, `OpenWall R X`, `Min1 (R 1) X`, and `Stops R X`; moreover
`TerminalCapClosed R L`, `Stops R L`, `OpenWall R L`, `Min1 (R 1) L`, and `L ≤ coreBound`. -/
theorem stops_of_isEpsLimit_log_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    {L : O} (hLA : L ≤ A) (hL : IsEpsLimit L)
    (hlog : ∀ α < L, (ω : O) ^ α = α → Ordinal.log (nextEps α) (lhVal α) < L) :
    (∀ x < L,
      let α := nextEps x
      let E := nextEps α
      let X := E ^ (Ordinal.log E (lhVal α) + 1)
      x < X ∧ X < L ∧ OpenWall R X ∧ Min1 (R 1) X ∧ Stops R X) ∧
    TerminalCapClosed R L ∧
    Stops R L ∧ OpenWall R L ∧ Min1 (R 1) L ∧ L ≤ coreBound := by
  obtain ⟨h12, h23, h34, h45⟩ := terminalCapClosed_tfae_of_isEpsLimit hR hLA hL
  have h5 := h45.1 hlog
  have hcap : TerminalCapClosed R L := h12.2 (h23.2 (h34.2 hlog))
  obtain ⟨hst, hmin, hopen, hcb⟩ := stops_and_walls_of_terminalCapClosed_le hR hLA hL.1 hcap
  refine ⟨?_, hcap, hst, hopen, hmin, hcb⟩
  intro x hx
  let α := nextEps x
  let E := nextEps α
  let q := Ordinal.log E (lhVal α)
  have hαL : α < L := hL.2 x hx
  have epα : (ω : O) ^ α = α := nextEps_isEps x
  have h0E : (0 : O) < E := eps_pos (nextEps_isEps α)
  obtain ⟨_, hkap, hminX, hopenX, hstX, _⟩ :=
    kappaVal_nextEps_unconditional hR (hαL.trans_le hLA) epα
  have hEX : E ≤ E ^ (q + 1) := by
    simpa [Ordinal.opow_one] using
      Ordinal.opow_le_opow_right h0E (Order.one_le_iff_pos.2 (lt_of_le_of_lt (zero_le (a := q)) (lt_add_one q)))
  have hxX : x < E ^ (q + 1) := ((lt_nextEps x).trans (lt_nextEps α)).trans_le hEX
  have hXL : E ^ (q + 1) < L := by rw [← hkap]; exact h5 α hαL epα
  exact ⟨hxX, hXL, hopenX, hminX, hstX⟩

/-- **Exact `Ordinal.log` characterization of `A = coreBound`:**
`A = coreBound ↔ ∀ α < A, (ω : O) ^ α = α → Ordinal.log (nextEps α) (lhVal α) < A`. -/
theorem answer_eq_coreBound_iff_forall_eps_log_lt {R : Rows} (hR : presents (· ≤ 2) false R) :
    A = coreBound ↔
      ∀ α < A, (ω : O) ^ α = α → Ordinal.log (nextEps α) (lhVal α) < A := by
  obtain ⟨_, h23, h34, _⟩ := terminalCapClosed_tfae_of_isEpsLimit hR le_rfl (isEpsLimit_A hR)
  rw [answer_eq_coreBound_iff_lhVal]
  exact h23.trans h34

/-- **Uniform Wilken-tower `Stops` criterion via `Ordinal.log`:**
when `oneInf stdΩ ≤ A`, if `∀ α < oneInf stdΩ, ω^α = α → Ordinal.log (nextEps α) (lhVal α) < oneInf stdΩ`,
then every finite level `towerID m` is strictly dominated by an explicit native power-wall
`OpenWall`/`Stops` ordinal `< oneInf stdΩ`, yielding `Stops R (oneInf stdΩ)` and
`oneInf stdΩ ≤ coreBound`. -/
theorem stops_oneInf_of_forall_eps_log_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    (hWA : oneInf stdΩ ≤ A)
    (hlog : ∀ α < oneInf stdΩ, (ω : O) ^ α = α → Ordinal.log (nextEps α) (lhVal α) < oneInf stdΩ) :
    (∀ m : ℕ,
      let α := nextEps (towerID m)
      let E := nextEps α
      let X := E ^ (Ordinal.log E (lhVal α) + 1)
      towerID m < X ∧ X < oneInf stdΩ ∧ OpenWall R X ∧ Stops R X) ∧
    Stops R (oneInf stdΩ) ∧ oneInf stdΩ ≤ coreBound := by
  obtain ⟨hwit, _, hst, _, _, hcb⟩ :=
    stops_of_isEpsLimit_log_lt hR hWA isEpsLimit_oneInf hlog
  refine ⟨fun m => ?_, hst, hcb⟩
  obtain ⟨h1, h2, h3, _, h5⟩ := hwit (towerID m) (towerID_lt_W m)
  exact ⟨h1, h2, h3, h5⟩

/-- **Exact `Ordinal.log` characterization of native-vs-Wilken `κ`-agreement at every positive
Wilken tower level `towerID (m + 1) < A`:**
`kappaVal R (towerID (m + 1)) = paperGlobalPrincipal (towerID (m + 1))`
iff `∀ α < towerID (m + 1), ω^α = α → Ordinal.log (nextEps α) (lhVal α) < towerID (m + 1)`. -/
theorem towerID_succ_kappa_agreement_iff_log_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    (m : ℕ) (hA : towerID (m + 1) < A) :
    kappaVal R (towerID (m + 1)) = paperGlobalPrincipal (towerID (m + 1)) ↔
      ∀ α < towerID (m + 1), (ω : O) ^ α = α →
        Ordinal.log (nextEps α) (lhVal α) < towerID (m + 1) := by
  obtain ⟨h12, h23, h34, _⟩ :=
    terminalCapClosed_tfae_of_isEpsLimit hR hA.le (isEpsLimit_towerID_succ m)
  rw [towerID_kappa_agreement_iff_terminalCapClosed hR hA]
  exact h12.trans (h23.trans h34)

end EpsLimitLogCriteria

/-! ### 4. `< ε₀` sanity checks via `R1Calculator` (`by decide`) -/

section R1SanityChecks

open R1Calculator

private def nZero : NONote := ⟨.zero, by decide⟩
private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.1 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd nOne.1 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.1 1 .zero, by decide⟩
private def nOmegaSqPlus2 : NONote :=
  ⟨.oadd nTwo.1 1 (.oadd .zero 2 .zero), by decide⟩

theorem r1_endpoint_zero : endpoint nZero.val = nZero.val := by decide
theorem r1_endpoint_one : endpoint nOne.val = nOne.val := by decide
theorem r1_endpoint_omega : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1_endpoint_omegaSq : endpoint nOmegaSq.val = nOmegaSqPlus2.val := by decide
theorem r1_interval_omega_omegaPlus1 : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1_interval_omega_omegaSq : intervalCheck nOmega nOmegaSq = false := by decide
theorem r1_interval_omegaSq_omegaSqPlus2 :
    intervalCheck nOmegaSq nOmegaSqPlus2 = true := by decide

end R1SanityChecks

end LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw

#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.eps_opow_lt
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.kappaVal_nextEps_unconditional
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.kappaVal_nextEps_eq_self_iff_unconditional
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.kappaVal_nextEps_quadratic_gap
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.not_kappaVal_nextEps_between_self_and_sq
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.kappaVal_nextEps_iter_unconditional
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.kappaVal_nextEps_nativeChainIndex_eq
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.kappaVal_nextEps_nativeChainIndex_zero_eq
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.kappaVal_nextEps_nativeChainIndex_one_eq
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.nextEps_nativeChainIndex_succ_quadratic_jump
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.iSup_nextEps_nativeChainIndex_opow_eq_coreBound
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.terminalCapClosed_tfae_of_isEpsLimit
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.stops_of_isEpsLimit_log_lt
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.answer_eq_coreBound_iff_forall_eps_log_lt
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.stops_oneInf_of_forall_eps_log_lt
#print axioms LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw.towerID_succ_kappa_agreement_iff_log_lt
