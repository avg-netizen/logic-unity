import LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
import LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
import LogicUnity.CrossRepo.DotWilkenBridgeSquareThreshold
import LogicUnity.CrossRepo.DotWilkenHeightGammaStops
import LogicUnity.CrossRepo.HeightThetaGammaZero
import R1Calculator

/-!
# HEIGHT (`Stops`): Exact Successor-Epsilon Wall-Log Law, Epsilon-Barrier Persistence for `nextEpsLimit`,
and Unconditional `Γ₀ ≤ nativeChainIndex 1`

Advances `ROADMAP.md` Queue #1 (`HEIGHT`, `C = W`, **Stops** priority) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), building on `HeightStopsUniformNextEpsLaw`,
`HeightChainIndexMuDichotomy`, `DotWilkenBridgeNativeMu` (`pureMu_eq_omega_at_nextEps`),
`DotWilkenBridgeSquareThreshold` (`lhVal_lt_kappa_mul_base_of_mu_le`), and
`DotWilkenHeightGammaStops` (`no_self_exceeding_below_gamma0`):

1. **Exact successor-epsilon wall-log law for every epsilon `α < A`:**
   - `lhVal_nextEps_lt_kappa_mul`: for every `α < A`, `kappaVal R (nextEps α) ≤ lhVal (nextEps α) < kappaVal R (nextEps α) * nextEps α`.
   - `lhVal_nextEps_between_opow_log`: for every epsilon `α < A`, with `E := nextEps α` and `q := Ordinal.log E (lhVal α)`,
     `E ^ (q + 1) ≤ lhVal E < E ^ (q + 2)`.
   - `log_nextEps_lhVal_nextEps_eq_succ`: exact log-shift identity
     `Ordinal.log (nextEps α) (lhVal (nextEps α)) = Ordinal.log (nextEps α) (lhVal α) + 1`.
   - `lhVal_alpha1Plus_sharp_cubic_bound`: sharpens `RelativeEdgeStopsPure.lhVal_alpha1Plus_lt`
     (`lhVal α₁⁺ < α₁⁺⁺`) to the exact cubic window `α₁⁺ ^ 2 ≤ lhVal α₁⁺ < α₁⁺ ^ 3`
     and `Ordinal.log α₁⁺ (lhVal α₁⁺) = 2`.

2. **Epsilon-barrier persistence and exact `nextEpsLimit` `κ`-fixity / `Stops` TFAE:**
   - `lhVal_nextEps_iter_lt_of_lt`: for every epsilon `α < A`, every epsilon `E`, and every `j : ℕ`,
     if `nextEps^[j] α < E` and `lhVal α < E`, then `lhVal (nextEps^[j] α) < E`.
   - `lhVal_nextEps_lt_nextEps_two_tfae`: exact 5-way TFAE at `E₂ := nextEps (nextEps α)`:
     `lhVal α < E₂ ↔ Ordinal.log E₁ (lhVal α) < E₂ ↔ kappaVal R E₁ < E₂ ↔ lhVal E₁ < E₂ ↔ kappaVal R E₂ = E₂`.
   - `nextEpsLimit_kappa_fix_tfae`: for every epsilon `α < A`, with `L := nextEpsLimit α < A`,
     `lhVal α < L ↔ (∀ k, lhVal (nextEps^[k] α) < L) ↔ (∀ s < L, lhVal s < L) ↔ TerminalCapClosed R L ↔ kappaVal R L = L`.
   - `nextEpsLimit_stops_and_tail_fix_of_lhVal_lt`: when `lhVal α < nextEpsLimit α`,
     `nextEpsLimit α` is `TerminalCapClosed` / `κ`-fixed / `OpenWall` / `Stops` (`< coreBound`),
     and `nextEps^[k + 1] α` stabilizes to `κ`-fixed `Stops` points for all sufficiently large `k`.
   - `chainValue_lt_nextEpsLimit_iff_stops`: exact all-level `nativeChainIndex n` transfer
     `chainValue (n + 2) < nextEpsLimit (nativeChainIndex n) ↔ kappaVal R (nextEpsLimit (nativeChainIndex n)) = nextEpsLimit (nativeChainIndex n)`.

3. **Unconditional `Γ₀ ≤ nativeChainIndex 1`, `Γ₀ < chainValue 3`, and `Γ₀` `Stops` package:**
   - `gamma0_le_nativeChainIndex_one`: `(Γ₀ : O) ≤ nativeChainIndex 1`.
   - `stops_of_eps_le_gamma0`: every epsilon `E ≤ Γ₀` (including `veblen ω 0` and `Γ₀`) satisfies
     `TerminalCapClosed R E`, `kappaVal R E = E`, `Min1 (R 1) E`, `OpenWall R E`, `Stops R E`, and `∀ s < E, lhVal s < E`.
   - `gamma0_lt_chainValue_three`: `(Γ₀ : O) < nextEps (nativeChainIndex 1)` and `(Γ₀ : O) < chainValue 3`.
   - `gamma0_lt_nativeChainIndex_one_iff`: `(Γ₀ : O) < nativeChainIndex 1 ↔ muVal R (Γ₀ : O) < nextEps (Γ₀ : O)`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightStopsSuccessorWalls

open Classical Ordinal OriginalProblems.Patterns
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight
  (nativeChainIndex nativeChainIndex_lt_A iSup_nativeChainIndex no_self_exceeding_below_gamma0)
open LogicUnity.CrossRepo.AnswerCoreChainFixed (lhVal_nativeChainIndex)
open LogicUnity.CrossRepo.DotWilkenBridgeNativeMu (pureMu_eq_omega_at_nextEps)
open LogicUnity.CrossRepo.DotWilkenBridgeSquareThreshold (lhVal_lt_kappa_mul_base_of_mu_le)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps
   kappaVal_eq_self_iff_terminalCapClosed stops_and_walls_of_terminalCapClosed_le)
open LogicUnity.CrossRepo.HeightStopsKappaOrbits (nativeChainIndex_isEps nextEps_lt_A)
open LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
  (eps_opow_lt nextEps_iter_lt_A nextEps_iter_isEps kappaVal_nextEps_unconditional
   kappaVal_nextEps_eq_self_iff_unconditional kappaVal_nextEps_nativeChainIndex_eq
   kappaVal_nextEps_nativeChainIndex_one_eq terminalCapClosed_tfae_of_isEpsLimit)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
  (IsEpsLimit isEpsLimit_iSup nativeChainIndex_strictMono nextEps_le_mu_nativeChainIndex_succ
   stops_and_walls_of_eps_le_nativeChainIndex_one lhVal_lt_nativeChainIndex_one)
open LogicUnity.CrossRepo.NativeMuFirstLevel
  (nativeChainIndex_one_isLeast_mu chainValue_three)
open LogicUnity.CrossRepo.RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal lhVal_strictMono kappaVal_le_lhVal kappaVal_lt_coreBound)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)

/-! ### 0. Small arithmetic helpers -/

section Helpers

private theorem eps_one_lt {E : O} (ep : (ω : O) ^ E = E) : (1 : O) < E :=
  (admissible_epsilon ep).1

private theorem eps_pos {E : O} (ep : (ω : O) ^ E = E) : (0 : O) < E :=
  zero_lt_one.trans (eps_one_lt ep)

private theorem eps_omega0_lt {E : O} (ep : (ω : O) ^ E = E) : (ω : O) < E := by
  simpa [Ordinal.opow_one] using
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (eps_one_lt ep)).trans_eq ep

private theorem eps_isSuccLimit {E : O} (ep : (ω : O) ^ E = E) : IsSuccLimit E :=
  ep ▸ isSuccLimit_omega0_opow (eps_pos ep)

private theorem log_eq_of_opow_le_lt {b x y : O} (hb : (1 : O) < b)
    (hle : b ^ y ≤ x) (hlt : x < b ^ (y + 1)) :
    Ordinal.log b x = y := by
  have hb0 : (0 : O) < b := zero_lt_one.trans hb
  have hx0 : x ≠ 0 := ((Ordinal.opow_pos y hb0).trans_le hle).ne'
  apply le_antisymm
  · by_contra hgt
    have hy1 : y + 1 ≤ Ordinal.log b x := Order.add_one_le_of_lt (lt_of_not_ge hgt)
    have hpow : b ^ (y + 1) ≤ x :=
      (Ordinal.opow_le_opow_right hb0 hy1).trans (Ordinal.opow_log_le_self b hx0)
    exact not_lt_of_ge hpow hlt
  · by_contra hlt_log
    have hlog1 : Ordinal.log b x + 1 ≤ y := Order.add_one_le_of_lt (lt_of_not_ge hlt_log)
    have hpow : x < b ^ y :=
      (Ordinal.lt_opow_succ_log_self hb x).trans_le (Ordinal.opow_le_opow_right hb0 hlog1)
    exact not_lt_of_ge hle hpow

end Helpers

/-! ### 1. Exact successor-epsilon wall-log law for every `α < A` -/

section SuccessorWallLogLaw

/-- **Unconditional one-step wall bound at every successor epsilon `nextEps α` (`α < A`):**
`kappaVal R (nextEps α) ≤ lhVal (nextEps α) < kappaVal R (nextEps α) * nextEps α`. -/
theorem lhVal_nextEps_lt_kappa_mul {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) :
    let E := nextEps α
    kappaVal R E ≤ lhVal E ∧ lhVal E < kappaVal R E * E := by
  let E := nextEps α
  have hEA : E < A := nextEps_lt_A hαA
  have epE : (ω : O) ^ E = E := nextEps_isEps α
  have hmu : muVal R E ≤ E := by
    rw [pureMu_eq_omega_at_nextEps hR hαA]
    exact (eps_omega0_lt epE).le
  exact ⟨kappaVal_le_lhVal hR hEA, lhVal_lt_kappa_mul_base_of_mu_le hR hEA epE hmu⟩

/-- **Exact power window for `lhVal (nextEps α)` at every epsilon ordinal `α < A`:**
letting `E := nextEps α` and `q := Ordinal.log E (lhVal α)`,
`E ^ (q + 1) ≤ lhVal E < E ^ (q + 2)`. -/
theorem lhVal_nextEps_between_opow_log {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α) :
    let E := nextEps α
    let q := Ordinal.log E (lhVal α)
    E ^ (q + 1) ≤ lhVal E ∧ lhVal E < E ^ (q + 2) := by
  let E := nextEps α
  let q := Ordinal.log E (lhVal α)
  have hkap : kappaVal R E = E ^ (q + 1) := (kappaVal_nextEps_unconditional hR hαA epα).2.1
  obtain ⟨hlo, hhi⟩ := lhVal_nextEps_lt_kappa_mul hR hαA
  rw [hkap] at hlo hhi
  have hmul : E ^ (q + 1) * E = E ^ (q + 2) := by
    calc E ^ (q + 1) * E = E ^ (q + 1) * E ^ (1 : O) := by rw [Ordinal.opow_one]
      _ = E ^ ((q + 1) + 1) := (Ordinal.opow_add _ _ _).symm
      _ = E ^ (q + 2) := by rw [add_assoc]; norm_num
  rw [hmul] at hhi
  exact ⟨hlo, hhi⟩

/-- **Exact successor-epsilon `Ordinal.log` shift identity (unconditional for every epsilon `α < A`):**
`Ordinal.log (nextEps α) (lhVal (nextEps α)) = Ordinal.log (nextEps α) (lhVal α) + 1`. -/
theorem log_nextEps_lhVal_nextEps_eq_succ {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α) :
    let E := nextEps α
    Ordinal.log E (lhVal E) = Ordinal.log E (lhVal α) + 1 := by
  let E := nextEps α
  let q := Ordinal.log E (lhVal α)
  have h1E : (1 : O) < E := eps_one_lt (nextEps_isEps α)
  obtain ⟨hlo, hhi⟩ := lhVal_nextEps_between_opow_log hR hαA epα
  have hhi' : lhVal E < E ^ ((q + 1) + 1) := by
    simpa [add_assoc, show (1 : O) + 1 = 2 by norm_num] using hhi
  exact log_eq_of_opow_le_lt h1E hlo hhi'

/-- **All-level successor-epsilon wall window along `nativeChainIndex n` (`n : ℕ`):**
with `E := nextEps (nativeChainIndex n)` and `q := Ordinal.log E (chainValue (n + 2))`,
`E ^ (q + 1) ≤ lhVal E < E ^ (q + 2)` and `Ordinal.log E (lhVal E) = q + 1`. -/
theorem log_nextEps_lhVal_nativeChainIndex_eq_succ {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) :
    let E := nextEps (nativeChainIndex n)
    let q := Ordinal.log E (chainValue (n + 2))
    E ^ (q + 1) ≤ lhVal E ∧ lhVal E < E ^ (q + 2) ∧ Ordinal.log E (lhVal E) = q + 1 := by
  have hαA : nativeChainIndex n < A := nativeChainIndex_lt_A n
  have epα : (ω : O) ^ nativeChainIndex n = nativeChainIndex n := nativeChainIndex_isEps n
  obtain ⟨hlo, hhi⟩ := lhVal_nextEps_between_opow_log hR hαA epα
  have hlog := log_nextEps_lhVal_nextEps_eq_succ hR hαA epα
  rw [lhVal_nativeChainIndex n] at hlo hhi hlog
  exact ⟨hlo, hhi, hlog⟩

/-- **Sharp cubic window for `lhVal α₁⁺` (`α₁⁺ := nextEps (nativeChainIndex 1)`):**
sharpens `RelativeEdgeStopsPure.lhVal_alpha1Plus_lt` (`lhVal α₁⁺ < α₁⁺⁺`) to
`α₁⁺ ^ 2 ≤ lhVal α₁⁺ < α₁⁺ ^ 3 < α₁⁺⁺` and `Ordinal.log α₁⁺ (lhVal α₁⁺) = 2`. -/
theorem lhVal_alpha1Plus_sharp_cubic_bound {R : Rows} (hR : presents (· ≤ 2) false R) :
    let E := nextEps (nativeChainIndex 1)
    E ^ (2 : O) ≤ lhVal E ∧ lhVal E < E ^ (3 : O) ∧
      E ^ (3 : O) < nextEps E ∧ Ordinal.log E (lhVal E) = 2 := by
  let E := nextEps (nativeChainIndex 1)
  obtain ⟨hq1, _, _⟩ := kappaVal_nextEps_nativeChainIndex_one_eq hR
  obtain ⟨hlo, hhi, hlog⟩ := log_nextEps_lhVal_nativeChainIndex_eq_succ hR 1
  rw [hq1] at hlo hhi hlog
  have h12 : (1 : O) + 1 = 2 := by norm_num
  have h13 : (1 : O) + 2 = 3 := by norm_num
  rw [h12] at hlo hlog
  rw [h13] at hhi
  have h3lt : (3 : O) < nextEps E :=
    (Ordinal.natCast_lt_omega0 3).trans (eps_omega0_lt (nextEps_isEps E))
  have hcube : E ^ (3 : O) < nextEps E :=
    eps_opow_lt (nextEps_isEps E) (lt_nextEps E) h3lt
  exact ⟨hlo, hhi, hcube, hlog⟩

end SuccessorWallLogLaw

/-! ### 2. Epsilon-barrier persistence & exact `nextEpsLimit α` `κ`-fixity / `Stops` TFAE -/

section NextEpsLimitPersistence

/-- The first limit of epsilon ordinals above `α`: `nextEpsLimit α := ⨆ k : ℕ, nextEps^[k] α`. -/
noncomputable def nextEpsLimit (α : O) : O := ⨆ k : ℕ, nextEps^[k] α

private theorem nextEps_iter_strictMono (α : O) : StrictMono (fun k : ℕ => nextEps^[k] α) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [Function.iterate_succ_apply']
  exact lt_nextEps _

theorem nextEps_iter_lt_nextEpsLimit (α : O) (k : ℕ) :
    nextEps^[k] α < nextEpsLimit α :=
  (nextEps_iter_strictMono α (Nat.lt_succ_self k)).trans_le
    (Ordinal.le_iSup (fun j : ℕ => nextEps^[j] α) (k + 1))

theorem isEpsLimit_nextEpsLimit (α : O) : IsEpsLimit (nextEpsLimit α) := by
  have hsup : nextEpsLimit α = ⨆ k : ℕ, nextEps^[k + 1] α := by
    apply le_antisymm
    · refine Ordinal.iSup_le fun k => ?_
      cases k with
      | zero =>
        exact (lt_nextEps α).le.trans (Ordinal.le_iSup (fun j : ℕ => nextEps^[j + 1] α) 0)
      | succ k => exact Ordinal.le_iSup (fun j : ℕ => nextEps^[j + 1] α) k
    · exact Ordinal.iSup_le fun k => Ordinal.le_iSup (fun j : ℕ => nextEps^[j] α) (k + 1)
  rw [hsup]
  refine isEpsLimit_iSup (fun k => ?_) (fun k => ?_)
  · rw [Function.iterate_succ_apply']
    exact nextEps_isEps _
  · rw [← hsup]
    exact nextEps_iter_lt_nextEpsLimit α (k + 1)

/-- Every `nativeChainIndex (n + 1)` is a limit of epsilon ordinals (`nextEps` never hits it). -/
theorem nativeChainIndex_succ_isEpsLimit {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    IsEpsLimit (nativeChainIndex (n + 1)) := by
  refine ⟨nativeChainIndex_isEps (n + 1), fun β hβ => ?_⟩
  have hle : nextEps β ≤ nativeChainIndex (n + 1) :=
    nextEps_le_of_lt_eps hβ (nativeChainIndex_isEps (n + 1))
  refine hle.lt_of_ne fun heq => ?_
  have hmu_eq : muVal R (nextEps β) = ω :=
    pureMu_eq_omega_at_nextEps hR (hβ.trans (nativeChainIndex_lt_A (n + 1)))
  have hmu_ge : nextEps (nativeChainIndex (n + 1)) ≤ muVal R (nativeChainIndex (n + 1)) :=
    nextEps_le_mu_nativeChainIndex_succ hR n
  rw [← heq, hmu_eq] at hmu_ge
  exact (eps_omega0_lt (nextEps_isEps (nextEps β))).not_ge hmu_ge

theorem nextEpsLimit_nativeChainIndex_le_succ {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    nextEpsLimit (nativeChainIndex n) ≤ nativeChainIndex (n + 1) := by
  have hlim := nativeChainIndex_succ_isEpsLimit hR n
  refine Ordinal.iSup_le fun k => ?_
  have hlt : ∀ m : ℕ, nextEps^[m] (nativeChainIndex n) < nativeChainIndex (n + 1) := by
    intro m
    induction m with
    | zero => exact nativeChainIndex_strictMono (Nat.lt_succ_self n)
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hlim.2 _ ih
  exact (hlt k).le

theorem nextEpsLimit_lt_A {R : Rows} (hR : presents (· ≤ 2) false R) {α : O} (hα : α < A) :
    nextEpsLimit α < A := by
  rw [← iSup_nativeChainIndex] at hα
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hα
  have hmono : nextEpsLimit α ≤ nextEpsLimit (nativeChainIndex n) := by
    refine Ordinal.iSup_le fun k => ?_
    have hstep : ∀ m : ℕ, nextEps^[m] α ≤ nextEps^[m] (nativeChainIndex n) := by
      intro m
      induction m with
      | zero => exact hn.le
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact nextEps_le_of_lt_eps (ih.trans_lt (lt_nextEps _)) (nextEps_isEps _)
    exact (hstep k).trans (Ordinal.le_iSup (fun j : ℕ => nextEps^[j] (nativeChainIndex n)) k)
  exact hmono.trans_lt
    ((nextEpsLimit_nativeChainIndex_le_succ hR n).trans_lt (nativeChainIndex_lt_A (n + 1)))

/-- **Epsilon-barrier persistence (all `j : ℕ`, unconditional):**
for every epsilon ordinal `α < A`, every epsilon ordinal `E`, and every `j : ℕ`,
if `nextEps^[j] α < E` and `lhVal α < E`, then `lhVal (nextEps^[j] α) < E`. -/
theorem lhVal_nextEps_iter_lt_of_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    {α E : O} (hαA : α < A) (epα : (ω : O) ^ α = α) (epE : (ω : O) ^ E = E) :
    ∀ j : ℕ, nextEps^[j] α < E → lhVal α < E → lhVal (nextEps^[j] α) < E
  | 0, _, hlh => hlh
  | j + 1, hjE, hlh => by
    rw [Function.iterate_succ_apply'] at hjE ⊢
    have hjlt : nextEps^[j] α < E := (lt_nextEps _).trans hjE
    have hprev : lhVal (nextEps^[j] α) < E := lhVal_nextEps_iter_lt_of_lt hR hαA epα epE j hjlt hlh
    have hjA : nextEps^[j] α < A := nextEps_iter_lt_A hαA j
    have hjEp : (ω : O) ^ (nextEps^[j] α) = nextEps^[j] α := nextEps_iter_isEps epα j
    obtain ⟨_, hhi⟩ := lhVal_nextEps_between_opow_log hR hjA hjEp
    have hqlt : Ordinal.log (nextEps (nextEps^[j] α)) (lhVal (nextEps^[j] α)) < E :=
      (Ordinal.log_le_self _ _).trans_lt hprev
    have hq2lt : Ordinal.log (nextEps (nextEps^[j] α)) (lhVal (nextEps^[j] α)) + 2 < E := by
      have hlimE : IsSuccLimit E := eps_isSuccLimit epE
      have h1 : Ordinal.log (nextEps (nextEps^[j] α)) (lhVal (nextEps^[j] α)) + 1 < E :=
        hlimE.succ_lt hqlt
      have h2 : Ordinal.log (nextEps (nextEps^[j] α)) (lhVal (nextEps^[j] α)) + 1 + 1 < E :=
        hlimE.succ_lt h1
      simpa [add_assoc, show (1 : O) + 1 = 2 by norm_num] using h2
    exact hhi.trans (eps_opow_lt epE hjE hq2lt)

/-- **5-way unconditional TFAE at `E₂ := nextEps (nextEps α)` for every epsilon `α < A`:**
`lhVal α < E₂ ↔ Ordinal.log E₁ (lhVal α) < E₂ ↔ kappaVal R E₁ < E₂ ↔ lhVal E₁ < E₂ ↔ kappaVal R E₂ = E₂`. -/
theorem lhVal_nextEps_lt_nextEps_two_tfae {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α) :
    let E₁ := nextEps α
    let E₂ := nextEps E₁
    (lhVal α < E₂ ↔ Ordinal.log E₁ (lhVal α) < E₂) ∧
    (Ordinal.log E₁ (lhVal α) < E₂ ↔ kappaVal R E₁ < E₂) ∧
    (kappaVal R E₁ < E₂ ↔ lhVal E₁ < E₂) ∧
    (lhVal E₁ < E₂ ↔ kappaVal R E₂ = E₂) := by
  let E₁ := nextEps α
  let E₂ := nextEps E₁
  have hE1A : E₁ < A := nextEps_lt_A hαA
  have epE1 : (ω : O) ^ E₁ = E₁ := nextEps_isEps α
  have epE2 : (ω : O) ^ E₂ = E₂ := nextEps_isEps E₁
  have hkap1 : kappaVal R E₁ = E₁ ^ (Ordinal.log E₁ (lhVal α) + 1) :=
    (kappaVal_nextEps_unconditional hR hαA epα).2.1
  have h12 : lhVal α < E₂ → Ordinal.log E₁ (lhVal α) < E₂ := fun h =>
    (Ordinal.log_le_self E₁ (lhVal α)).trans_lt h
  have h23 : Ordinal.log E₁ (lhVal α) < E₂ → kappaVal R E₁ < E₂ := fun hq => by
    rw [hkap1]
    exact eps_opow_lt epE2 (lt_nextEps E₁) ((eps_isSuccLimit epE2).succ_lt hq)
  have h34 : kappaVal R E₁ < E₂ → lhVal E₁ < E₂ := fun hkaplt => by
    obtain ⟨_, hhi⟩ := lhVal_nextEps_lt_kappa_mul hR hαA
    have hmul : IsPrincipal (· * ·) E₂ := by
      have h : (ω : O) ^ ((ω : O) ^ E₂) = E₂ := by rw [epE2, epE2]
      exact h ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E₂
    exact hhi.trans (hmul hkaplt (lt_nextEps E₁))
  have h45 : lhVal E₁ < E₂ ↔ kappaVal R E₂ = E₂ :=
    (kappaVal_nextEps_eq_self_iff_unconditional hR hE1A epE1).1.symm
  have h41 : lhVal E₁ < E₂ → lhVal α < E₂ := fun h =>
    (lhVal_strictMono (lt_nextEps α) hE1A).trans h
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩,
    ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩,
    h45⟩

/-- **Exact `nextEpsLimit α` `κ`-fixity / `Stops` 5-way TFAE (unconditional for every epsilon `α < A`):**
with `L := nextEpsLimit α < A`, the following five conditions are equivalent:
1. `lhVal α < L`,
2. `∀ k : ℕ, lhVal (nextEps^[k] α) < L`,
3. `∀ s < L, lhVal s < L`,
4. `TerminalCapClosed R L`,
5. `kappaVal R L = L`. -/
theorem nextEpsLimit_kappa_fix_tfae {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α) :
    let L := nextEpsLimit α
    (lhVal α < L ↔ ∀ k : ℕ, lhVal (nextEps^[k] α) < L) ∧
    ((∀ k : ℕ, lhVal (nextEps^[k] α) < L) ↔ ∀ s < L, lhVal s < L) ∧
    ((∀ s < L, lhVal s < L) ↔ TerminalCapClosed R L) ∧
    (TerminalCapClosed R L ↔ kappaVal R L = L) := by
  let L := nextEpsLimit α
  have hLA : L < A := nextEpsLimit_lt_A hR hαA
  have hL : IsEpsLimit L := isEpsLimit_nextEpsLimit α
  have h12 : lhVal α < L ↔ ∀ k : ℕ, lhVal (nextEps^[k] α) < L := by
    constructor
    · intro hlh k
      exact lhVal_nextEps_iter_lt_of_lt hR hαA epα hL.1 k (nextEps_iter_lt_nextEpsLimit α k) hlh
    · intro hall
      simpa using hall 0
  have h23 : (∀ k : ℕ, lhVal (nextEps^[k] α) < L) ↔ ∀ s < L, lhVal s < L := by
    constructor
    · intro hall s hs
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hs
      exact (lhVal_strictMono hk (nextEps_iter_lt_A hαA k)).trans (hall k)
    · intro hall k
      exact hall _ (nextEps_iter_lt_nextEpsLimit α k)
  have h34 : (∀ s < L, lhVal s < L) ↔ TerminalCapClosed R L :=
    (terminalCapClosed_tfae_of_isEpsLimit hR hLA.le hL).1.symm
  have h45 : TerminalCapClosed R L ↔ kappaVal R L = L :=
    (kappaVal_eq_self_iff_terminalCapClosed hR hLA hL.1).symm
  exact ⟨h12, h23, h34, h45⟩

/-- **Full `Stops` & tail-stabilization package at `nextEpsLimit α` whenever `lhVal α < nextEpsLimit α`:**
if `α < A` is epsilon and `lhVal α < nextEpsLimit α`, then `L := nextEpsLimit α` is
`TerminalCapClosed`, `κ`-fixed, `Min1`, `OpenWall`, `Stops` (`< coreBound`), AND there exists `k₀ : ℕ`
such that for every `k ≥ k₀`, `lhVal (nextEps^[k] α) < nextEps^[k + 1] α`,
`kappaVal R (nextEps^[k + 1] α) = nextEps^[k + 1] α`, and `Stops R (nextEps^[k + 1] α)`. -/
theorem nextEpsLimit_stops_and_tail_fix_of_lhVal_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (epα : (ω : O) ^ α = α) (hlh : lhVal α < nextEpsLimit α) :
    let L := nextEpsLimit α
    L < A ∧ IsEpsLimit L ∧ TerminalCapClosed R L ∧ kappaVal R L = L ∧
      Min1 (R 1) L ∧ OpenWall R L ∧ Stops R L ∧ L < coreBound ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        lhVal (nextEps^[k] α) < nextEps^[k + 1] α ∧
        kappaVal R (nextEps^[k + 1] α) = nextEps^[k + 1] α ∧
        Stops R (nextEps^[k + 1] α) := by
  let L := nextEpsLimit α
  have hLA : L < A := nextEpsLimit_lt_A hR hαA
  have hL : IsEpsLimit L := isEpsLimit_nextEpsLimit α
  obtain ⟨h12, h23, h34, h45⟩ := nextEpsLimit_kappa_fix_tfae hR hαA epα
  have hcap : TerminalCapClosed R L := h34.1 (h23.1 (h12.1 hlh))
  have hkap : kappaVal R L = L := h45.1 hcap
  obtain ⟨hst, hmin, hopen, _⟩ := stops_and_walls_of_terminalCapClosed_le hR hLA.le hL.1 hcap
  have hcb : L < coreBound := hkap ▸ kappaVal_lt_coreBound hR hLA
  obtain ⟨k₀, hk₀⟩ := Ordinal.lt_iSup_iff.1 hlh
  refine ⟨hLA, hL, hcap, hkap, hmin, hopen, hst, hcb, k₀, fun k hk => ?_⟩
  have hltE : nextEps^[k] α < nextEps^[k + 1] α :=
    nextEps_iter_strictMono α (Nat.lt_succ_self k)
  have hEep : (ω : O) ^ (nextEps^[k + 1] α) = nextEps^[k + 1] α :=
    nextEps_iter_isEps epα (k + 1)
  have hlhE : lhVal α < nextEps^[k + 1] α :=
    hk₀.trans (nextEps_iter_strictMono α (Nat.lt_succ_of_le hk))
  have hlhk : lhVal (nextEps^[k] α) < nextEps^[k + 1] α :=
    lhVal_nextEps_iter_lt_of_lt hR hαA epα hEep k hltE hlhE
  have hkA : nextEps^[k] α < A := nextEps_iter_lt_A hαA k
  have hkEp : (ω : O) ^ (nextEps^[k] α) = nextEps^[k] α := nextEps_iter_isEps epα k
  have hkapk : kappaVal R (nextEps^[k + 1] α) = nextEps^[k + 1] α := by
    rw [Function.iterate_succ_apply'] at hlhk ⊢
    exact (kappaVal_nextEps_eq_self_iff_unconditional hR hkA hkEp).1.2 hlhk
  have hstk : Stops R (nextEps^[k + 1] α) := by
    obtain ⟨_, hkap_eq, _, _, hst_eq, _⟩ := kappaVal_nextEps_unconditional hR hkA hkEp
    rw [← hkap_eq] at hst_eq
    rw [← Function.iterate_succ_apply' nextEps k α] at hst_eq
    rwa [hkapk] at hst_eq
  exact ⟨hlhk, hkapk, hstk⟩

/-- **Exact all-level `nativeChainIndex n` transfer (`n : ℕ`):**
`chainValue (n + 2) < nextEpsLimit (nativeChainIndex n)` iff
`kappaVal R (nextEpsLimit (nativeChainIndex n)) = nextEpsLimit (nativeChainIndex n)`
(iff `TerminalCapClosed R (nextEpsLimit (nativeChainIndex n))`), and when it holds we obtain
`chainValue (n + 2) < nextEpsLimit (nativeChainIndex n) ≤ nativeChainIndex (n + 1)` and
`Stops R (nextEpsLimit (nativeChainIndex n))`. -/
theorem chainValue_lt_nextEpsLimit_iff_stops {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let L := nextEpsLimit (nativeChainIndex n)
    (chainValue (n + 2) < L ↔ kappaVal R L = L) ∧
    (chainValue (n + 2) < L ↔ TerminalCapClosed R L) ∧
    (chainValue (n + 2) < L →
      chainValue (n + 2) < L ∧ L ≤ nativeChainIndex (n + 1) ∧ Stops R L) := by
  let α := nativeChainIndex n
  let L := nextEpsLimit α
  have hαA : α < A := nativeChainIndex_lt_A n
  have epα : (ω : O) ^ α = α := nativeChainIndex_isEps n
  obtain ⟨h12, h23, h34, h45⟩ := nextEpsLimit_kappa_fix_tfae hR hαA epα
  have hiff_cap : lhVal α < L ↔ TerminalCapClosed R L := h12.trans (h23.trans h34)
  have hiff_kap : lhVal α < L ↔ kappaVal R L = L := hiff_cap.trans h45
  rw [lhVal_nativeChainIndex n] at hiff_cap hiff_kap
  refine ⟨hiff_kap, hiff_cap, fun hlt => ?_⟩
  have hlh : lhVal α < L := by rwa [lhVal_nativeChainIndex n]
  obtain ⟨_, _, _, _, _, _, hst, _, _⟩ :=
    nextEpsLimit_stops_and_tail_fix_of_lhVal_lt hR hαA epα hlh
  exact ⟨hlt, nextEpsLimit_nativeChainIndex_le_succ hR n, hst⟩

end NextEpsLimitPersistence

/-! ### 3. Unconditional `Γ₀ ≤ nativeChainIndex 1`, `Γ₀ < chainValue 3`, and `Γ₀` `Stops` package -/

section GammaZeroLowerBound

/-- **Unconditional lower bound `(Γ₀ : O) ≤ nativeChainIndex 1` in pure `R₂`.** -/
theorem gamma0_le_nativeChainIndex_one {R : Rows} (hR : presents (· ≤ 2) false R) :
    (Γ₀ : O) ≤ nativeChainIndex 1 := by
  by_contra hlt
  have h1lt : nativeChainIndex 1 < (Γ₀ : O) := lt_of_not_ge hlt
  have ep1 : (ω : O) ^ nativeChainIndex 1 = nativeChainIndex 1 := nativeChainIndex_isEps 1
  have hmu_le : muVal R (nativeChainIndex 1) ≤ nativeChainIndex 1 :=
    no_self_exceeding_below_gamma0 hR (nativeChainIndex 1) h1lt ep1
  have hmu_ge : nextEps (nativeChainIndex 1) ≤ muVal R (nativeChainIndex 1) :=
    nextEps_le_mu_nativeChainIndex_succ hR 0
  exact (lt_nextEps (nativeChainIndex 1)).not_ge (hmu_ge.trans hmu_le)

/-- **Full unconditional `Stops` / `TerminalCapClosed` / wall-closure package for every epsilon `E ≤ Γ₀`**
(including `veblen ω 0` and `Γ₀ = bigTheta stdΩ 2 2 0` itself). -/
theorem stops_of_eps_le_gamma0 {R : Rows} (hR : presents (· ≤ 2) false R)
    {E : O} (hE : E ≤ (Γ₀ : O)) (epE : (ω : O) ^ E = E) :
    E < A ∧ TerminalCapClosed R E ∧ kappaVal R E = E ∧
      Min1 (R 1) E ∧ OpenWall R E ∧ Stops R E ∧ E ≤ coreBound ∧
      (∀ s < E, lhVal s < E) := by
  have hE1 : E ≤ nativeChainIndex 1 := hE.trans (gamma0_le_nativeChainIndex_one hR)
  obtain ⟨hA, hcap, hkap, hmin, hopen, hst, hcb⟩ :=
    stops_and_walls_of_eps_le_nativeChainIndex_one hR hE1 epE
  have hclosed : ∀ s < E, lhVal s < E :=
    (HeightStopsTerminalCaps.lhVal_closed_iff_terminalCapClosed hR hA.le epE).2 hcap
  exact ⟨hA, hcap, hkap, hmin, hopen, hst, hcb, hclosed⟩

/-- **Unconditional `Stops` / `TerminalCapClosed` / `κ`-fixity at `Γ₀` and `veblen ω 0`.** -/
theorem stops_at_gamma0_and_veblen_omega {R : Rows} (hR : presents (· ≤ 2) false R) :
    (TerminalCapClosed R (Γ₀ : O) ∧ kappaVal R (Γ₀ : O) = (Γ₀ : O) ∧ Stops R (Γ₀ : O) ∧
      ∀ s < (Γ₀ : O), lhVal s < (Γ₀ : O)) ∧
    (TerminalCapClosed R (veblen ω 0) ∧ kappaVal R (veblen ω 0) = veblen ω 0 ∧
      Stops R (veblen ω 0) ∧ ∀ s < veblen ω 0, lhVal s < veblen ω 0) := by
  have hΓ := stops_of_eps_le_gamma0 hR le_rfl RnGammaZero.omega0_opow_gamma0
  have hφ_lt : veblen ω 0 < (Γ₀ : O) :=
    HeightThetaGammaZero.veblen_lt_gamma0_of_lt HeightThetaGammaZero.omega0_lt_gamma0_local
      (zero_le.trans_lt HeightThetaGammaZero.omega0_lt_gamma0_local)
  have hφ_ep : (ω : O) ^ (veblen ω 0) = veblen ω 0 :=
    (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt Ordinal.omega0_pos (0 : O))
  have hφ := stops_of_eps_le_gamma0 hR hφ_lt.le hφ_ep
  exact ⟨⟨hΓ.2.1, hΓ.2.2.1, hΓ.2.2.2.2.2.1, hΓ.2.2.2.2.2.2.2⟩,
    ⟨hφ.2.1, hφ.2.2.1, hφ.2.2.2.2.2.1, hφ.2.2.2.2.2.2.2⟩⟩

/-- **Unconditional separation `(Γ₀ : O) < nextEps (nativeChainIndex 1) < chainValue 3`.** -/
theorem gamma0_lt_chainValue_three {R : Rows} (hR : presents (· ≤ 2) false R) :
    (Γ₀ : O) < nextEps (nativeChainIndex 1) ∧ (Γ₀ : O) < chainValue 3 := by
  have h1 : (Γ₀ : O) < nextEps (nativeChainIndex 1) :=
    (gamma0_le_nativeChainIndex_one hR).trans_lt (lt_nextEps (nativeChainIndex 1))
  have h2 : nextEps (nativeChainIndex 1) < chainValue 3 := by
    rw [chainValue_three hR]
    have h0 : (0 : O) < nextEps (nativeChainIndex 1) :=
      eps_pos (nextEps_isEps (nativeChainIndex 1))
    have h1lt : (1 : O) < ω + 1 := Ordinal.one_lt_omega0.trans (lt_add_one ω)
    simpa [mul_one] using (Ordinal.isNormal_mul_right h0).strictMono h1lt
  exact ⟨h1, h1.trans h2⟩

/-- **Exact strict-separation criterion at `Γ₀`:**
`(Γ₀ : O) < nativeChainIndex 1 ↔ muVal R (Γ₀ : O) < nextEps (Γ₀ : O)`.
Moreover, when `muVal R Γ₀ < nextEps Γ₀`, `nextEps Γ₀ ≤ nativeChainIndex 1` and
`Stops R (nextEps Γ₀) ∧ kappaVal R (nextEps Γ₀) = nextEps Γ₀`. -/
theorem gamma0_lt_nativeChainIndex_one_iff {R : Rows} (hR : presents (· ≤ 2) false R) :
    ((Γ₀ : O) < nativeChainIndex 1 ↔ muVal R (Γ₀ : O) < nextEps (Γ₀ : O)) ∧
    (muVal R (Γ₀ : O) < nextEps (Γ₀ : O) →
      nextEps (Γ₀ : O) ≤ nativeChainIndex 1 ∧
      kappaVal R (nextEps (Γ₀ : O)) = nextEps (Γ₀ : O) ∧
      Stops R (nextEps (Γ₀ : O))) := by
  have hLeast := nativeChainIndex_one_isLeast_mu hR
  have hiff : (Γ₀ : O) < nativeChainIndex 1 ↔ muVal R (Γ₀ : O) < nextEps (Γ₀ : O) := by
    constructor
    · intro hlt
      by_contra hge
      have hmem : (Γ₀ : O) ∈ {β : O | β < A ∧ (ω : O) ^ β = β ∧ nextEps β ≤ muVal R β} :=
        ⟨RnGammaZero.gamma0_lt_canonicalAnswer, RnGammaZero.omega0_opow_gamma0, not_lt.1 hge⟩
      exact hlt.not_ge (hLeast.2 hmem)
    · intro hmu
      refine (gamma0_le_nativeChainIndex_one hR).lt_of_ne fun heq => ?_
      have hge := nextEps_le_mu_nativeChainIndex_succ hR 0
      rw [← heq] at hge
      exact hmu.not_ge hge
  refine ⟨hiff, fun hmu => ?_⟩
  have hne_le : nextEps (Γ₀ : O) ≤ nativeChainIndex 1 :=
    nextEps_le_of_lt_eps (hiff.2 hmu) (nativeChainIndex_isEps 1)
  obtain ⟨_, _, hkap, _, _, hst, _⟩ :=
    stops_and_walls_of_eps_le_nativeChainIndex_one hR hne_le (nextEps_isEps (Γ₀ : O))
  exact ⟨hne_le, hkap, hst⟩

end GammaZeroLowerBound

/-! ### 4. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nFour : NONote := ⟨.oadd .zero 4 .zero, by decide⟩
private def nOmegaCube : NONote := ⟨.oadd nThree.val 1 .zero, by decide⟩
private def nOmegaTwo : NONote := ⟨.oadd nOne.val 2 .zero, by decide⟩
private def nOmegaPowOmegaTwo : NONote := ⟨.oadd nOmegaTwo.val 1 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ 3) = ω ^ 3 + 3`. -/
theorem r1calc_endpoint_omegaCube :
    endpoint nOmegaCube.val = .oadd nThree.val 1 nThree.val := by decide

theorem r1calc_interval_omegaCube_at_wall :
    intervalCheck nOmegaCube ⟨.oadd nThree.val 1 nThree.val, by decide⟩ = true := by decide

theorem r1calc_interval_omegaCube_past_wall :
    intervalCheck nOmegaCube ⟨.oadd nThree.val 1 nFour.val, by decide⟩ = false := by decide

/-- Below `ε₀`: `endpoint (ω ^ (ω · 2)) = ω ^ (ω · 2) + ω · 2 + 1`. -/
theorem r1calc_endpoint_omegaPowOmegaTwo :
    endpoint nOmegaPowOmegaTwo.val =
      .oadd nOmegaTwo.val 1 (.oadd nOne.val 2 nOne.val) := by decide

theorem r1calc_interval_omegaPowOmegaTwo_at_wall :
    intervalCheck nOmegaPowOmegaTwo
      ⟨.oadd nOmegaTwo.val 1 (.oadd nOne.val 2 nOne.val), by decide⟩ = true := by decide

theorem r1calc_interval_omegaPowOmegaTwo_past_wall :
    intervalCheck nOmegaPowOmegaTwo
      ⟨.oadd nOmegaTwo.val 1 (.oadd nOne.val 2 nTwo.val), by decide⟩ = false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightStopsSuccessorWalls

#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.lhVal_nextEps_lt_kappa_mul
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.lhVal_nextEps_between_opow_log
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.log_nextEps_lhVal_nextEps_eq_succ
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.log_nextEps_lhVal_nativeChainIndex_eq_succ
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.lhVal_alpha1Plus_sharp_cubic_bound
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.isEpsLimit_nextEpsLimit
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.nativeChainIndex_succ_isEpsLimit
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.nextEpsLimit_nativeChainIndex_le_succ
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.nextEpsLimit_lt_A
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.lhVal_nextEps_iter_lt_of_lt
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.lhVal_nextEps_lt_nextEps_two_tfae
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.nextEpsLimit_kappa_fix_tfae
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.nextEpsLimit_stops_and_tail_fix_of_lhVal_lt
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.chainValue_lt_nextEpsLimit_iff_stops
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.gamma0_le_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.stops_of_eps_le_gamma0
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.stops_at_gamma0_and_veblen_omega
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.gamma0_lt_chainValue_three
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.gamma0_lt_nativeChainIndex_one_iff
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.r1calc_endpoint_omegaCube
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.r1calc_interval_omegaCube_at_wall
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.r1calc_interval_omegaCube_past_wall
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.r1calc_endpoint_omegaPowOmegaTwo
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.r1calc_interval_omegaPowOmegaTwo_at_wall
#print axioms LogicUnity.CrossRepo.HeightStopsSuccessorWalls.r1calc_interval_omegaPowOmegaTwo_past_wall
