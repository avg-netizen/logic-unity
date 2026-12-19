import LogicUnity.CrossRepo.RelativeEdgeStopsPure
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
import LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
import LogicUnity.CrossRepo.HeightStopsBandPowerLaw
import LogicUnity.CrossRepo.HeightStopsChainTower
import LogicUnity.CrossRepo.HeightStopsKappaOrbits
import R1Calculator

/-!
# HEIGHT (`Stops`): Unconditional `IsEpsLimit` for High-`μ` Epsilons and All `nativeChainIndex (n + 1)`,
Closure of `A` Under `nextEpsLimit`, All-`k` `nextEps`-Orbit Stabilization, and the `α₁` `ω`-Limit `Stops` Tower

Advances `ROADMAP.md` Queue #1 (`HEIGHT`, `C = W`, **Stops** priority) and resolves the open
`nextEps^[k] α₁` induction from `A-R1600` (`RelativeEdgeStopsPure`), unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`):

1. **High-`μ` epsilons and all `nativeChainIndex (n + 1)` are `IsEpsLimit`:**
   - `isEpsLimit_of_omega_lt_muVal`: every epsilon ordinal `α < A` with `ω < muVal R α` is a
     limit of epsilon ordinals (`IsEpsLimit α`), because `DotWilkenBridgeNativeMu.pureMu_eq_omega_at_nextEps`
     forces `muVal R (nextEps β) = ω` at every successor epsilon below `A`.
   - `nativeChainIndex_succ_isEpsLimit`: unconditionally for **every** `n : ℕ`,
     `IsEpsLimit (nativeChainIndex (n + 1))` (and `nextEps (nativeChainIndex n) < nativeChainIndex (n + 1)`
     strictly for all `n : ℕ`).
   - `nextEpsLimit_lt_A`: defining `nextEpsLimit α := ⨆ k : ℕ, nextEps^[k] α`, `A = canonicalAnswer 2`
     is unconditionally closed under `nextEpsLimit`, and `nextEpsLimit (nativeChainIndex n) ≤ nativeChainIndex (n + 1)`
     for every `n : ℕ`.

2. **General all-`k` `nextEps`-orbit stabilization and `ω`-limit `κ`-fixed `Stops` theorem:**
   - `kappaVal_nextEps_lt_nextEps_two_iff`: for every epsilon `α < A`,
     `kappaVal R (nextEps α) < nextEps (nextEps α) ↔ lhVal α < nextEps (nextEps α)`.
   - `nextEps_iter_stabilizes`: for every `α < A` with `kappaVal R (nextEps α) < nextEps (nextEps α)`
     and every `k : ℕ`:
     - `nextEps^[k + 1] α < A`, `nextEps^[k + 2] α < A`,
     - `lhVal (nextEps^[k + 1] α) < nextEps^[k + 2] α`,
     - `kappaVal R (nextEps^[k + 2] α) = nextEps^[k + 2] α`,
     - `muVal R (nextEps^[k + 1] α) = ω`,
     - `Min1 (R 1) (nextEps^[k + 2] α)`, `OpenWall R (nextEps^[k + 2] α)`,
       `Stops R (nextEps^[k + 2] α)`, and `nextEps^[k + 2] α < coreBound`.
   - `nextEps_iter_band_kappa`: exact dense `Stops` / `OpenWall` power-band law on every
     `(nextEps^[k + 2] α, nextEps^[k + 3] α)`.
   - `nextEpsLimit_fixed_and_stops`: for every `α < A` with
     `kappaVal R (nextEps α) < nextEps (nextEps α)`, the `ω`-limit `L := nextEpsLimit α` satisfies
     `α < L < A`, `IsEpsLimit L`, `kappaVal R L = L`, `TerminalCapClosed R L`,
     `∀ s < L, lhVal s < L`, `Min1 (R 1) L`, `OpenWall R L`, `Stops R L`, and `L < coreBound`.

3. **Unconditional instantiation at `α₁ = nativeChainIndex 1` (A-R1600 induction) and general level `n`:**
   - `alpha1_nextEps_iter_stabilizes`: unconditional all-`k` stabilization for `nextEps^[k] α₁`,
     with `chainValue 3 < nextEps^[k + 2] α₁ < nextEpsLimit α₁ ≤ nativeChainIndex 2 < A` for all `k`.
   - `alpha1_nextEpsLimit_stops_tower`: `L₁ := nextEpsLimit α₁` is an unconditional `IsEpsLimit`
     `κ`-fixed `TerminalCapClosed` / `OpenWall` / `Stops` point strictly above `chainValue 3`
     and `≤ nativeChainIndex 2 < A`.
   - `nativeChainIndex_nextEpsLimit_of_chainValue_lt`: uniform transfer to any level `n : ℕ`
     satisfying `chainValue (n + 2) < nextEps (nextEps (nativeChainIndex n))`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`)** and `#print axioms`.
-/

namespace LogicUnity.CrossRepo.HeightStopsNextEpsTower

open Classical Ordinal OriginalProblems.Patterns
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight
  (nativeChainIndex nativeChainIndex_lt_A iSup_nativeChainIndex)
open LogicUnity.CrossRepo.AnswerCoreChainFixed
  (nativeChainIndex_strictMono lhVal_nativeChainIndex)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal kappaVal_lt_coreBound lhVal_strictMono)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_of_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps
   lhVal_lt_of_terminalCapClosed)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
  (IsEpsLimit isEpsLimit_iSup)
open LogicUnity.CrossRepo.HeightStopsChainTower
  (nativeChainIndex_isEps nextEps_le_mu_nativeChainIndex_succ)
open LogicUnity.CrossRepo.HeightStopsKappaOrbits
  (EpsFixKappa nextEps_lt_A epsFixKappa_iSup_of_lt_A)
open LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus
  (exact_kappa_and_stops_alpha1Plus)
open LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
  (kappaVal_nextEps_eq_self_iff_unconditional)
open LogicUnity.CrossRepo.HeightStopsBandPowerLaw
  (kappaVal_nextEps_eq_lhVal_mul_nextEps kappaVal_mul_opow_eq stops_lhVal_mul_opow)
open LogicUnity.CrossRepo.RelativeEdgeStops
  (lhVal_nextEps_lt)
open LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
  (pureMu_eq_omega_at_nextEps)

/-! ### 1. High-`μ` epsilons, `IsEpsLimit` for all `nativeChainIndex (n + 1)`, and `nextEpsLimit` -/

section IsEpsLimitAndClosure

/-- The `ω`-limit of iterated `nextEps` starting from `α`: `ε_(index(α) + ω)`. -/
noncomputable def nextEpsLimit (α : O) : O :=
  ⨆ k : ℕ, nextEps^[k] α

theorem nextEps_iter_isEps (α : O) (k : ℕ) :
    (ω : O) ^ (nextEps^[k + 1] α) = nextEps^[k + 1] α := by
  rw [Function.iterate_succ_apply']
  exact nextEps_isEps (nextEps^[k] α)

theorem nextEps_iter_strictMono (α : O) : StrictMono (fun k : ℕ => nextEps^[k] α) :=
  strictMono_nat_of_lt_succ fun k => by
    rw [Function.iterate_succ_apply']
    exact lt_nextEps (nextEps^[k] α)

theorem nextEps_iter_lt_nextEpsLimit (α : O) (k : ℕ) :
    nextEps^[k] α < nextEpsLimit α := by
  have hstep : nextEps^[k] α < nextEps^[k + 1] α :=
    nextEps_iter_strictMono α (Nat.lt_succ_self k)
  exact hstep.trans_le (Ordinal.le_iSup (fun j : ℕ => nextEps^[j] α) (k + 1))

theorem lt_nextEpsLimit (α : O) : α < nextEpsLimit α :=
  nextEps_iter_lt_nextEpsLimit α 0

theorem nextEpsLimit_eq_iSup_shift (α : O) (m : ℕ) :
    nextEpsLimit α = ⨆ k : ℕ, nextEps^[k + m] α := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun k => ?_
    have hle : nextEps^[k] α ≤ nextEps^[k + m] α :=
      (nextEps_iter_strictMono α).monotone (Nat.le_add_right k m)
    exact hle.trans (Ordinal.le_iSup (fun j : ℕ => nextEps^[j + m] α) k)
  · exact Ordinal.iSup_le fun k => Ordinal.le_iSup (fun j : ℕ => nextEps^[j] α) (k + m)

/-- `nextEpsLimit α` is always an `IsEpsLimit` (an epsilon ordinal and a limit of epsilon ordinals). -/
theorem isEpsLimit_nextEpsLimit (α : O) : IsEpsLimit (nextEpsLimit α) := by
  rw [nextEpsLimit_eq_iSup_shift α 1]
  refine isEpsLimit_iSup (fun k => nextEps_iter_isEps α k) (fun k => ?_)
  rw [← nextEpsLimit_eq_iSup_shift α 1]
  exact nextEps_iter_lt_nextEpsLimit α (k + 1)

theorem nextEps_iter_lt_of_isEpsLimit {L α : O} (hL : IsEpsLimit L) (hα : α < L) :
    ∀ k : ℕ, nextEps^[k] α < L
  | 0 => hα
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact hL.2 (nextEps^[k] α) (nextEps_iter_lt_of_isEpsLimit hL hα k)

theorem nextEpsLimit_le_of_isEpsLimit {L α : O} (hL : IsEpsLimit L) (hα : α < L) :
    nextEpsLimit α ≤ L :=
  Ordinal.iSup_le fun k => (nextEps_iter_lt_of_isEpsLimit hL hα k).le

/-- **High-`μ` epsilons are epsilon-limits:** every epsilon ordinal `α < A` with `ω < muVal R α`
satisfies `IsEpsLimit α`. -/
theorem isEpsLimit_of_omega_lt_muVal {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (hep : (ω : O) ^ α = α) (hμ : ω < muVal R α) :
    IsEpsLimit α := by
  refine ⟨hep, fun β hβα => ?_⟩
  have hle : nextEps β ≤ α := nextEps_le_of_lt_eps hβα hep
  refine lt_of_le_of_ne hle fun heq => ?_
  have hβA : β < A := hβα.trans hαA
  have hEqω : muVal R α = ω := by
    rw [← heq]
    exact pureMu_eq_omega_at_nextEps hR hβA
  exact hμ.ne' hEqω

/-- **Unconditional `IsEpsLimit` for all higher canonical chain indices:**
for every `n : ℕ`, `nativeChainIndex (n + 1)` is an `IsEpsLimit`. -/
theorem nativeChainIndex_succ_isEpsLimit {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    IsEpsLimit (nativeChainIndex (n + 1)) := by
  have hA := nativeChainIndex_lt_A (n + 1)
  have hep := nativeChainIndex_isEps hR (n + 1)
  have hμge := nextEps_le_mu_nativeChainIndex_succ hR n
  have h1 : (1 : O) < nextEps (nativeChainIndex (n + 1)) :=
    (admissible_epsilon (nextEps_isEps (nativeChainIndex (n + 1)))).1
  have hωlt : (ω : O) < nextEps (nativeChainIndex (n + 1)) := by
    have hlt := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1
    rwa [Ordinal.opow_one, nextEps_isEps (nativeChainIndex (n + 1))] at hlt
  exact isEpsLimit_of_omega_lt_muVal hR hA hep (hωlt.trans_le hμge)

/-- Strict inequality `nextEps (nativeChainIndex n) < nativeChainIndex (n + 1)` for every `n : ℕ`. -/
theorem nextEps_nativeChainIndex_lt_succ {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    nextEps (nativeChainIndex n) < nativeChainIndex (n + 1) :=
  (nativeChainIndex_succ_isEpsLimit hR n).2 (nativeChainIndex n)
    (nativeChainIndex_strictMono (Nat.lt_succ_self n))

/-- Every `nextEps^[k] (nativeChainIndex n)` lies strictly below `nativeChainIndex (n + 1)`. -/
theorem nextEps_iter_nativeChainIndex_lt_succ {R : Rows} (hR : presents (· ≤ 2) false R)
    (n k : ℕ) : nextEps^[k] (nativeChainIndex n) < nativeChainIndex (n + 1) :=
  nextEps_iter_lt_of_isEpsLimit (nativeChainIndex_succ_isEpsLimit hR n)
    (nativeChainIndex_strictMono (Nat.lt_succ_self n)) k

/-- For every `n : ℕ`, `nextEpsLimit (nativeChainIndex n) ≤ nativeChainIndex (n + 1) < A`. -/
theorem nextEpsLimit_nativeChainIndex_le_succ {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    nextEpsLimit (nativeChainIndex n) ≤ nativeChainIndex (n + 1) :=
  nextEpsLimit_le_of_isEpsLimit (nativeChainIndex_succ_isEpsLimit hR n)
    (nativeChainIndex_strictMono (Nat.lt_succ_self n))

/-- **`A = canonicalAnswer 2` is unconditionally closed under `nextEpsLimit`.** -/
theorem nextEpsLimit_lt_A {R : Rows} (hR : presents (· ≤ 2) false R) {α : O} (hα : α < A) :
    nextEpsLimit α < A := by
  rw [← iSup_nativeChainIndex] at hα
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hα
  have hlt : α < nativeChainIndex (n + 1) :=
    hn.trans (nativeChainIndex_strictMono (Nat.lt_succ_self n))
  exact (nextEpsLimit_le_of_isEpsLimit (nativeChainIndex_succ_isEpsLimit hR n) hlt).trans_lt
    (nativeChainIndex_lt_A (n + 1))

theorem nextEps_iter_lt_A {R : Rows} (hR : presents (· ≤ 2) false R) {α : O} (hα : α < A) (k : ℕ) :
    nextEps^[k] α < A :=
  (nextEps_iter_lt_nextEpsLimit α k).trans (nextEpsLimit_lt_A hR hα)

end IsEpsLimitAndClosure

/-! ### 2. General all-`k` `nextEps`-orbit stabilization and `ω`-limit `κ`-fixed `Stops` theorem -/

section OrbitStabilization

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

/-- For every epsilon ordinal `α < A`, `kappaVal R (nextEps α) < nextEps (nextEps α)` is
equivalent to `lhVal α < nextEps (nextEps α)`. -/
theorem kappaVal_nextEps_lt_nextEps_two_iff {α : O} (hαA : α < A) (hep : (ω : O) ^ α = α) :
    kappaVal R (nextEps α) < nextEps (nextEps α) ↔ lhVal α < nextEps (nextEps α) := by
  have hEq : kappaVal R (nextEps α) = lhVal α * nextEps α :=
    (kappaVal_nextEps_eq_lhVal_mul_nextEps hR hαA hep).1
  rw [hEq]
  have hep2 : (ω : O) ^ (nextEps (nextEps α)) = nextEps (nextEps α) :=
    nextEps_isEps (nextEps α)
  have hmul2 : IsPrincipal (· * ·) (nextEps (nextEps α)) := by
    have hEE : (ω : O) ^ ((ω : O) ^ (nextEps (nextEps α))) = nextEps (nextEps α) := by
      rw [hep2, hep2]
    exact hEE ▸ Ordinal.isPrincipal_mul_omega0_opow_opow (nextEps (nextEps α))
  have hpos1 : (0 : O) < nextEps α := zero_lt_one.trans (admissible_epsilon (nextEps_isEps α)).1
  constructor
  · intro hlt
    exact (Ordinal.le_mul_left (lhVal α) hpos1).trans_lt hlt
  · intro hlt
    exact hmul2 hlt (lt_nextEps (nextEps α))

/-- **All-`k` `nextEps`-orbit stabilization (general law):**
for any `α < A` with `kappaVal R (nextEps α) < nextEps (nextEps α)`, every iterate
`k : ℕ` satisfies `lhVal (nextEps^[k + 1] α) < nextEps^[k + 2] α` and
`kappaVal R (nextEps^[k + 2] α) = nextEps^[k + 2] α`, with `muVal = ω`, `Min1`, `OpenWall`,
and `Stops`. -/
theorem nextEps_iter_lhVal_and_kappa {α : O} (hαA : α < A)
    (hκ0 : kappaVal R (nextEps α) < nextEps (nextEps α)) :
    ∀ k : ℕ,
      lhVal (nextEps^[k + 1] α) < nextEps^[k + 2] α ∧
      kappaVal R (nextEps^[k + 2] α) = nextEps^[k + 2] α
  | 0 => by
    have hlh1 : lhVal (nextEps α) < nextEps (nextEps α) :=
      lhVal_nextEps_lt hR hαA hκ0
    have hκ2 : kappaVal R (nextEps (nextEps α)) = nextEps (nextEps α) :=
      (kappaVal_nextEps_eq_self_iff_unconditional hR (nextEps_lt_A hαA)
        (nextEps_isEps α)).1.2 hlh1
    simpa [Function.iterate_succ_apply'] using And.intro hlh1 hκ2
  | k + 1 => by
    obtain ⟨_, hκPrev⟩ := nextEps_iter_lhVal_and_kappa hαA hκ0 k
    have hAprev : nextEps^[k + 1] α < A := nextEps_iter_lt_A hR hαA (k + 1)
    have hκLt : kappaVal R (nextEps (nextEps^[k + 1] α)) <
        nextEps (nextEps (nextEps^[k + 1] α)) := by
      have hEq : nextEps (nextEps^[k + 1] α) = nextEps^[k + 2] α :=
        (Function.iterate_succ_apply' nextEps (k + 1) α).symm
      rw [hEq, hκPrev]
      exact lt_nextEps (nextEps^[k + 2] α)
    have hlhNext : lhVal (nextEps (nextEps^[k + 1] α)) <
        nextEps (nextEps (nextEps^[k + 1] α)) :=
      lhVal_nextEps_lt hR hAprev hκLt
    have hA2 : nextEps^[k + 2] α < A := nextEps_iter_lt_A hR hαA (k + 2)
    have hκNext : kappaVal R (nextEps (nextEps^[k + 2] α)) = nextEps (nextEps^[k + 2] α) := by
      have hlh' : lhVal (nextEps^[k + 2] α) < nextEps (nextEps^[k + 2] α) := by
        simpa [Function.iterate_succ_apply'] using hlhNext
      exact (kappaVal_nextEps_eq_self_iff_unconditional hR hA2
        (nextEps_iter_isEps α (k + 1))).1.2 hlh'
    simpa [Function.iterate_succ_apply'] using And.intro hlhNext hκNext

/-- Full bundled `Stops` / `OpenWall` / `Min1` / `μ = ω` / `EpsFixKappa` package at every
iterate `k : ℕ`. -/
theorem nextEps_iter_stabilizes {α : O} (hαA : α < A)
    (hκ0 : kappaVal R (nextEps α) < nextEps (nextEps α)) (k : ℕ) :
    nextEps^[k + 1] α < A ∧
    nextEps^[k + 2] α < A ∧
    lhVal (nextEps^[k + 1] α) < nextEps^[k + 2] α ∧
    kappaVal R (nextEps^[k + 2] α) = nextEps^[k + 2] α ∧
    EpsFixKappa R (nextEps^[k + 2] α) ∧
    muVal R (nextEps^[k + 1] α) = ω ∧
    Min1 (R 1) (nextEps^[k + 2] α) ∧
    OpenWall R (nextEps^[k + 2] α) ∧
    Stops R (nextEps^[k + 2] α) ∧
    nextEps^[k + 2] α < coreBound := by
  have hA1 : nextEps^[k + 1] α < A := nextEps_iter_lt_A hR hαA (k + 1)
  have hA2 : nextEps^[k + 2] α < A := nextEps_iter_lt_A hR hαA (k + 2)
  obtain ⟨hlh, hκ⟩ := nextEps_iter_lhVal_and_kappa hR hαA hκ0 k
  have hep2 : (ω : O) ^ (nextEps^[k + 2] α) = nextEps^[k + 2] α :=
    nextEps_iter_isEps α (k + 1)
  have hEpsFix : EpsFixKappa R (nextEps^[k + 2] α) := ⟨hA2, hep2, hκ⟩
  have hμ : muVal R (nextEps^[k + 1] α) = ω := by
    rw [Function.iterate_succ_apply']
    exact pureMu_eq_omega_at_nextEps hR (nextEps_iter_lt_A hR hαA k)
  have hmin : Min1 (R 1) (nextEps^[k + 2] α) :=
    hκ ▸ (RnKappaRecursion.kappaVal_spec hR hA2).1
  have hopen : OpenWall R (nextEps^[k + 2] α) := (min1_iff_openWall hR _).1 hmin
  have hlim : IsSuccLimit (nextEps^[k + 2] α) :=
    hep2 ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow
      (zero_lt_one.trans (admissible_epsilon hep2).1)
  have hstops : Stops R (nextEps^[k + 2] α) := stops_of_min1_of_isSuccLimit hR hlim hmin
  have hltC : nextEps^[k + 2] α < coreBound := hκ ▸ kappaVal_lt_coreBound hR hA2
  exact ⟨hA1, hA2, hlh, hκ, hEpsFix, hμ, hmin, hopen, hstops, hltC⟩

/-- Exact dense `Stops` / `OpenWall` power-band law on every stabilized band
`(nextEps^[k + 2] α, nextEps^[k + 3] α)`. -/
theorem nextEps_iter_band_kappa {α : O} (hαA : α < A)
    (hκ0 : kappaVal R (nextEps α) < nextEps (nextEps α)) (k : ℕ)
    {δ : O} (hδ0 : 0 < δ) (hδlt : δ < nextEps^[k + 3] α) :
    kappaVal R (nextEps^[k + 2] α * (ω : O) ^ δ) = lhVal (nextEps^[k + 2] α) * (ω : O) ^ δ ∧
    lhVal (nextEps^[k + 2] α) * (ω : O) ^ δ < nextEps^[k + 3] α ∧
    OpenWall R (lhVal (nextEps^[k + 2] α) * (ω : O) ^ δ) ∧
    Stops R (lhVal (nextEps^[k + 2] α) * (ω : O) ^ δ) := by
  have hA2 : nextEps^[k + 2] α < A := nextEps_iter_lt_A hR hαA (k + 2)
  have hep2 : (ω : O) ^ (nextEps^[k + 2] α) = nextEps^[k + 2] α :=
    nextEps_iter_isEps α (k + 1)
  have hδlt' : δ < nextEps (nextEps^[k + 2] α) := by
    simpa [Function.iterate_succ_apply'] using hδlt
  have hkap := kappaVal_mul_opow_eq hR hA2 hep2 hδ0 hδlt'
  have hst := stops_lhVal_mul_opow hR hA2 hep2 hδ0 hδlt'
  have hlh2 : lhVal (nextEps^[k + 2] α) < nextEps^[k + 3] α :=
    (nextEps_iter_lhVal_and_kappa hR hαA hκ0 (k + 1)).1
  have hep3 : (ω : O) ^ (nextEps^[k + 3] α) = nextEps^[k + 3] α :=
    nextEps_iter_isEps α (k + 2)
  have hpow : (ω : O) ^ δ < nextEps^[k + 3] α := by
    have hlt := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hδlt
    rwa [hep3] at hlt
  have hmul3 : IsPrincipal (· * ·) (nextEps^[k + 3] α) := by
    have hEE : (ω : O) ^ ((ω : O) ^ (nextEps^[k + 3] α)) = nextEps^[k + 3] α := by
      rw [hep3, hep3]
    exact hEE ▸ Ordinal.isPrincipal_mul_omega0_opow_opow (nextEps^[k + 3] α)
  exact ⟨hkap, hmul3 hlh2 hpow, hst.2.1, hst.2.2.1⟩

/-- **`ω`-limit `IsEpsLimit` `κ`-fixed `Stops` theorem (unconditional from `hκ0`):**
for every `α < A` with `kappaVal R (nextEps α) < nextEps (nextEps α)`, the `ω`-limit
`L := nextEpsLimit α` satisfies `α < L < A`, `IsEpsLimit L`, `kappaVal R L = L`,
`TerminalCapClosed R L`, `∀ s < L, lhVal s < L`, `Min1 (R 1) L`, `OpenWall R L`, `Stops R L`,
and `L < coreBound`. -/
theorem nextEpsLimit_fixed_and_stops {α : O} (hαA : α < A)
    (hκ0 : kappaVal R (nextEps α) < nextEps (nextEps α)) :
    let L := nextEpsLimit α
    α < L ∧
    L < A ∧
    IsEpsLimit L ∧
    kappaVal R L = L ∧
    TerminalCapClosed R L ∧
    (∀ s < L, lhVal s < L) ∧
    Min1 (R 1) L ∧
    OpenWall R L ∧
    Stops R L ∧
    L < coreBound := by
  intro L
  have hLA : L < A := nextEpsLimit_lt_A hR hαA
  have hLeq : L = ⨆ k : ℕ, nextEps^[k + 2] α := nextEpsLimit_eq_iSup_shift α 2
  have hEpsFixAll : ∀ k : ℕ, EpsFixKappa R (nextEps^[k + 2] α) := fun k =>
    (nextEps_iter_stabilizes hR hαA hκ0 k).2.2.2.2.1
  have hSup := epsFixKappa_iSup_of_lt_A hR hEpsFixAll (hLeq ▸ hLA)
  rw [← hLeq] at hSup
  obtain ⟨hEpsFixL, hCapL, hOpenL, hMinL, hStopsL⟩ := hSup
  have hAllLh : ∀ s < L, lhVal s < L := fun s hs =>
    lhVal_lt_of_terminalCapClosed hR hLA.le hEpsFixL.2.1 hCapL s hs
  exact ⟨lt_nextEpsLimit α, hLA, isEpsLimit_nextEpsLimit α, hEpsFixL.2.2, hCapL,
    hAllLh, hMinL, hOpenL, hStopsL, hEpsFixL.2.2 ▸ kappaVal_lt_coreBound hR hLA⟩

end OrbitStabilization

/-! ### 3. Unconditional instantiation at `α₁ = nativeChainIndex 1` (A-R1600) and general level `n` -/

section Alpha1AndGeneralLevel

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

/-- Unconditional all-`k` stabilization along `nextEps^[k] α₁` (`α₁ = nativeChainIndex 1`),
resolving the open induction from `A-R1600`. -/
theorem alpha1_nextEps_iter_stabilizes (k : ℕ) :
    let α₁ := nativeChainIndex 1
    lhVal (nextEps^[k + 1] α₁) < nextEps^[k + 2] α₁ ∧
    kappaVal R (nextEps^[k + 2] α₁) = nextEps^[k + 2] α₁ ∧
    muVal R (nextEps^[k + 1] α₁) = ω ∧
    chainValue 3 < nextEps^[k + 2] α₁ ∧
    nextEps^[k + 2] α₁ < nextEpsLimit α₁ ∧
    nextEpsLimit α₁ ≤ nativeChainIndex 2 ∧
    OpenWall R (nextEps^[k + 2] α₁) ∧
    Stops R (nextEps^[k + 2] α₁) := by
  intro α₁
  have hH := exact_kappa_and_stops_alpha1Plus hR
  dsimp only at hH
  obtain ⟨-, hkap1, hc3, hlt2, -⟩ := hH
  have hκ0 : kappaVal R (nextEps α₁) < nextEps (nextEps α₁) := by
    rw [hkap1]; exact hlt2
  have hStab := nextEps_iter_stabilizes hR (nativeChainIndex_lt_A 1) hκ0 k
  have hc3lt : chainValue 3 < nextEps^[k + 2] α₁ := by
    have h2 : nextEps^[2] α₁ ≤ nextEps^[k + 2] α₁ :=
      (nextEps_iter_strictMono α₁).monotone (Nat.le_add_left 2 k)
    have h2eq : nextEps^[2] α₁ = nextEps (nextEps α₁) := rfl
    exact (hc3.trans hlt2).trans_le (h2eq ▸ h2)
  exact ⟨hStab.2.2.1, hStab.2.2.2.1, hStab.2.2.2.2.2.1, hc3lt,
    nextEps_iter_lt_nextEpsLimit α₁ (k + 2),
    nextEpsLimit_nativeChainIndex_le_succ hR 1,
    hStab.2.2.2.2.2.2.2.1, hStab.2.2.2.2.2.2.2.2.1⟩

/-- **Unconditional `ω`-limit `IsEpsLimit` `κ`-fixed `Stops` witness above `chainValue 3`:**
`L₁ := nextEpsLimit (nativeChainIndex 1)` satisfies `chainValue 3 < L₁ ≤ nativeChainIndex 2 < A`,
`IsEpsLimit L₁`, `kappaVal R L₁ = L₁`, `TerminalCapClosed R L₁`, `∀ s < L₁, lhVal s < L₁`,
`Min1 (R 1) L₁`, `OpenWall R L₁`, `Stops R L₁`, and `L₁ < coreBound`. -/
theorem alpha1_nextEpsLimit_stops_tower :
    let α₁ := nativeChainIndex 1
    let L₁ := nextEpsLimit α₁
    chainValue 3 < L₁ ∧
    L₁ ≤ nativeChainIndex 2 ∧
    L₁ < A ∧
    IsEpsLimit L₁ ∧
    kappaVal R L₁ = L₁ ∧
    TerminalCapClosed R L₁ ∧
    (∀ s < L₁, lhVal s < L₁) ∧
    Min1 (R 1) L₁ ∧
    OpenWall R L₁ ∧
    Stops R L₁ ∧
    L₁ < coreBound := by
  intro α₁ L₁
  have hH := exact_kappa_and_stops_alpha1Plus hR
  dsimp only at hH
  obtain ⟨-, hkap1, hc3, hlt2, -⟩ := hH
  have hκ0 : kappaVal R (nextEps α₁) < nextEps (nextEps α₁) := by
    rw [hkap1]; exact hlt2
  have hLim := nextEpsLimit_fixed_and_stops hR (nativeChainIndex_lt_A 1) hκ0
  have hc3lt : chainValue 3 < L₁ :=
    (hc3.trans hlt2).trans (nextEps_iter_lt_nextEpsLimit α₁ 2)
  exact ⟨hc3lt, nextEpsLimit_nativeChainIndex_le_succ hR 1, hLim.2.1, hLim.2.2.1,
    hLim.2.2.2.1, hLim.2.2.2.2.1, hLim.2.2.2.2.2.1, hLim.2.2.2.2.2.2.1,
    hLim.2.2.2.2.2.2.2.1, hLim.2.2.2.2.2.2.2.2.1, hLim.2.2.2.2.2.2.2.2.2⟩

/-- **Uniform level-`n` transfer:** at any chain level `n : ℕ`, if
`chainValue (n + 2) < nextEps (nextEps (nativeChainIndex n))`, then `nextEpsLimit (nativeChainIndex n)`
is a `κ`-fixed `IsEpsLimit` `TerminalCapClosed` / `OpenWall` / `Stops` point strictly above
`chainValue (n + 2)` and `≤ nativeChainIndex (n + 1)` (in particular `chainValue (n + 2) < nativeChainIndex (n + 1)`). -/
theorem nativeChainIndex_nextEpsLimit_of_chainValue_lt (n : ℕ)
    (hcv : chainValue (n + 2) < nextEps (nextEps (nativeChainIndex n))) :
    let α := nativeChainIndex n
    let L := nextEpsLimit α
    chainValue (n + 2) < L ∧
    L ≤ nativeChainIndex (n + 1) ∧
    chainValue (n + 2) < nativeChainIndex (n + 1) ∧
    IsEpsLimit L ∧
    kappaVal R L = L ∧
    TerminalCapClosed R L ∧
    (∀ s < L, lhVal s < L) ∧
    OpenWall R L ∧
    Stops R L := by
  intro α L
  have hαA : α < A := nativeChainIndex_lt_A n
  have hep : (ω : O) ^ α = α := nativeChainIndex_isEps hR n
  have hlh : lhVal α < nextEps (nextEps α) := by
    rwa [lhVal_nativeChainIndex n]
  have hκ0 : kappaVal R (nextEps α) < nextEps (nextEps α) :=
    (kappaVal_nextEps_lt_nextEps_two_iff hR hαA hep).2 hlh
  have hLim := nextEpsLimit_fixed_and_stops hR hαA hκ0
  have hcvL : chainValue (n + 2) < L :=
    hcv.trans (nextEps_iter_lt_nextEpsLimit α 2)
  have hLle : L ≤ nativeChainIndex (n + 1) :=
    nextEpsLimit_nativeChainIndex_le_succ hR n
  exact ⟨hcvL, hLle, hcvL.trans_le hLle, hLim.2.2.1, hLim.2.2.2.1,
    hLim.2.2.2.2.1, hLim.2.2.2.2.2.1, hLim.2.2.2.2.2.2.2.1, hLim.2.2.2.2.2.2.2.2.1⟩

end Alpha1AndGeneralLevel

/-! ### 4. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.val 1 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω^ω) = ω^ω + ω + 1`. -/
theorem r1calc_endpoint_omegaPowOmega :
    endpoint nOmegaPowOmega.val = .oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val) := by decide

theorem r1calc_interval_omegaPowOmega_at_wall :
    intervalCheck nOmegaPowOmega
      ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩ = true := by decide

theorem r1calc_interval_omegaPowOmega_past_wall :
    intervalCheck nOmegaPowOmega
      ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 (.oadd .zero 2 .zero)), by decide⟩ = false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightStopsNextEpsTower

#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.isEpsLimit_nextEpsLimit
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.isEpsLimit_of_omega_lt_muVal
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.nativeChainIndex_succ_isEpsLimit
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.nextEps_nativeChainIndex_lt_succ
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.nextEps_iter_nativeChainIndex_lt_succ
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.nextEpsLimit_nativeChainIndex_le_succ
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.nextEpsLimit_lt_A
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.kappaVal_nextEps_lt_nextEps_two_iff
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.nextEps_iter_lhVal_and_kappa
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.nextEps_iter_stabilizes
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.nextEps_iter_band_kappa
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.nextEpsLimit_fixed_and_stops
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.alpha1_nextEps_iter_stabilizes
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.alpha1_nextEpsLimit_stops_tower
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.nativeChainIndex_nextEpsLimit_of_chainValue_lt
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.r1calc_endpoint_omegaPowOmega
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.r1calc_interval_omegaPowOmega_at_wall
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsTower.r1calc_interval_omegaPowOmega_past_wall
