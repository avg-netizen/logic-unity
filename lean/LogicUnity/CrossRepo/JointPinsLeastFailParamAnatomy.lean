import LogicUnity.CrossRepo.JointPinsParamClosureEquiv
import LogicUnity.CrossRepo.JointPinsCoreHardWalls
import LogicUnity.CrossRepo.JointPinsOpusRestart
import R1Calculator.Correctness

/-!
# JOINTPINS (`E` side): Relative Hard Wall, `ParamDemand`-Self-Closure, `BotRows` Localization, and `ShiftIsoE` Cofinality at `p*`

Advances active `ROADMAP.md` Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E` side).
Assuming `S_E < C_E` in any `OmegaRegular Ω` (and on `Ordinal.{0}` for `ShiftIsoE`),
we establish the structural anatomy of the least failing parameter
`p* := leastFailParam hreg hgap < S_E`:

1. **`BotRows` localization and relative hard wall / `Reach` bounds at `p*` (`Section 1`):**
   - `stageOne_eq_coreLimit_iff_forall_fixedParam`: `S_E = C_E ↔ ∀ p < S_E, FixedParam S_E p`.
   - `not_botRows_of_stageOne_lt_coreLimit` and `botRows_fail_at_leastFailParam`:
     when `S_E < C_E`, `BotRows hreg` fails explicitly at `(c := C_E, w := p*)`.
   - `leastFailParam_not_core`, `not_reach_leastFailParam_stageOne`, and
     `exists_relHardWall_above_leastFailParam`:
     `p*` is not a core point, cannot reach `S_E`, and has a unique greatest reachable point
     `H` with `p* ≤ H < S_E` which is a relative hard wall above `p*`
     (`∀ u, p* ≤ u → u ≤ H → ∀ c, H < c → ¬ Reach u c`).
   - `leastFailParam_multiFixed`: every finite strictly increasing prefix
     `q₀ < … < q_{r-1} < p*` satisfies `E r (q₀, …, q_{r-1}, S_E) (q₀, …, q_{r-1}, b)`
     for all `b ≥ S_E`.

2. **`ParamDemand` self-closure dichotomy at `p*` (`Section 2`):**
   - `leastFailParam_paramDemand_dichotomy`: either
     (a) every realizable `JointPinsCoreHardWalls.ParamDemand p* (k + 1)` has its
         `LeastTopParam` strictly below `p*`, or
     (b) some realizable `JointPinsCoreHardWalls.ParamDemand p* (k + 1)` has a
         `LeastTopParam` `t` with `p* ≤ t < S_E`.
   - `leastFailParam_rel_hardWall_of_pinned`: in branch (b), `t` is a relative hard wall above
     `p*` inside `[p*, S_E)` — so no `u ∈ [p*, t]` reaches above `t`, and in particular the
     greatest reachable point `H` of `p*` satisfies `p* ≤ H ≤ t < S_E`.

3. **`ShiftIsoE` cofinality, limit status, and additive indecomposability of `p*` (`Section 3`):**
   - `leastFailParam_mul_omega_le_of_shiftIsoE_succ`: for every `D₀ < p*` with
     `ShiftIsoE (D₀ + 1)`, `(D₀ + 1) + p* = p*`, `(D₀ + 1) * ω ≤ p*`, and `D₀ + 1 < p*`.
   - `leastFailParam_not_covBy_of_shiftIsoE_succ_cofinal`: if successor `ShiftIsoE (D₀ + 1)` cuts
     are cofinal below `p*`, then `p*` is not a successor ordinal (`¬ ∃ q, q ⋖ p*`).
   - `add_leastFailParam_eq_of_cofinal_shiftIsoE_succ`: if successor `ShiftIsoE (D₀ + 1)` cuts
     are cofinal below `p*`, then `∀ a < p*, a + p* = p*` and `∃ γ, 1 ≤ γ ∧ p* = ω ^ γ`
     (so `p*` is additively indecomposable).

4. **`R1Calculator` checks below `ε₀` (`Section 4`, `by decide`):**
   - `r1calc_hardwall_landmarks`: verifies `endpoint` and `intervalCheck` at pure-`R₁`
     additively indecomposable landmarks `0, 1, ω, ω², ω^ω` below `ε₀`.

**Honest scope note:** This module does **not** settle `S_E = C_E` or `RelCut S_E`. Every result
about `p*` is conditional on `S_E < C_E` (except `stageOne_eq_coreLimit_iff_forall_fixedParam`
and the `R1Calculator` checks). Note also that `exists_relHardWall_above_leastFailParam` gives a
*relative* hard wall above `p*` (`∀ u ∈ [p*, H], ∀ c > H, ¬ Reach u c`), not a global `HardWallE H`
(since a `u < p*` could in principle reach past `H`).
-/

namespace LogicUnity.CrossRepo.JointPinsLeastFailParamAnatomy

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsStageTwoTest
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsNoMovingPrefixShift
open Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ## Section 1: `BotRows` localization and relative hard wall / `Reach` bounds at `p*` -/

section BotRowsAndHardWall

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `S_E = C_E` iff every parameter `p < S_E` satisfies `FixedParam S_E p`. -/
theorem stageOne_eq_coreLimit_iff_forall_fixedParam (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 = coreLimit hreg ↔
      ∀ p < (iterCore hreg 1).1, FixedParam (iterCore hreg 1).1 p := by
  constructor
  · intro heq p hp
    exact (fixedParam_iff_at_core (coreLimit_isCore hreg)
      (iterCore_le_core hreg (coreLimit_isCore hreg) 1) hp).mpr
      ((stageOne_eq_coreLimit_iff_forall_E1 hreg).mp heq p hp)
  · intro hall
    refine (stageOne_eq_coreLimit_iff_forall_E1 hreg).mpr fun p hp => ?_
    exact hall p hp (coreLimit hreg) (iterCore_le_core hreg (coreLimit_isCore hreg) 1)

/-- When `S_E < C_E`, `BotRows` fails explicitly at `(c := C_E, w := p*)`. -/
theorem botRows_fail_at_leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    E 1 (cons (botElem hreg) (fun _ => (iterCore hreg 1).1))
        (cons (botElem hreg) (fun _ => coreLimit hreg)) ∧
    botElem hreg < leastFailParam hreg hgap ∧
    leastFailParam hreg hgap < (iterCore hreg 1).1 ∧
    ¬ E 1 (cons (leastFailParam hreg hgap) (fun _ => (iterCore hreg 1).1))
          (cons (leastFailParam hreg hgap) (fun _ => coreLimit hreg)) :=
  ⟨stageOne_E1_coreLimit_bot hreg,
   botElem_lt_leastFailParam hreg hgap,
   leastFailParam_lt_stageOne hreg hgap,
   leastFailParam_not_E1 hreg hgap⟩

theorem not_botRows_of_stageOne_lt_coreLimit (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    ¬ BotRows hreg := by
  intro hbot
  obtain ⟨hrow, hbw, hwS, hnot⟩ := botRows_fail_at_leastFailParam hreg hgap
  exact hnot (hbot (coreLimit hreg) hrow (leastFailParam hreg hgap) hbw hwS)

/-- `p*` is not a core point (since `p* < S_E ≤ C_E`). -/
theorem leastFailParam_not_core (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    ¬ Core (leastFailParam hreg hgap) := by
  intro hc
  have hle : (iterCore hreg 1).1 ≤ leastFailParam hreg hgap :=
    iterCore_le_core hreg hc 1
  exact (not_le_of_gt (leastFailParam_lt_stageOne hreg hgap)) hle

/-- `p*` cannot reach `S_E` (by `NoCross S_E`). -/
theorem not_reach_leastFailParam_stageOne (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    ¬ Reach (leastFailParam hreg hgap) (iterCore hreg 1).1 := by
  intro hreach
  have hlt := noCross_stageOne hreg 0
    (fun _ => leastFailParam hreg hgap)
    (fun _ => (iterCore hreg 1).1)
    hreach 0 le_rfl (leastFailParam_lt_stageOne hreg hgap)
  exact lt_irrefl _ hlt

/-- When `S_E < C_E`, `p*` has a greatest reachable point `H` with `p* ≤ H < S_E`,
and `H` is a relative hard wall above `p*`: no `u ∈ [p*, H]` can reach above `H`. -/
theorem exists_relHardWall_above_leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ H : Ω, leastFailParam hreg hgap ≤ H ∧ H < (iterCore hreg 1).1 ∧
      IsGreatest {z : Ω | Reach (leastFailParam hreg hgap) z} H ∧
      (∀ u, leastFailParam hreg hgap ≤ u → u ≤ H → ∀ c, H < c → ¬ Reach u c) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have hnc := leastFailParam_not_core hreg hgap
  obtain ⟨H, hG⟩ := (not_core_iff_exists_lh (leastFailParam hreg hgap)).mp hnc
  have hreach : Reach (leastFailParam hreg hgap) H := hG.1
  have hpH : leastFailParam hreg hgap ≤ H := reach_le hreach
  have hHS : H < (iterCore hreg 1).1 :=
    noCross_stageOne hreg 0 _ _ hreach 0 le_rfl (leastFailParam_lt_stageOne hreg hgap)
  have hrelWall : ∀ u, leastFailParam hreg hgap ≤ u → u ≤ H → ∀ c, H < c → ¬ Reach u c := by
    intro u hpu huH c hHc huc
    have hpc : Reach (leastFailParam hreg hgap) c :=
      reach_trans (hreach.lower hpu huH) huc
    exact not_le_of_gt hHc (hG.2 hpc)
  exact ⟨H, hpH, hHS, hG, hrelWall⟩

/-- Below `p*`, `MultiFixedParamBelow` holds: every finite strictly increasing prefix
below `p*` fixes its coordinates against any `b ≥ S_E`. -/
theorem leastFailParam_multiFixed (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    MultiFixedParamBelow hreg (leastFailParam hreg hgap) :=
  multiFixedParamBelow_of_fixedParamBelow hreg
    (fun _ hq => fixedParam_of_lt_leastFailParam hreg hgap hq)

end BotRowsAndHardWall

/-! ## Section 2: `ParamDemand` self-closure dichotomy at `p*` -/

section ParamDemandDichotomy

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Self-closure dichotomy at `p*`:** when `S_E < C_E`, either every realizable
`JointPinsCoreLocation.ParamDemand p* (k + 1)` has its `LeastTopParam` strictly below `p*`,
or some realizable `JointPinsCoreLocation.ParamDemand p* (k + 1)` has a `LeastTopParam` `t`
inside `[p*, S_E)`. -/
theorem leastFailParam_paramDemand_dichotomy (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    (∀ (k : ℕ) (q : JointPinsCoreLocation.ParamDemand (leastFailParam hreg hgap) (k + 1)) (t : Ω),
        JointPinsCoreLocation.LeastTopParam q t → t < leastFailParam hreg hgap) ∨
    (∃ (k : ℕ) (q : JointPinsCoreLocation.ParamDemand (leastFailParam hreg hgap) (k + 1)) (t : Ω),
        JointPinsCoreLocation.LeastTopParam q t ∧ leastFailParam hreg hgap ≤ t ∧ t < (iterCore hreg 1).1) := by
  by_cases h : ∀ (k : ℕ) (q : JointPinsCoreLocation.ParamDemand (leastFailParam hreg hgap) (k + 1)) (t : Ω),
      JointPinsCoreLocation.LeastTopParam q t → t < leastFailParam hreg hgap
  · exact Or.inl h
  · push Not at h
    obtain ⟨k, q, t, ht, hpt⟩ := h
    have hP : ParamClosedBelow hreg (leastFailParam hreg hgap) :=
      paramClosedBelow_leastFailParam hreg hgap
    have htS : t < (iterCore hreg 1).1 := hP k q t ht
    exact Or.inr ⟨k, q, t, ht, hpt, htS⟩

/-- Whenever a `JointPinsCoreHardWalls.ParamDemand p* (k + 1)` has a `LeastTopParam` `t`
with `p* ≤ t < S_E`, `t` is a relative hard wall above `p*`, so every reachable point from `p*`
(and in particular the greatest reachable point `H`) satisfies `H ≤ t < S_E`. -/
theorem leastFailParam_rel_hardWall_of_pinned (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    {k : ℕ} {q : JointPinsCoreHardWalls.ParamDemand (leastFailParam hreg hgap) (k + 1)} {t : Ω}
    (ht : JointPinsCoreHardWalls.LeastTopParam q t) (hpt : leastFailParam hreg hgap ≤ t)
    (htS : t < (iterCore hreg 1).1) :
    (∀ u, leastFailParam hreg hgap ≤ u → u ≤ t → ∀ c, t < c → ¬ Reach u c) ∧
    ∃ H : Ω, leastFailParam hreg hgap ≤ H ∧ H ≤ t ∧ H < (iterCore hreg 1).1 ∧
      IsGreatest {z : Ω | Reach (leastFailParam hreg hgap) z} H := by
  have _ := htS
  have hrel := leastTopParam_rel_hardWallE ht
  obtain ⟨H, hpH, hHS, hG, _⟩ := exists_relHardWall_above_leastFailParam hreg hgap
  have hHt : H ≤ t := by
    by_contra hlt
    exact hrel (leastFailParam hreg hgap) le_rfl hpt H (not_le.mp hlt) hG.1
  exact ⟨hrel, H, hpH, hHt, hHS, hG⟩

end ParamDemandDichotomy

/-! ## Section 3: `ShiftIsoE` cofinality, limit status, and additive indecomposability of `p*` -/

section ShiftIsoECofinality

private abbrev Ord0 := Ordinal.{0}

/-- Local successor `ShiftIsoE` absorption and `ω`-multiple bound below `p*`. -/
theorem leastFailParam_mul_omega_le_of_shiftIsoE_succ
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    {D₀ : Ord0} (hD0 : D₀ < leastFailParam ordinal_omegaRegular hgap)
    (hS : ShiftIsoE (D₀ + 1)) :
    (D₀ + 1) + leastFailParam ordinal_omegaRegular hgap =
      leastFailParam ordinal_omegaRegular hgap ∧
    (D₀ + 1) * ω ≤ leastFailParam ordinal_omegaRegular hgap ∧
    D₀ + 1 < leastFailParam ordinal_omegaRegular hgap := by
  obtain ⟨hadd, hmul⟩ := add_succ_leastFailParam_eq_of_shiftIsoE hgap hD0 hS
  have hD0_lt_S : D₀ < (iterCore ordinal_omegaRegular 1).1 :=
    hD0.trans (leastFailParam_lt_stageOne ordinal_omegaRegular hgap)
  have hE1 : E 1 (cons D₀ (fun _ => (iterCore ordinal_omegaRegular 1).1))
                 (cons D₀ (fun _ => coreLimit ordinal_omegaRegular)) :=
    fixedParam_of_lt_leastFailParam ordinal_omegaRegular hgap hD0
      (coreLimit ordinal_omegaRegular)
      (iterCore_le_core ordinal_omegaRegular (coreLimit_isCore _) 1)
  have hDS : (D₀ + 1) + (iterCore ordinal_omegaRegular 1).1 =
      (iterCore ordinal_omegaRegular 1).1 :=
    add_stageOne_eq_of_shiftIsoE_and_E1 hD0_lt_S hS hE1
  have hlt : D₀ + 1 < leastFailParam ordinal_omegaRegular hgap :=
    (fixedParam_iff_lt_leastFailParam ordinal_omegaRegular hgap).mp
      (fixedParam_of_shiftIsoE_add_stageOne hS hDS)
  exact ⟨hadd, hmul, hlt⟩

/-- If successor `ShiftIsoE (D₀ + 1)` cuts are cofinal below `p*`, then `p*` is not a
successor ordinal (`¬ ∃ q, q ⋖ p*`). -/
theorem leastFailParam_not_covBy_of_shiftIsoE_succ_cofinal
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    (hcof : ∀ a < leastFailParam ordinal_omegaRegular hgap,
      ∃ D₀ : Ord0, a ≤ D₀ ∧ D₀ < leastFailParam ordinal_omegaRegular hgap ∧ ShiftIsoE (D₀ + 1)) :
    ¬ ∃ q : Ord0, q ⋖ leastFailParam ordinal_omegaRegular hgap := by
  rintro ⟨q, hcov⟩
  obtain ⟨D₀, hqD0, hD0p, hS⟩ := hcof q hcov.lt
  obtain ⟨_, _, hD1p⟩ := leastFailParam_mul_omega_le_of_shiftIsoE_succ hgap hD0p hS
  have hq_lt : q < D₀ + 1 := lt_of_le_of_lt hqD0 (by simp)
  exact hcov.2 hq_lt hD1p

/-- If successor `ShiftIsoE (D₀ + 1)` cuts are cofinal below `p*`, then `p*` is additively
indecomposable (`∀ a < p*, a + p* = p*`), hence `∃ γ, 1 ≤ γ ∧ p* = ω ^ γ`. -/
theorem add_leastFailParam_eq_of_cofinal_shiftIsoE_succ
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    (hcof : ∀ a < leastFailParam ordinal_omegaRegular hgap,
      ∃ D₀ : Ord0, a ≤ D₀ ∧ D₀ < leastFailParam ordinal_omegaRegular hgap ∧ ShiftIsoE (D₀ + 1)) :
    (∀ a < leastFailParam ordinal_omegaRegular hgap,
      a + leastFailParam ordinal_omegaRegular hgap = leastFailParam ordinal_omegaRegular hgap) ∧
    (∃ γ : Ord0, 1 ≤ γ ∧ leastFailParam ordinal_omegaRegular hgap = ω ^ γ) := by
  set pstar := leastFailParam ordinal_omegaRegular hgap
  have hadd : ∀ a < pstar, a + pstar = pstar := by
    intro a ha
    obtain ⟨D₀, haD0, hD0p, hS⟩ := hcof a ha
    obtain ⟨hD1add, _, _⟩ := leastFailParam_mul_omega_le_of_shiftIsoE_succ hgap hD0p hS
    refine le_antisymm ?_ le_add_self
    calc a + pstar ≤ (D₀ + 1) + pstar :=
          add_le_add_left (haD0.trans (le_self_add)) pstar
      _ = pstar := hD1add
  have hpos : (0 : Ord0) < pstar :=
    lt_of_le_of_lt _root_.zero_le (botElem_lt_leastFailParam ordinal_omegaRegular hgap)
  have hne0 : pstar ≠ 0 := ne_of_gt hpos
  let γ : Ord0 := Ordinal.log ω pstar
  have hpow_le : ω ^ γ ≤ pstar := Ordinal.opow_log_le_self ω hne0
  have hlt_succ : pstar < ω ^ (γ + 1) := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 pstar
  have hp_eq : pstar = ω ^ γ := by
    refine le_antisymm ?_ hpow_le
    by_contra hgt
    have hlt : ω ^ γ < pstar := not_le.mp hgt
    have h_not_add : ∀ n : ℕ, ω ^ γ * (n : Ord0) < pstar := by
      intro n
      induction n with
      | zero => simpa using hpos
      | succ n ih =>
        have hstep : ω ^ γ * ((n + 1 : ℕ) : Ord0) = ω ^ γ * (n : Ord0) + ω ^ γ := by
          rw [Nat.cast_succ, mul_add_one]
        rw [hstep]
        have heq_sum : ω ^ γ * (n : Ord0) + pstar = pstar := hadd _ ih
        calc ω ^ γ * (n : Ord0) + ω ^ γ
            < ω ^ γ * (n : Ord0) + pstar := (add_lt_add_iff_left _).mpr hlt
          _ = pstar := heq_sum
    have hle_sup : ω ^ (γ + 1) ≤ pstar := by
      have hrewrite : ω ^ (γ + 1) = ⨆ n : ℕ, ω ^ γ * (n : Ord0) := by
        rw [Ordinal.opow_add, Ordinal.opow_one, ← Ordinal.mul_iSup, Ordinal.iSup_natCast]
      rw [hrewrite]
      exact ciSup_le fun n => (h_not_add n).le
    exact (not_le_of_gt hlt_succ) hle_sup
  have hγ_ge_one : (1 : Ord0) ≤ γ := by
    by_contra hlt
    have hγ0 : γ = 0 := by
      rw [not_le] at hlt
      exact (Order.lt_one_iff).mp hlt
    have h1 : pstar = 1 := by simpa [hγ0] using hp_eq
    have h1_lt : (1 : Ord0) < pstar := by
      obtain ⟨D₀, _, hD0p, hS⟩ := hcof 0 hpos
      obtain ⟨_, hmul, _⟩ := leastFailParam_mul_omega_le_of_shiftIsoE_succ hgap hD0p hS
      have h1_le_D1 : (1 : Ord0) ≤ D₀ + 1 := by
        simp
      have h1_lt_w : (1 : Ord0) < ω := by simp
      calc (1 : Ord0) < ω := h1_lt_w
        _ = 1 * ω := (one_mul ω).symm
        _ ≤ (D₀ + 1) * ω := mul_le_mul_left h1_le_D1 ω
        _ ≤ pstar := hmul
    exact lt_irrefl pstar (h1 ▸ h1_lt)
  exact ⟨hadd, γ, hγ_ge_one, hp_eq⟩

end ShiftIsoECofinality

/-! ## Section 4: `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmegaSqPlusTwo : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaSqPlusThree : ONote := ONote.oadd oTwo 1 (ONote.oadd ONote.zero 3 ONote.zero)
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaWall : ONote := ONote.oadd oOmega 1 oOmegaPlusOne

/-- Corroborates pure-`R₁` `endpoint` / `intervalCheck` at additively indecomposable landmarks
`0, ω, ω², ω^ω` below `ε₀`. -/
theorem r1calc_hardwall_landmarks :
    endpoint oZero = oZero ∧
    endpoint oOmega = oOmegaPlusOne ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaSq = oOmegaSqPlusTwo ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusThree, by decide⟩ = false ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaWall := by
  decide

end R1CalcChecks

#print axioms stageOne_eq_coreLimit_iff_forall_fixedParam
#print axioms botRows_fail_at_leastFailParam
#print axioms not_botRows_of_stageOne_lt_coreLimit
#print axioms leastFailParam_not_core
#print axioms not_reach_leastFailParam_stageOne
#print axioms exists_relHardWall_above_leastFailParam
#print axioms leastFailParam_multiFixed
#print axioms leastFailParam_paramDemand_dichotomy
#print axioms leastFailParam_rel_hardWall_of_pinned
#print axioms leastFailParam_mul_omega_le_of_shiftIsoE_succ
#print axioms leastFailParam_not_covBy_of_shiftIsoE_succ_cofinal
#print axioms add_leastFailParam_eq_of_cofinal_shiftIsoE_succ
#print axioms r1calc_hardwall_landmarks

end LogicUnity.CrossRepo.JointPinsLeastFailParamAnatomy
