import LogicUnity.CrossRepo.JointPinsParamClosureEquiv
import LogicUnity.CrossRepo.JointPinsLowerCutAlgebra
import R1Calculator.Correctness

/-!
# JOINTPINS (`E` side): `LowerCut` / `ShiftIsoE` Bounds, Absorption, and Additive Indecomposability of `p*`

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E` side)
by connecting `JointPinsParamClosureEquiv` and `JointPinsLowerCutAlgebra` (`A-R1606`).

All theorems are **unconditional in ZFC** (no normal measure, no large-cardinal hypothesis).
This file does **not** settle `S_E = C_E`; it proves structural closure and lower-bound laws
for the least failing parameter `p* = leastFailParam ordinal_omegaRegular hgap < S_E` whenever
`S_E < C_E`:

1. **General cut-to-`p*` lower bounds (`Section 1`):**
   - `le_leastFailParam_of_paramClosedBelow`
   - `le_leastFailParam_of_relCut1`
   - `le_leastFailParam_of_relCut`
   - `le_leastFailParam_of_lowerCut`
   - `mul_omega_le_leastFailParam_of_lowerCut_succ`
   - `succ_lt_leastFailParam_of_lowerCut_succ`

2. **Local successor-`LowerCut` absorption and additive indecomposability of `p*` (`Section 2`):**
   - `add_succ_leastFailParam_of_lowerCut_succ`: for every `H` with `LowerCut (H + 1)`
     (no `D + S_E = S_E` hypothesis needed), `(H + 1) + p* = p*`, `(H + 1) * ω ≤ p*`,
     and `H + 1 < p*`.
   - `not_leastFailParam_eq_lowerCut_succ`: `p*` cannot be `H + 1` for any `LowerCut (H + 1)`.
   - `lowerCut_succ_add_lt_leastFailParam` and `lowerCut_succ_mul_nat_lt_leastFailParam`:
     successor `LowerCut`s are closed under `+` and `· n` strictly below `p*`.
   - `isAddIndecomposable_leastFailParam_of_cofinal_lowerCut_succ`: if successor `LowerCut`s
     are cofinal below `p*`, then `∀ a < p*, a + p* = p*` and `∃ γ, 1 ≤ γ ∧ p* = ω ^ γ`.
   - `leastFailParam_addIndecomp_or_lowerCut_succ_gap`: the exact dichotomy.

3. **Unconditional ZFC bounds above `ε₀` (`Section 3`):**
   - `eps0_mul_omega_add_three_mul_omega_le_leastFailParam`: `(ε₀ * ω + 3) * ω ≤ p*`
     (sharpening `JointPinsParamClosureEquiv.omega_sq_le_leastFailParam`).
   - `add_eps0_mul_omega_add_three_leastFailParam_eq`: `(ε₀ * ω + 3) + p* = p*`.
   - `mul_nat_add_eps0_mul_omega_add_three_leastFailParam_eq`: `((ε₀ * ω + 3) * n) + p* = p*`.
   - `paramClosedBelow_eps0_mul_omega_add_three_mul_omega`:
     `ParamClosedBelow ordinal_omegaRegular ((ε₀ * ω + 3) * ω)`.
   - `fixedParam_stageOne_of_lt_eps0_mul_omega_add_three_mul_omega`:
     `∀ p < (ε₀ * ω + 3) * ω, FixedParam S_E p`.

4. **`R1Calculator` checks below `ε₀` (`Section 4`, `by decide`):**
   - Corroborates pure-`R₁` walls/intervals at `0, 1, ω, ω^2, ω^ω`.
-/

namespace LogicUnity.CrossRepo.JointPinsLeastFailParamBounds

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsOpusRestart (RelCut)
open LogicUnity.CrossRepo.JointPinsOpusLowerCut (LowerCut lowerCut_le_stageOne)
open LogicUnity.CrossRepo.JointPinsOpusLowerToRestart (relCut_of_lowerCut)
open LogicUnity.CrossRepo.JointPinsLowerCutAlgebra
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open scoped Ordinal

set_option linter.unusedSectionVars false

private abbrev Ord0 := Ordinal.{0}
private noncomputable abbrev eps0' : Ord0 := LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.eps0

/-! ## Section 1: General cut-to-`p*` lower bounds -/

section CutBounds

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Any `B ≤ S_E` with `ParamClosedBelow hreg B` lies at or below `p*` whenever `S_E < C_E`. -/
theorem le_leastFailParam_of_paramClosedBelow (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) {B : Ω} (hBS : B ≤ (iterCore hreg 1).1)
    (hB : ParamClosedBelow hreg B) :
    B ≤ leastFailParam hreg hgap := by
  by_contra hlt
  exact not_paramClosedBelow_of_gt_leastFailParam hreg hgap (not_le.mp hlt) hBS hB

/-- Any `B ≤ S_E` satisfying width-1 `RelCut1 B` lies at or below `p*` whenever `S_E < C_E`. -/
theorem le_leastFailParam_of_relCut1 (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) {B : Ω} (hBS : B ≤ (iterCore hreg 1).1)
    (hB : RelCut1 B) :
    B ≤ leastFailParam hreg hgap :=
  le_leastFailParam_of_paramClosedBelow hreg hgap hBS (paramClosedBelow_of_relCut1 hreg hBS hB)

/-- Any `B ≤ S_E` satisfying `RelCut B` lies at or below `p*` whenever `S_E < C_E`. -/
theorem le_leastFailParam_of_relCut (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) {B : Ω} (hBS : B ≤ (iterCore hreg 1).1)
    (hB : RelCut B) :
    B ≤ leastFailParam hreg hgap :=
  le_leastFailParam_of_relCut1 hreg hgap hBS (relCut1_of_relCut hB)

end CutBounds

section LowerCutToLeastFailParam

/-- On `Ordinal.{0}`, any `LowerCut B` satisfies `B ≤ p*` whenever `S_E < C_E`. -/
theorem le_leastFailParam_of_lowerCut
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    {B : Ord0} (hB : LowerCut B) :
    B ≤ leastFailParam ordinal_omegaRegular hgap :=
  le_leastFailParam_of_relCut ordinal_omegaRegular hgap
    (lowerCut_le_stageOne ordinal_omegaRegular hB) (relCut_of_lowerCut hB)

/-- On `Ordinal.{0}`, any `LowerCut (H + 1)` satisfies `(H + 1) * ω ≤ p*` and `H + 1 < p*`. -/
theorem mul_omega_le_leastFailParam_of_lowerCut_succ
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    {H : Ord0} (hH : LowerCut (H + 1)) :
    (H + 1) * ω ≤ leastFailParam ordinal_omegaRegular hgap :=
  le_leastFailParam_of_lowerCut hgap (lowerCut_mul_omega_of_succ hH)

theorem succ_lt_leastFailParam_of_lowerCut_succ
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    {H : Ord0} (hH : LowerCut (H + 1)) :
    H + 1 < leastFailParam ordinal_omegaRegular hgap := by
  have h1 : H + 1 < (H + 1) * ω := by
    have hpos : (0 : Ord0) < H + 1 := Order.lt_add_one_iff.mpr _root_.zero_le
    have h1lt : (1 : Ord0) < ω := Ordinal.one_lt_omega0
    calc H + 1 = (H + 1) * 1 := (mul_one _).symm
      _ < (H + 1) * ω := (Ordinal.isNormal_mul_right hpos).strictMono h1lt
  exact h1.trans_le (mul_omega_le_leastFailParam_of_lowerCut_succ hgap hH)

end LowerCutToLeastFailParam

/-! ## Section 2: Local successor-`LowerCut` absorption and additive indecomposability of `p*` -/

section LocalAbsorption

/-- **Local successor-`LowerCut` absorption by `p*` (no `D + S_E = S_E` assumption needed):**
For every `H` with `LowerCut (H + 1)`, we have `(H + 1) + p* = p*`, `(H + 1) * ω ≤ p*`,
and `H + 1 < p*`. -/
theorem add_succ_leastFailParam_of_lowerCut_succ
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    {H : Ord0} (hH : LowerCut (H + 1)) :
    (H + 1) + leastFailParam ordinal_omegaRegular hgap =
      leastFailParam ordinal_omegaRegular hgap ∧
    (H + 1) * ω ≤ leastFailParam ordinal_omegaRegular hgap ∧
    H + 1 < leastFailParam ordinal_omegaRegular hgap := by
  have hlt : H + 1 < leastFailParam ordinal_omegaRegular hgap :=
    succ_lt_leastFailParam_of_lowerCut_succ hgap hH
  have hH_lt : H < leastFailParam ordinal_omegaRegular hgap :=
    (lt_add_one H).trans hlt
  have hS : LogicUnity.CrossRepo.JointPinsNoMovingPrefixShift.ShiftIsoE (H + 1) :=
    shiftIsoE_of_lowerCut_succ hH
  have hpair := add_succ_leastFailParam_eq_of_shiftIsoE hgap hH_lt hS
  exact ⟨hpair.1, hpair.2, hlt⟩

/-- `p*` can never be of the form `H + 1` with `LowerCut (H + 1)`. -/
theorem not_leastFailParam_eq_lowerCut_succ
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    {H : Ord0} (hH : LowerCut (H + 1)) :
    leastFailParam ordinal_omegaRegular hgap ≠ H + 1 :=
  (succ_lt_leastFailParam_of_lowerCut_succ hgap hH).ne'

/-- Successor `LowerCut`s are closed under addition and stay strictly below `p*`. -/
theorem lowerCut_succ_add_lt_leastFailParam
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    {H₁ H₂ : Ord0} (h₁ : LowerCut (H₁ + 1)) (h₂ : LowerCut (H₂ + 1)) :
    LowerCut ((H₁ + 1) + (H₂ + 1)) ∧
    (H₁ + 1) + (H₂ + 1) < leastFailParam ordinal_omegaRegular hgap := by
  have hadd : LowerCut ((H₁ + 1) + (H₂ + 1)) := lowerCut_add_of_succ h₁ h₂
  have hadd_succ : LowerCut (((H₁ + 1) + H₂) + 1) := by
    rw [add_assoc]; exact hadd
  have hlt : ((H₁ + 1) + H₂) + 1 < leastFailParam ordinal_omegaRegular hgap :=
    succ_lt_leastFailParam_of_lowerCut_succ hgap hadd_succ
  exact ⟨hadd, by rw [← add_assoc]; exact hlt⟩

/-- For every `LowerCut (H + 1)` and every `n : ℕ`, `(H + 1) * n < p*` and
`LowerCut ((H + 1) * n)`. -/
theorem lowerCut_succ_mul_nat_lt_leastFailParam
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    {H : Ord0} (hH : LowerCut (H + 1)) (n : ℕ) :
    LowerCut ((H + 1) * (n : Ord0)) ∧
    (H + 1) * (n : Ord0) < leastFailParam ordinal_omegaRegular hgap := by
  have hmul : LowerCut ((H + 1) * (n : Ord0)) := lowerCut_mul_nat_of_succ hH n
  have hlt_w : (H + 1) * (n : Ord0) < (H + 1) * ω := by
    have hpos : (0 : Ord0) < H + 1 := Order.lt_add_one_iff.mpr _root_.zero_le
    exact (Ordinal.isNormal_mul_right hpos).strictMono (Ordinal.natCast_lt_omega0 n)
  exact ⟨hmul, hlt_w.trans_le (mul_omega_le_leastFailParam_of_lowerCut_succ hgap hH)⟩

/-- **Additive indecomposability of `p*` under cofinal successor `LowerCut`s:**
if successor `LowerCut` cuts are cofinal below `p*`, then `∀ a < p*, a + p* = p*`
and `∃ γ : Ordinal.{0}, 1 ≤ γ ∧ p* = ω ^ γ`. -/
theorem isAddIndecomposable_leastFailParam_of_cofinal_lowerCut_succ
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    (hcof : ∀ a < leastFailParam ordinal_omegaRegular hgap,
      ∃ H : Ord0, a ≤ H ∧ LowerCut (H + 1)) :
    (∀ a < leastFailParam ordinal_omegaRegular hgap,
      a + leastFailParam ordinal_omegaRegular hgap =
        leastFailParam ordinal_omegaRegular hgap) ∧
    ∃ γ : Ord0, 1 ≤ γ ∧ leastFailParam ordinal_omegaRegular hgap = ω ^ γ := by
  set pstar := leastFailParam ordinal_omegaRegular hgap
  have hadd : ∀ a < pstar, a + pstar = pstar := by
    intro a ha
    obtain ⟨H, haH, hH⟩ := hcof a ha
    have habs : (H + 1) + pstar = pstar :=
      (add_succ_leastFailParam_of_lowerCut_succ hgap hH).1
    refine le_antisymm ?_ le_add_self
    calc a + pstar ≤ (H + 1) + pstar := add_le_add_left (haH.trans (lt_add_one H).le) pstar
      _ = pstar := habs
  have hp_pos : (0 : Ord0) < pstar :=
    lt_of_le_of_lt _root_.zero_le (botElem_lt_leastFailParam ordinal_omegaRegular hgap)
  have hp_add : ∀ a < pstar, ∀ b < pstar, a + b < pstar := by
    intro a ha b hb
    have h1 : a + b < a + pstar := (add_lt_add_iff_left a).mpr hb
    rwa [hadd a ha] at h1
  let γ : Ord0 := Ordinal.log ω pstar
  have hle : ω ^ γ ≤ pstar := Ordinal.opow_log_le_self ω hp_pos.ne'
  have hlt_succ : pstar < ω ^ (γ + 1) :=
    Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 pstar
  have heq : pstar = ω ^ γ := by
    refine le_antisymm ?_ hle
    by_contra hnot
    have hpow_lt : ω ^ γ < pstar := not_le.mp hnot
    have hmul_lt : ∀ n : ℕ, ω ^ γ * (n : Ord0) < pstar := by
      intro n
      induction n with
      | zero => simpa using hp_pos
      | succ n ih =>
        rw [Nat.cast_succ, mul_add_one]
        exact hp_add _ ih _ hpow_lt
    have hsup_le : ω ^ γ * ω ≤ pstar := by
      rw [show ω ^ γ * ω = ω ^ γ * (⨆ n : ℕ, (n : Ord0)) by rw [Ordinal.iSup_natCast],
          Ordinal.mul_iSup]
      exact ciSup_le fun n => (hmul_lt n).le
    rw [← Ordinal.opow_add_one] at hsup_le
    exact not_lt_of_ge hsup_le hlt_succ
  have hγ_ge_one : (1 : Ord0) ≤ γ := by
    have hω_le_sq : ω ≤ ω ^ (2 : Ord0) := by
      calc ω = ω ^ (1 : Ord0) := (Ordinal.opow_one ω).symm
        _ ≤ ω ^ (2 : Ord0) := Ordinal.opow_le_opow_right Ordinal.omega0_pos (by norm_num)
    have hω_le : ω ≤ pstar := hω_le_sq.trans (omega_sq_le_leastFailParam hgap)
    rw [← Ordinal.opow_one ω] at hω_le
    exact (Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).mp (heq ▸ hω_le)
  exact ⟨hadd, γ, hγ_ge_one, heq⟩

/-- **Exact dichotomy for `p*`:** either `p*` is additively indecomposable (`∃ γ ≥ 1, p* = ω ^ γ`),
or there is a strict bound `a < p*` with no successor `LowerCut` in `(a, p*]`. -/
theorem leastFailParam_addIndecomp_or_lowerCut_succ_gap
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular) :
    (∃ γ : Ord0, 1 ≤ γ ∧ leastFailParam ordinal_omegaRegular hgap = ω ^ γ) ∨
    (∃ a < leastFailParam ordinal_omegaRegular hgap, ∀ H : Ord0, a ≤ H → ¬ LowerCut (H + 1)) := by
  by_cases hcof : ∀ a < leastFailParam ordinal_omegaRegular hgap,
      ∃ H : Ord0, a ≤ H ∧ LowerCut (H + 1)
  · exact Or.inl (isAddIndecomposable_leastFailParam_of_cofinal_lowerCut_succ hgap hcof).2
  · push Not at hcof
    exact Or.inr hcof

end LocalAbsorption

/-! ## Section 3: Unconditional ZFC lower bounds and absorption above `ε₀` -/

section ConcreteBoundsAboveEps0

/-- **New unconditional ZFC lower bound on `p*` (when `S_E < C_E`):**
`(ε₀ * ω + 3) * ω ≤ p*`, sharpening `JointPinsParamClosureEquiv.omega_sq_le_leastFailParam`. -/
theorem eps0_mul_omega_add_three_mul_omega_le_leastFailParam
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular) :
    (eps0' * ω + 3) * ω ≤ leastFailParam ordinal_omegaRegular hgap :=
  le_leastFailParam_of_lowerCut hgap lowerCut_eps0_mul_omega_add_three_mul_omega

/-- **Unconditional ZFC absorption of `ε₀ * ω + 3` by `p*`:** `(ε₀ * ω + 3) + p* = p*`. -/
theorem add_eps0_mul_omega_add_three_leastFailParam_eq
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular) :
    (eps0' * ω + 3) + leastFailParam ordinal_omegaRegular hgap =
      leastFailParam ordinal_omegaRegular hgap :=
  add_leastFailParam_eq_of_shiftIsoE hgap
    (shiftIsoE_eps0_mul_omega_add_three :
      LogicUnity.CrossRepo.JointPinsNoMovingPrefixShift.ShiftIsoE (eps0' * ω + 3))
    add_stageOne_eq_eps0_mul_omega_add_three

/-- For every `n : ℕ`, `((ε₀ * ω + 3) * n) + p* = p*` when `S_E < C_E`. -/
theorem mul_nat_add_eps0_mul_omega_add_three_leastFailParam_eq
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular) :
    ∀ n : ℕ, ((eps0' * ω + 3) * (n : Ord0)) + leastFailParam ordinal_omegaRegular hgap =
      leastFailParam ordinal_omegaRegular hgap
  | 0 => by simp
  | n + 1 => by
      rw [Nat.cast_succ, mul_add_one, add_assoc,
          add_eps0_mul_omega_add_three_leastFailParam_eq hgap,
          mul_nat_add_eps0_mul_omega_add_three_leastFailParam_eq hgap n]

/-- **Unconditional ZFC `ParamClosedBelow` threshold:** `ParamClosedBelow` holds below
`(ε₀ * ω + 3) * ω`. -/
theorem paramClosedBelow_eps0_mul_omega_add_three_mul_omega :
    ParamClosedBelow ordinal_omegaRegular ((eps0' * ω + 3) * ω) :=
  paramClosedBelow_of_relCut ordinal_omegaRegular
    eps0_mul_omega_add_three_mul_omega_le_stageOne
    relCut_eps0_mul_omega_add_three_mul_omega

/-- **Unconditional ZFC `FixedParam S_E` below `(ε₀ * ω + 3) * ω`:**
every parameter `p < (ε₀ * ω + 3) * ω` is fixed by `E` against every roof `b ≥ S_E`. -/
theorem fixedParam_stageOne_of_lt_eps0_mul_omega_add_three_mul_omega
    {p : Ord0} (hp : p < (eps0' * ω + 3) * ω) :
    FixedParam (iterCore ordinal_omegaRegular 1).1 p := by
  have htfae := paramClosedBelow_tfae ordinal_omegaRegular
    eps0_mul_omega_add_three_mul_omega_le_stageOne
  have hfp : FixedParamBelow ordinal_omegaRegular ((eps0' * ω + 3) * ω) :=
    (htfae.out 0 2 (by simp) (by simp)).mp paramClosedBelow_eps0_mul_omega_add_three_mul_omega
  exact hfp p hp

end ConcreteBoundsAboveEps0

/-! ## Section 4: `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero

/-- `R1Calculator.intervalCheck` checks (`by decide`) corroborating pure-`R₁` walls/intervals
across the additively-indecomposable landmarks `1, ω, ω^2, ω^ω < ε₀`. -/
theorem r1calc_addindecomp_landmarks_check :
    intervalCheck ⟨oZero, by decide⟩ ⟨oOne, by decide⟩ = false ∧
    intervalCheck ⟨oOne, by decide⟩ ⟨oOmega, by decide⟩ = false ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaSq, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaPowOmega, by decide⟩ = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsLeastFailParamBounds

open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms le_leastFailParam_of_paramClosedBelow
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms le_leastFailParam_of_relCut1
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms le_leastFailParam_of_relCut
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms le_leastFailParam_of_lowerCut
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms mul_omega_le_leastFailParam_of_lowerCut_succ
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms succ_lt_leastFailParam_of_lowerCut_succ
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms add_succ_leastFailParam_of_lowerCut_succ
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms not_leastFailParam_eq_lowerCut_succ
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms lowerCut_succ_add_lt_leastFailParam
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms lowerCut_succ_mul_nat_lt_leastFailParam
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms isAddIndecomposable_leastFailParam_of_cofinal_lowerCut_succ
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms leastFailParam_addIndecomp_or_lowerCut_succ_gap
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms eps0_mul_omega_add_three_mul_omega_le_leastFailParam
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms add_eps0_mul_omega_add_three_leastFailParam_eq
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms mul_nat_add_eps0_mul_omega_add_three_leastFailParam_eq
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms paramClosedBelow_eps0_mul_omega_add_three_mul_omega
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms fixedParam_stageOne_of_lt_eps0_mul_omega_add_three_mul_omega
open LogicUnity.CrossRepo.JointPinsLeastFailParamBounds in
#print axioms r1calc_addindecomp_landmarks_check
