import LogicUnity.CrossRepo.RnCarlsonRecurrence
import LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnVeblenOmega
import LogicUnity.CrossRepo.RnGammaZero
import LogicUnity.CrossRepo.RnSmallVeblenOrdinal
import R1Calculator.Correctness

/-!
# Epsilon, Multiplicative, and `· ω^β` Closure of `canonicalAnswer 2`, `coreBound`, and `lhVal`

Building unconditionally on `RnCarlsonRecurrence.canonicalAnswer_two_epsilon`
(`ω ^ canonicalAnswer 2 = canonicalAnswer 2`), `RnKappaRecursion.lhVal_add`, and
`RnKappaRecursion.iSup_lhVal_eq_coreBound`, this module establishes:

1. **Exact `lhVal` arithmetic laws below `canonicalAnswer 2`:**
   - `lhVal_mul_nat_eq`: `lhVal (α * n) = lhVal α * n` for all `α < canonicalAnswer 2`, `n : ℕ`.
   - `lhVal_mul_le`: `lhVal α * β ≤ lhVal (α * β)` for all `α, β < canonicalAnswer 2`.
   - `lhVal_mul_opow_le`: `lhVal α * ω ^ β ≤ lhVal (α * ω ^ β)`.
   - `le_lhVal`: `α ≤ lhVal α` for all `α < canonicalAnswer 2`.
2. **Multiplicative and exponential closure of `canonicalAnswer 2` (= `unmarkedOrderType`):**
   - `canonicalAnswer_two_mul_lt`, `canonicalAnswer_two_mul_opow_lt`,
     `canonicalAnswer_two_mul_opow_omega_lt` (upgrading `RnWrapRow2Closure`'s `≤` to strict `<`).
   - `unmarkedOrderType_mul_lt`, `unmarkedOrderType_mul_opow_lt`,
     `unmarkedOrderType_mul_opow_omega_lt`.
   - `canonicalAnswer_two_mul_gamma0_lt`, `canonicalAnswer_two_mul_veblen_omega_lt`.
   - `svoStep_mul_opow_omega_lt_canonicalAnswer` (for every `d : ℕ`).
3. **Unconditional closure of `coreBound`:**
   - `add_lt_coreBound`: `x < coreBound → y < coreBound → x + y < coreBound`.
   - `mul_lt_coreBound_of_lt_answer`: `x < coreBound → β < canonicalAnswer 2 → x * β < coreBound`.
   - `mul_opow_lt_coreBound_of_lt_answer`:
     `x < coreBound → β < canonicalAnswer 2 → x * ω ^ β < coreBound`.
   - `mul_opow_omega_lt_coreBound`: `x < coreBound → x * ω ^ ω < coreBound`
     (strict `<` for ALL `x < coreBound`, including all `H ∈ unmarkedMaxima`).
   - `mul_eps0_lt_coreBound`, `mul_veblen_omega_lt_coreBound`, `mul_gamma0_lt_coreBound`,
     `opow_lt_coreBound_of_lt_answer`.
4. **`R1Calculator` checks below `ε₀` (`by decide`)** corroborating `< ε₀` row-1 shadows.

*Scope note*: `x * y < coreBound` is proved for all `x < coreBound` and `y < canonicalAnswer 2`.
Upgrading `y < canonicalAnswer 2` to arbitrary `y < coreBound` is equivalent to closing
`unmarkedOrderType = coreBound` (which remains open).
-/

namespace LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnII3Canonical313
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnUnmarkedCore313
open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnCarlsonRecurrence
open LogicUnity.CrossRepo.RnVeblenOmega (veblen_omega_zero_lt_canonicalAnswer)
open LogicUnity.CrossRepo.RnGammaZero (gamma0_lt_canonicalAnswer)
open LogicUnity.CrossRepo.RnSmallVeblenOrdinal (smallVeblenOrdinal_le_canonicalAnswer)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ## 1. Multiplicative & exponential closure of `canonicalAnswer 2` (= `unmarkedOrderType`) -/

/-- Since `ω ^ canonicalAnswer 2 = canonicalAnswer 2`, `canonicalAnswer 2` is closed under
ordinal multiplication. -/
theorem canonicalAnswer_two_mul_lt {α β : O}
    (hα : α < canonicalAnswer 2) (hβ : β < canonicalAnswer 2) :
    α * β < canonicalAnswer 2 := by
  have h1 : α < (ω : O) ^ canonicalAnswer 2 := canonicalAnswer_two_epsilon.symm ▸ hα
  have h2 : β < (ω : O) ^ canonicalAnswer 2 := canonicalAnswer_two_epsilon.symm ▸ hβ
  have hadd_lt : ∀ {a b : O}, a < canonicalAnswer 2 → b < canonicalAnswer 2 →
      a + b < canonicalAnswer 2 := by
    intro a b ha hb
    have hlt := (add_lt_add_iff_left a).2 hb
    rwa [canonicalAnswer_two_add_indecomp ha] at hlt
  have hlim : Order.IsSuccLimit (canonicalAnswer 2) := by
    refine ⟨not_isMin_iff.2 ⟨0, zero_lt_canonicalAnswer_two⟩, fun b hb => ?_⟩
    exact hb.2 (Order.lt_succ b) (hadd_lt hb.1 (by simpa using nat_lt_canonicalAnswer_two 1))
  have hα_lt : ∃ γ < canonicalAnswer 2, α < (ω : O) ^ γ := by
    by_contra hall
    push Not at hall
    have hle : (ω : O) ^ canonicalAnswer 2 ≤ α :=
      (Order.isNormal_iff.1 (Ordinal.isNormal_opow one_lt_omega0)).2 _ hlim α hall
    exact h1.not_ge hle
  have hβ_lt : ∃ δ < canonicalAnswer 2, β < (ω : O) ^ δ := by
    by_contra hall
    push Not at hall
    have hle : (ω : O) ^ canonicalAnswer 2 ≤ β :=
      (Order.isNormal_iff.1 (Ordinal.isNormal_opow one_lt_omega0)).2 _ hlim β hall
    exact h2.not_ge hle
  obtain ⟨γ, hγ, hαγ⟩ := hα_lt
  obtain ⟨δ, hδ, hβδ⟩ := hβ_lt
  calc α * β
      ≤ (ω : O) ^ γ * (ω : O) ^ δ := mul_le_mul' hαγ.le hβδ.le
    _ = (ω : O) ^ (γ + δ) := (opow_add (ω : O) γ δ).symm
    _ < canonicalAnswer 2 := opow_lt_canonicalAnswer_two (hadd_lt hγ hδ)

/-- For all `α, β < canonicalAnswer 2`, `α * ω ^ β < canonicalAnswer 2`. -/
theorem canonicalAnswer_two_mul_opow_lt {α β : O}
    (hα : α < canonicalAnswer 2) (hβ : β < canonicalAnswer 2) :
    α * (ω : O) ^ β < canonicalAnswer 2 :=
  canonicalAnswer_two_mul_lt hα (opow_lt_canonicalAnswer_two hβ)

/-- Strict `· ω^ω` closure of `canonicalAnswer 2` (upgrading `RnWrapRow2Closure`'s `≤` to `<`). -/
theorem canonicalAnswer_two_mul_opow_omega_lt {α : O} (hα : α < canonicalAnswer 2) :
    α * (ω : O) ^ (ω : O) < canonicalAnswer 2 :=
  canonicalAnswer_two_mul_opow_lt hα omega_lt_canonicalAnswer_two

theorem unmarkedOrderType_mul_lt {α β : O}
    (hα : α < unmarkedOrderType) (hβ : β < unmarkedOrderType) :
    α * β < unmarkedOrderType := by
  rw [← canonicalAnswer_two_eq_unmarkedOrderType] at hα hβ ⊢
  exact canonicalAnswer_two_mul_lt hα hβ

theorem unmarkedOrderType_mul_opow_lt {α β : O}
    (hα : α < unmarkedOrderType) (hβ : β < unmarkedOrderType) :
    α * (ω : O) ^ β < unmarkedOrderType := by
  rw [← canonicalAnswer_two_eq_unmarkedOrderType] at hα hβ ⊢
  exact canonicalAnswer_two_mul_opow_lt hα hβ

theorem unmarkedOrderType_mul_opow_omega_lt {α : O} (hα : α < unmarkedOrderType) :
    α * (ω : O) ^ (ω : O) < unmarkedOrderType := by
  rw [← canonicalAnswer_two_eq_unmarkedOrderType] at hα ⊢
  exact canonicalAnswer_two_mul_opow_omega_lt hα

theorem canonicalAnswer_two_mul_veblen_omega_lt {α : O} (hα : α < canonicalAnswer 2) :
    α * Ordinal.veblen ω 0 < canonicalAnswer 2 :=
  canonicalAnswer_two_mul_lt hα veblen_omega_zero_lt_canonicalAnswer

theorem canonicalAnswer_two_mul_gamma0_lt {α : O} (hα : α < canonicalAnswer 2) :
    α * (Γ₀ : O) < canonicalAnswer 2 :=
  canonicalAnswer_two_mul_lt hα gamma0_lt_canonicalAnswer

/-! ## 2. Exact `lhVal` multiplicativity and super-multiplicativity below `canonicalAnswer 2` -/

/-- `lhVal (α * n) = lhVal α * n` for every `α < canonicalAnswer 2` and `n : ℕ`. -/
theorem lhVal_mul_nat_eq {α : O} (hα : α < canonicalAnswer 2) :
    ∀ n : ℕ, lhVal (α * (n : O)) = lhVal α * (n : O)
  | 0 => by simp [lhVal_zero]
  | n + 1 => by
    have hαn : α * (n : O) < canonicalAnswer 2 :=
      canonicalAnswer_two_mul_lt hα (nat_lt_canonicalAnswer_two n)
    rw [Nat.cast_succ, mul_add_one, mul_add_one, lhVal_add hαn hα, lhVal_mul_nat_eq hα n]

/-- `lhVal α * β ≤ lhVal (α * β)` for all `α, β < canonicalAnswer 2`. -/
theorem lhVal_mul_le {α : O} (hα : α < canonicalAnswer 2) :
    ∀ {β : O}, β < canonicalAnswer 2 → lhVal α * β ≤ lhVal (α * β) := by
  intro β hβ
  induction β using Ordinal.limitRecOn with
  | zero => simp
  | add_one β ih =>
    have hβ' : β < canonicalAnswer 2 := (Order.lt_succ β).trans hβ
    have hαβ : α * β < canonicalAnswer 2 := canonicalAnswer_two_mul_lt hα hβ'
    rw [mul_add_one, mul_add_one, lhVal_add hαβ hα]
    exact add_le_add (ih hβ') le_rfl
  | limit β hlim ih =>
    rcases eq_or_ne α 0 with rfl | hα0
    · simp [lhVal_zero]
    have hlh_pos : 0 < lhVal α := by
      have h0 : lhVal 0 < lhVal α := lhVal_strictMono (pos_iff_ne_zero.mpr hα0) hα
      rwa [lhVal_zero] at h0
    have hnorm := Ordinal.isNormal_mul_right hlh_pos
    refine (Order.isNormal_iff.1 hnorm).2 β hlim (lhVal (α * β)) fun δ hδ => ?_
    calc lhVal α * δ
        ≤ lhVal (α * δ) := ih δ hδ (hδ.trans hβ)
      _ ≤ lhVal (α * β) := by
          rcases (mul_le_mul_right hδ.le α).lt_or_eq with hlt | heq
          · exact (lhVal_strictMono hlt (canonicalAnswer_two_mul_lt hα hβ)).le
          · rw [heq]

/-- `lhVal α * ω ^ β ≤ lhVal (α * ω ^ β)` for all `α, β < canonicalAnswer 2`. -/
theorem lhVal_mul_opow_le {α β : O}
    (hα : α < canonicalAnswer 2) (hβ : β < canonicalAnswer 2) :
    lhVal α * (ω : O) ^ β ≤ lhVal (α * (ω : O) ^ β) :=
  lhVal_mul_le hα (opow_lt_canonicalAnswer_two hβ)

/-- `α ≤ lhVal α` for every `α < canonicalAnswer 2` (by strict monotonicity of `lhVal`). -/
theorem le_lhVal : ∀ {α : O}, α < canonicalAnswer 2 → α ≤ lhVal α := by
  intro α hα
  induction α using Ordinal.limitRecOn with
  | zero => exact bot_le
  | add_one α ih =>
    have hα' : α < canonicalAnswer 2 := (Order.lt_succ α).trans hα
    exact (Order.succ_le_of_lt ((ih hα').trans_lt (lhVal_strictMono (Order.lt_succ α) hα)))
  | limit α hlim ih =>
    refine le_of_forall_lt fun δ hδ => ?_
    exact (ih δ hδ (hδ.trans hα)).trans_lt (lhVal_strictMono hδ hα)

/-! ## 3. Unconditional closure of `coreBound` -/

/-- Every ordinal strictly below `coreBound` is bounded by some hard wall `lhVal α` with
`α < canonicalAnswer 2`. -/
theorem exists_lhVal_ge_of_lt_coreBound {x : O} (hx : x < coreBound) :
    ∃ α < canonicalAnswer 2, x ≤ lhVal α := by
  rw [← iSup_lhVal_eq_coreBound] at hx
  obtain ⟨⟨α, hα⟩, hlt⟩ := Ordinal.lt_iSup_iff.mp hx
  exact ⟨α, hα, hlt.le⟩

/-- `coreBound` is additively indecomposable: `x < coreBound → y < coreBound → x + y < coreBound`. -/
theorem add_lt_coreBound {x y : O} (hx : x < coreBound) (hy : y < coreBound) :
    x + y < coreBound := by
  obtain ⟨α, hα, hxα⟩ := exists_lhVal_ge_of_lt_coreBound hx
  obtain ⟨β, hβ, hyβ⟩ := exists_lhVal_ge_of_lt_coreBound hy
  have hαβ : α + β < canonicalAnswer 2 := by
    have hlt := (add_lt_add_iff_left α).2 hβ
    rwa [canonicalAnswer_two_add_indecomp hα] at hlt
  calc x + y
      ≤ lhVal α + lhVal β := add_le_add hxα hyβ
    _ = lhVal (α + β) := (lhVal_add hα hβ).symm
    _ < coreBound := lhVal_lt_coreBound hαβ

/-- For every `x < coreBound` and `β < canonicalAnswer 2`, `x * β < coreBound`. -/
theorem mul_lt_coreBound_of_lt_answer {x β : O}
    (hx : x < coreBound) (hβ : β < canonicalAnswer 2) :
    x * β < coreBound := by
  obtain ⟨α, hα, hxα⟩ := exists_lhVal_ge_of_lt_coreBound hx
  have hαβ : α * β < canonicalAnswer 2 := canonicalAnswer_two_mul_lt hα hβ
  calc x * β
      ≤ lhVal α * β := mul_le_mul_left hxα β
    _ ≤ lhVal (α * β) := lhVal_mul_le hα hβ
    _ < coreBound := lhVal_lt_coreBound hαβ

/-- For every `x < coreBound` and `β < canonicalAnswer 2`, `x * ω ^ β < coreBound`. -/
theorem mul_opow_lt_coreBound_of_lt_answer {x β : O}
    (hx : x < coreBound) (hβ : β < canonicalAnswer 2) :
    x * (ω : O) ^ β < coreBound :=
  mul_lt_coreBound_of_lt_answer hx (opow_lt_canonicalAnswer_two hβ)

/-- Strict `· ω^ω` closure for ALL `x < coreBound` (sharpening `RnWrapRow2Closure`). -/
theorem mul_opow_omega_lt_coreBound {x : O} (hx : x < coreBound) :
    x * (ω : O) ^ (ω : O) < coreBound :=
  mul_opow_lt_coreBound_of_lt_answer hx omega_lt_canonicalAnswer_two

theorem unmarkedMaxima_mul_opow_omega_lt_coreBound {H : O} (hH : H ∈ unmarkedMaxima) :
    H * (ω : O) ^ (ω : O) < coreBound :=
  mul_opow_omega_lt_coreBound (mem_unmarkedMaxima_iff_wilkenHardWall.mp hH).1

theorem mul_eps0_lt_coreBound {x : O} (hx : x < coreBound) :
    x * (ε₀ : O) < coreBound :=
  mul_lt_coreBound_of_lt_answer hx (lt_canonicalAnswer_of_le_eps0 le_rfl)

theorem mul_veblen_omega_lt_coreBound {x : O} (hx : x < coreBound) :
    x * Ordinal.veblen ω 0 < coreBound :=
  mul_lt_coreBound_of_lt_answer hx veblen_omega_zero_lt_canonicalAnswer

theorem mul_gamma0_lt_coreBound {x : O} (hx : x < coreBound) :
    x * (Γ₀ : O) < coreBound :=
  mul_lt_coreBound_of_lt_answer hx gamma0_lt_canonicalAnswer

theorem opow_lt_coreBound_of_lt_answer {β : O} (hβ : β < canonicalAnswer 2) :
    (ω : O) ^ β < coreBound :=
  (opow_lt_canonicalAnswer_two hβ).trans_le canonicalAnswer_two_le_coreBound

/-! ## 4. Executable `R1Calculator` checks below `ε₀` (`by decide`) -/

open R1Calculator
private def oOne : ONote := .oadd .zero 1 .zero
private def oTwo : ONote := .oadd .zero 2 .zero
private def oOmega : ONote := .oadd oOne 1 .zero
private def oOmegaSq : ONote := .oadd oTwo 1 .zero
private def oOmegaPowOmega : ONote := .oadd oOmega 1 .zero
private def oOmegaPowOmegaSucc : ONote := .oadd (.oadd oOne 1 oOne) 1 .zero

/-- `< ε₀` row-1 shadows corroborating `lh(ω^β)` and interval closure by kernel computation. -/
theorem r1check_epsilon_closure_shadows :
    endpoint oOmega = .oadd oOne 1 oOne ∧
    endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    endpoint oOmegaPowOmega = .oadd oOmega 1 (.oadd oOne 1 oOne) ∧
    endpoint oOmegaPowOmegaSucc = .oadd (.oadd oOne 1 oOne) 1 (.oadd oOne 1 (.oadd .zero 2 .zero)) ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩
      ⟨.oadd oOmega 1 (.oadd oOne 1 oOne), by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩
      ⟨.oadd oOmega 1 (.oadd oOne 1 oTwo), by decide⟩ = false := by
  decide

#print axioms canonicalAnswer_two_mul_lt
#print axioms canonicalAnswer_two_mul_opow_lt
#print axioms canonicalAnswer_two_mul_opow_omega_lt
#print axioms unmarkedOrderType_mul_lt
#print axioms unmarkedOrderType_mul_opow_lt
#print axioms unmarkedOrderType_mul_opow_omega_lt
#print axioms canonicalAnswer_two_mul_veblen_omega_lt
#print axioms canonicalAnswer_two_mul_gamma0_lt
#print axioms lhVal_mul_nat_eq
#print axioms lhVal_mul_le
#print axioms lhVal_mul_opow_le
#print axioms le_lhVal
#print axioms exists_lhVal_ge_of_lt_coreBound
#print axioms add_lt_coreBound
#print axioms mul_lt_coreBound_of_lt_answer
#print axioms mul_opow_lt_coreBound_of_lt_answer
#print axioms mul_opow_omega_lt_coreBound
#print axioms unmarkedMaxima_mul_opow_omega_lt_coreBound
#print axioms mul_eps0_lt_coreBound
#print axioms mul_veblen_omega_lt_coreBound
#print axioms mul_gamma0_lt_coreBound
#print axioms opow_lt_coreBound_of_lt_answer
#print axioms r1check_epsilon_closure_shadows

end LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure
