import LogicUnity.CrossRepo.Wilken2021OneInf
import LogicUnity.CrossRepo.RnBeyondCore
import LogicUnity.CrossRepo.RnUnmarkedCore313

/-!
# Wilken 2021 ↔ pure `R₂`: the standard ladder `τ = 1` and the first band `[Ω₀, Ω₁)`

Instantiates the clean-room collapsing system at Wilken's base setting `τ = 1`:
`Ω₀ = 1`, `Ωₖ₊₁ = ω_{k+1}` (Wilken 2021 §2.1: `Ω₁` the least uncountable regular,
`Ωᵢ₊₁` the regular successor of `Ωᵢ`), and connects it to the pure-`R₂` core bound
`coreBound` (= order type of `Core(R₂)`, Wilken's `υ₁ = 1^∞`).

Lean-checked:
* `stdLadder` — the hypotheses of §2.1 hold for `stdΩ` (ZFC, no extra axioms);
* `std_theta_zero`, `std_theta_one` — `ϑⁿ₀(0) = 1` and `ϑⁿ₀(1) = ω`, Wilken's first
  examples after Lemma 1.2, computed from the hull definition;
* `std_oneInf_lt_omega_one`, `one_lt_std_oneInf` — `1 < 1^∞ = θ₀ < ω₁`;
* `coreBound_lt_std_Omega_one` — `coreBound < Ω₁`;
* `std_theta_one_le_coreBound` — `ϑⁿ₀(1) = ω ≤ coreBound`;
* `first_band` — the packaged bridge statement: `coreBound` and `θ₀` both lie in the
  open band `(Ω₀, Ω₁)` that is the value range of the collapse `ϑ₀`.

Open (the W2 target, Wilken 2021 Theorem 4.2 / Theorem 1.8 for `ι = 1`):
`coreBound = oneInf stdΩ`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set
open Alexander313.Carlson (coreBound coreBound_lt_omega_one)

/-- Wilken's base ladder for `τ = 1`: `Ω₀ = 1`, `Ωₖ₊₁ = ω_{k+1}`. -/
noncomputable def stdΩ : ℕ → Ordinal.{0}
  | 0 => 1
  | k + 1 => ω_ ((k : Ordinal.{0}) + 1)

@[simp] theorem stdΩ_zero : stdΩ 0 = 1 := rfl
@[simp] theorem stdΩ_succ (k : ℕ) : stdΩ (k + 1) = ω_ ((k : Ordinal.{0}) + 1) := rfl

theorem stdΩ_one : stdΩ 1 = ω₁ := by simp

/-- The hypotheses of Wilken 2021 §2.1 hold for `τ = 1`. -/
theorem stdLadder : Ladder stdΩ where
  zero_pos := by simp
  principal_zero := isPrincipal_add_one
  card_ord k := by simp [ord_aleph]
  regular k := by simpa using isRegular_aleph_add_one (k : Ordinal.{0})
  aleph0_lt k := by
    simp only [stdΩ_succ, card_omega]
    rw [← aleph_zero, aleph_lt_aleph]
    exact lt_of_lt_of_le zero_lt_one (by simp)
  card_lt k := by
    cases k with
    | zero =>
      simp only [stdΩ_zero, card_one, stdΩ_succ, Nat.cast_zero, zero_add, card_omega]
      exact one_lt_aleph0.trans aleph0_lt_aleph_one
    | succ k =>
      simp only [stdΩ_succ, card_omega, aleph_lt_aleph]
      push_cast
      exact Order.lt_add_one_iff.2 le_rfl

/-- `ϑⁿ₀(0) = 1` for `τ = 1`. -/
theorem std_theta_zero {n : ℕ} (hn : 0 < n) : theta stdΩ n 0 0 = 1 :=
  theta_zero hn stdLadder

/-- `ϑⁿ₀(1) = ω` for `τ = 1` (Wilken's example `ϑ₀(1) = ω`). -/
theorem std_theta_one {n : ℕ} (hn : 0 < n) : theta stdΩ n 0 1 = ω := by
  rw [theta_one hn stdLadder, stdΩ_zero, one_mul]

/-- `1^∞ = θ₀ < ω₁`. -/
theorem std_oneInf_lt_omega_one : oneInf stdΩ < ω₁ :=
  stdΩ_one ▸ oneInf_lt stdLadder

/-- `1 < 1^∞`. -/
theorem one_lt_std_oneInf : 1 < oneInf stdΩ :=
  stdΩ_zero ▸ Omega_zero_lt_oneInf stdLadder

/-- The pure-`R₂` core bound lies below `Ω₁`. -/
theorem coreBound_lt_std_Omega_one : coreBound < stdΩ 1 :=
  stdΩ_one ▸ coreBound_lt_omega_one

theorem natCast_lt_coreBound (k : ℕ) : (k : Ordinal.{0}) < coreBound := by
  induction k with
  | zero => simpa using RnBeyondCore.coreBound_pos
  | succ k ih => simpa using RnUnmarkedCore313.add_one_lt_coreBound ih

/-- `ϑⁿ₀(1) = ω ≤ coreBound`. -/
theorem std_theta_one_le_coreBound {n : ℕ} (hn : 0 < n) : theta stdΩ n 0 1 ≤ coreBound := by
  rw [std_theta_one hn]
  exact omega0_le.2 fun k => (natCast_lt_coreBound k).le

/-- **First bridge.** `coreBound` (the order type of `Core(R₂)`) and Wilken's
`1^∞ = θ₀` both lie in the open band `(Ω₀, Ω₁) = (1, ω₁)`, the value range of the
collapse `ϑ₀`, and `coreBound` already dominates the collapse value `ϑ₀(1) = ω`. -/
theorem first_band {n : ℕ} (hn : 0 < n) :
    stdΩ 0 < coreBound ∧ coreBound < stdΩ 1 ∧
    stdΩ 0 < oneInf stdΩ ∧ oneInf stdΩ < stdΩ 1 ∧
    theta stdΩ n 0 1 ≤ coreBound := by
  refine ⟨?_, coreBound_lt_std_Omega_one, Omega_zero_lt_oneInf stdLadder,
    oneInf_lt stdLadder, std_theta_one_le_coreBound hn⟩
  simpa using natCast_lt_coreBound 1

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.stdLadder
#print axioms LogicUnity.CrossRepo.Wilken2021.stdΩ_one
#print axioms LogicUnity.CrossRepo.Wilken2021.std_theta_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.std_theta_one
#print axioms LogicUnity.CrossRepo.Wilken2021.std_oneInf_lt_omega_one
#print axioms LogicUnity.CrossRepo.Wilken2021.one_lt_std_oneInf
#print axioms LogicUnity.CrossRepo.Wilken2021.coreBound_lt_std_Omega_one
#print axioms LogicUnity.CrossRepo.Wilken2021.natCast_lt_coreBound
#print axioms LogicUnity.CrossRepo.Wilken2021.std_theta_one_le_coreBound
#print axioms LogicUnity.CrossRepo.Wilken2021.first_band
