-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021FineLoc; 47 of 1138 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1110, which presents the file).
import LogicUnity.CrossRepo.Wilken2021Localization

/-! # Wilken2021FineLoc

8 of the 94 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`dvd_add_le`, `thetaLim_zero`, `IsLastSplit`, `lastSplit`, `summand_add_of_dvd`, `argD`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-- `Δ + a ≤ Γ` for multiples `Δ < Γ` of `a`. -/
theorem dvd_add_le {a Δ Γ : Ordinal.{0}} (hΔ : a ∣ Δ) (hΓ : a ∣ Γ) (h : Δ < Γ) : Δ + a ≤ Γ := by
  obtain ⟨p, rfl⟩ := hΔ
  obtain ⟨q, rfl⟩ := hΓ
  have hpq : p < q := by
    by_contra hqp
    exact absurd h (not_lt.2 (mul_le_mul_right (not_lt.1 hqp) a))
  rw [← mul_add_one]
  exact mul_le_mul_right (Order.add_one_le_of_lt hpq) a

section Level0

variable (L : Ladder Ω)

include L

theorem thetaLim_zero (m : ℕ) : thetaLim Ω m 0 = Ω m := by
  unfold thetaLim
  exact theta_zero (by unfold limIndex; omega) L

end Level0

/-- `η =NF η' + η₀` with `η₀ = end(η) ∈ P`: `η₀` is additively principal, nonzero, and divides
`η'` (i.e. `η' = 0` or every summand of `η'` is `≥ η₀`). -/
def IsLastSplit (η' η₀ η : Ordinal.{0}) : Prop :=
  η = η' + η₀ ∧ IsPrincipal (· + ·) η₀ ∧ η₀ ≠ 0 ∧ η₀ ∣ η'

/-- The NF split of `η` (junk `(0, 0)` for `η = 0`). -/
noncomputable def lastSplit (η : Ordinal.{0}) : Ordinal.{0} × Ordinal.{0} := by
  classical
  exact if h : ∃ p : Ordinal.{0} × Ordinal.{0}, IsLastSplit p.1 p.2 η then Classical.choose h
    else (0, 0)

/-- `ω^e` is still a summand after appending `b < ω^(e+1)`. -/
theorem summand_add_left {e a b : Ordinal.{0}} (h : Summand e a) (hb : b < ω ^ (e + 1)) :
    Summand e (a + b) := by
  unfold Summand at h ⊢
  have hD : ω ^ (e + 1) ≠ 0 := opow_ne_zero _ omega0_ne_zero
  have hr : a % ω ^ (e + 1) < ω ^ (e + 1) := mod_lt _ hD
  have key : (a + b) % ω ^ (e + 1) = a % ω ^ (e + 1) + b := by
    conv_lhs => rw [← div_add_mod a (ω ^ (e + 1)), add_assoc]
    rw [mul_add_mod_self, mod_eq_of_lt (isPrincipal_add_omega0_opow _ hr hb)]
  rw [key]; exact h.trans le_self_add

/-- A principal `p ∣ x` lies below `ω^(e+1)` for every summand `ω^e` of `x`. -/
theorem lt_of_dvd_summand {e x p : Ordinal.{0}} (hP : IsPrincipal (· + ·) p) (h0 : p ≠ 0)
    (hd : p ∣ x) (h : Summand e x) : p < ω ^ (e + 1) := by
  obtain ⟨f, hf⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hP).resolve_left h0
  have hf' : ω ^ f = p := hf
  by_contra hge
  have hle : e + 1 ≤ f := (opow_le_opow_iff_right one_lt_omega0).1 (hf'.symm ▸ not_lt.1 hge)
  have hdvd : ω ^ (e + 1) ∣ x := (opow_dvd_opow ω hle).trans (hf' ▸ hd)
  unfold Summand at h
  rw [dvd_iff_mod_eq_zero.1 hdvd] at h
  exact absurd h (not_le.2 (opow_pos _ omega0_pos))

theorem summand_add_of_dvd {e x p : Ordinal.{0}} (hP : IsPrincipal (· + ·) p) (h0 : p ≠ 0)
    (hd : p ∣ x) (h : Summand e x) : Summand e (x + p) :=
  summand_add_left h (lt_of_dvd_summand hP h0 hd h)

/-- `Δ` of `α = ϑτ(Δ + η)`. -/
noncomputable def argD (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} := lvl Ω 0 (arg0 Ω α)

end LogicUnity.CrossRepo.Wilken2021
