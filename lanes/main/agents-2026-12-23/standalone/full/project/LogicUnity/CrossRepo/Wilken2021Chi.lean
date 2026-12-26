-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021Chi; 48 of 753 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1111, which presents the file).
import LogicUnity.CrossRepo.Wilken2021Log

/-! # Wilken2021Chi

12 of the 81 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`chi`, `chi_Omega0`, `limPart`, `split_lim_nat`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-- `end(x)`, the last summand of the additive normal form of `x` (W4's `(lastSplit x).2`). -/
noncomputable def tEnd (x : Ordinal.{0}) : Ordinal.{0} := (lastSplit x).2

/-- `x = ϑᵢ(ξ)` with `ξ` in the domain `θᵢ₊₁` of `ϑᵢ`. -/
def IsThetaVal (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : Prop :=
  ∃ p : ℕ × Ordinal.{0}, p.2 < thetaLimSup Ω (p.1 + 1) ∧ thetaLim Ω p.1 p.2 = x

/-- The (unique, Lemma 2.26) level and argument `(i, ξ)` of `x = ϑᵢ(ξ)`; junk `(0, 0)`. -/
noncomputable def thArg (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : ℕ × Ordinal.{0} := by
  classical
  exact if h : IsThetaVal Ω x then Classical.choose h else (0, 0)

/-- `η = sup_{σ<η} ϑᵢ(Δ + σ)` at level `i`, in the `∀`-form W4 uses at level `0`
(`η ≤ sup` always holds on the domain, `le_supBelow`). -/
def IsSupPtAt (Ω : ℕ → Ordinal.{0}) (i : ℕ) (Δ η : Ordinal.{0}) : Prop :=
  ∀ σ < η, thetaLim Ω i (Δ + σ) ≤ η

/-- The first branch of the ϑ-clause of Def 3.3 for `ϑᵢ(ξ)`, `ξ = Δ + η`. -/
def ChiDown (Ω : ℕ → Ordinal.{0}) (i : ℕ) (ξ : Ordinal.{0}) : Prop :=
  IsSupPtAt Ω i (lvl Ω i ξ) (ξ % Ω (i + 1)) ∨ logend (ξ % Ω (i + 1)) = 0

/-- One step of the recursion of Definition 3.3. -/
noncomputable def chiStep (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if x ≤ Ω 0 then x
    else if IsPrincipal (· + ·) x then
      (if ChiDown Ω (thArg Ω x).1 (thArg Ω x).2 then lvl Ω (thArg Ω x).1 (thArg Ω x).2
        else (thArg Ω x).2)
    else tEnd x

/-- The walk from `x` reaches `τ`. -/
def ChiHits (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : Prop :=
  ∃ n : ℕ, (chiStep Ω)^[n] x = Ω 0

/-- **Definition 3.3** (= 3.1 of [17]): the indicator function `χτ`. -/
noncomputable def chi (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : ℕ := by
  classical
  exact if ChiHits Ω x then 1 else 0

theorem chi_eq_one_iff {x : Ordinal.{0}} : chi Ω x = 1 ↔ ChiHits Ω x := by
  unfold chi
  by_cases h : ChiHits Ω x
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun h' => absurd h' zero_ne_one, fun h' => absurd h' h⟩

/-- **Def 3.3, second clause**: `χτ(τ) = 1`. -/
theorem chi_Omega0 : chi Ω (Ω 0) = 1 := chi_eq_one_iff.2 ⟨0, rfl⟩

/-- The limit part `λ` of `x = λ + k` (`λ ∈ Lim₀`, `k < ω`). -/
noncomputable def limPart (x : Ordinal.{0}) : Ordinal.{0} := ω * (x / ω)

theorem split_lim_nat {lam : Ordinal.{0}} (k : ℕ) (hl : ω ∣ lam) :
    limPart (lam + k) = lam ∧ (lam + k) % ω = k := by
  obtain ⟨q, rfl⟩ := hl
  have hk : (k : Ordinal.{0}) < ω := natCast_lt_omega0 k
  constructor
  · unfold limPart
    rw [mul_add_div q omega0_ne_zero, div_eq_zero_of_lt hk, add_zero]
  · rw [mul_add_mod_self, mod_eq_of_lt hk]

end LogicUnity.CrossRepo.Wilken2021
