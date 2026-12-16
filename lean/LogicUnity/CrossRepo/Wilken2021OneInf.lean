import LogicUnity.CrossRepo.Wilken2021Theta

/-!
# Wilken 2021, Definitions 2.12 / 2.17 and Convention 2.20: `θⁿₘ`, `θ₀ = τ^∞`

Definition 2.12 (= 3.13 of [55]): for `n > 0`,

* `Θⁿₙ₋₁(k) := (ϑⁿₙ₋₁)^k(0)` (the `k`-fold iterate),
* `Θⁿₘ(k) := ϑⁿₘ(Θⁿₘ₊₁(k))` descending from `m = n - 2` to `m = 0`,
* `θⁿₘ := sup_{k<ω} Θⁿₘ(k)`.

Definition 2.17 sets `θₘ := sup_{n>m} θⁿₘ`, and Convention 2.20 identifies
`τ^∞ = Tτ ∩ Ω₁ = θ₀`; for `τ = 1` this is `1^∞ = υ₁`, the order type of `Core(R₂)`
(Wilken 2021 Theorem 4.2 / Theorem 1.8).  Here `oneInf Ω := sup_{n} θⁿ⁺¹₀`.

Proved (from `Ladder Ω` only):
* `bigTheta_collapse` — every chain value is collapsed, `Θⁿⱼ(k) < Ωⱼ₊₁`, and lies in
  every hull `Cⁿₘ(α, β)` with `m < j` (the chain is built from `0` by higher `ϑ`'s);
* `thetaSup_lt` — `θⁿ₀ < Ω₁` (in fact `θⁿⱼ < Ωⱼ₊₁` for `j < n`);
* `oneInf_lt` — `θ₀ < Ω₁`;
* `Omega_zero_lt_oneInf` — `Ω₀ < θ₀`.

**Note on the target ordinal.** In Wilken's governing definitions `ϑ₀` is only
defined on `θ₁ = sup(T ∩ Ω₂) < Ω₂` (Def. 2.17), so `ϑ₀(Ω_ω)` is *not* a term of
the system; `1^∞` is the supremum `θ₀ = sup_n ϑ₀(ϑ₁(⋯ϑₙ(0)⋯))` (Theorem 2.18).
Its agreement with Buchholz's `ψ₀(Ω_ω)` is a literature fact, not used here.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable (Ω : ℕ → Ordinal.{0})

/-- `Θⁿⱼ(k)` of Definition 2.12 (junk for `j ≥ n`). -/
noncomputable def bigTheta (n k j : ℕ) : Ordinal.{0} :=
  if _h : j + 1 < n then theta Ω n j (bigTheta n k (j + 1)) else (theta Ω n j)^[k] 0
termination_by n - j
decreasing_by omega

/-- `θⁿⱼ := sup_k Θⁿⱼ(k)`. -/
noncomputable def thetaSup (n j : ℕ) : Ordinal.{0} := ⨆ k, bigTheta Ω n k j

/-- `θ₀ = sup_{n>0} θⁿ₀`, i.e. `τ^∞` (Def. 2.17, Conv. 2.20); `1^∞` for `τ = 1`. -/
noncomputable def oneInf : Ordinal.{0} := ⨆ n, thetaSup Ω (n + 1) 0

variable {Ω}

theorem bigTheta_of_lt {n k j : ℕ} (h : j + 1 < n) :
    bigTheta Ω n k j = theta Ω n j (bigTheta Ω n k (j + 1)) := by
  rw [bigTheta]; simp [h]

theorem bigTheta_top {n k j : ℕ} (h : ¬ j + 1 < n) :
    bigTheta Ω n k j = (theta Ω n j)^[k] 0 := by
  rw [bigTheta]; simp [h]

variable (L : Ladder Ω)
include L

/-- The top-level iterates `(ϑⁿⱼ)^i(0)` are collapsed and lie in all lower hulls. -/
theorem iterate_collapse {n j : ℕ} (hj : j < n) (i : ℕ) :
    (theta Ω n j)^[i] 0 < Ω (j + 1) ∧
      ∀ m < j, ∀ α β, C Ω n m α β ((theta Ω n j)^[i] 0) := by
  induction i with
  | zero => exact ⟨L.pos _, fun m _ α β => Hull.zero_mem L⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨theta_lt_of_lt hj L ih.1, fun m hm α β => ?_⟩
    exact Hull.high hm hj (ih.1.trans (L.lt_succ _)) (ih.2 m hm α β)

/-- Every `Θⁿⱼ(k)` (`j < n`) is collapsed below `Ωⱼ₊₁` and lies in every `Cⁿₘ(α, β)`
with `m < j`. -/
theorem bigTheta_collapse {n j : ℕ} (hj : j < n) (k : ℕ) :
    bigTheta Ω n k j < Ω (j + 1) ∧ ∀ m < j, ∀ α β, C Ω n m α β (bigTheta Ω n k j) := by
  suffices H : ∀ d j, j + 1 + d = n →
      bigTheta Ω n k j < Ω (j + 1) ∧ ∀ m < j, ∀ α β, C Ω n m α β (bigTheta Ω n k j) by
    exact H (n - (j + 1)) j (by omega)
  intro d
  induction d with
  | zero =>
    intro j hjd
    rw [bigTheta_top (by omega)]
    exact iterate_collapse L (by omega) k
  | succ d ih =>
    intro j hjd
    have hlt : j + 1 < n := by omega
    obtain ⟨hy, hmem⟩ := ih (j + 1) (by omega)
    rw [bigTheta_of_lt hlt]
    refine ⟨theta_lt_of_mem (by omega) L (L.pos _)
      (hmem j (Nat.lt_succ_self j) _ 0), fun m hm α β => ?_⟩
    exact Hull.high hm (by omega) hy (hmem m (by omega) α β)

/-- `θⁿⱼ < Ωⱼ₊₁` for `j < n`; in particular `θⁿ₀ < Ω₁` (Theorem 2.13's segment is
countable when `Ω₁ = ω₁`). -/
theorem thetaSup_lt {n j : ℕ} (hj : j < n) : thetaSup Ω n j < Ω (j + 1) :=
  L.iSup_nat_lt fun k => (bigTheta_collapse L hj k).1

/-- `θ₀ = τ^∞ < Ω₁`. -/
theorem oneInf_lt : oneInf Ω < Ω 1 :=
  L.iSup_nat_lt fun n => thetaSup_lt L (Nat.succ_pos n)

/-- `Ω₀ < θ₀`: already `Θ¹₀(2) = ϑ¹₀(ϑ¹₀(0)) = ϑ¹₀(Ω₀) > Ω₀`. -/
theorem Omega_zero_lt_oneInf : Ω 0 < oneInf Ω := by
  have h2 : bigTheta Ω 1 2 0 = theta Ω 1 0 (theta Ω 1 0 0) := by
    rw [bigTheta_top (by omega)]; rfl
  have hz : theta Ω 1 0 0 = Ω 0 := theta_zero (Nat.zero_lt_one) L
  have hlt : Ω 0 < bigTheta Ω 1 2 0 := by
    rw [h2, hz]
    exact lt_theta Nat.zero_lt_one L (L.lt_succ 0)
  refine hlt.trans_le ((Ordinal.le_iSup (fun k => bigTheta Ω 1 k 0) 2).trans ?_)
  exact Ordinal.le_iSup (fun n => thetaSup Ω (n + 1) 0) 0

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.bigTheta_of_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.bigTheta_top
#print axioms LogicUnity.CrossRepo.Wilken2021.iterate_collapse
#print axioms LogicUnity.CrossRepo.Wilken2021.bigTheta_collapse
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaSup_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.oneInf_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.Omega_zero_lt_oneInf
