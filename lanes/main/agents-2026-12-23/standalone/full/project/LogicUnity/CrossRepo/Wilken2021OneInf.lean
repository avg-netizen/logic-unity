-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021OneInf; 53 of 121 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1104, which presents the file).
import LogicUnity.CrossRepo.Wilken2021Theta

/-! # Wilken2021OneInf

9 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`bigTheta`, `thetaSup`, `oneInf`, `bigTheta_of_lt`, `bigTheta_top`, `iterate_collapse`, `bigTheta_collapse`,
`thetaSup_lt`, `oneInf_lt`.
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

end LogicUnity.CrossRepo.Wilken2021
