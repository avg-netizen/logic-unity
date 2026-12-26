-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021Localization; 12 of 598 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1109, which presents the file).
import LogicUnity.CrossRepo.Wilken2021LimCompare

/-! # Wilken2021Localization

3 of the 48 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`lvl`, `arg0`, `arg0_thetaLim`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-- The fixed point level `Δ` of an argument `ξ = Δ + η` of `ϑₘ` (Convention 2.28). -/
noncomputable def lvl (Ω : ℕ → Ordinal.{0}) (m : ℕ) (ξ : Ordinal.{0}) : Ordinal.{0} :=
  Ω (m + 1) * (ξ / Ω (m + 1))

/-- The (unique, by Lemma 2.26) argument `ξ` of `α = ϑτ(ξ)`. -/
noncomputable def arg0 (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} :=
  sInf {ξ | ξ < thetaLimSup Ω 1 ∧ thetaLim Ω 0 ξ = α}

section Localization

variable (L : Ladder Ω)

include L

theorem arg0_thetaLim {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup Ω 1) :
    arg0 Ω (thetaLim Ω 0 ξ) = ξ := by
  have hne : ({ζ | ζ < thetaLimSup Ω 1 ∧ thetaLim Ω 0 ζ = thetaLim Ω 0 ξ}).Nonempty :=
    ⟨ξ, hξ, rfl⟩
  have hmem := csInf_mem hne
  exact (thetaLim_inj (j := 0) (k := 0) L hmem.1 hξ hmem.2).2

end Localization

end LogicUnity.CrossRepo.Wilken2021
