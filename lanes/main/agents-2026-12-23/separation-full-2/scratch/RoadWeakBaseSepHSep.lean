import RoadWeakBaseSepHEnd
import LogicUnity.CrossRepo.RoadWeakBaseCovLowMap

/-!
# WEAK BASE: the second separation for ACA₀ with induction for all formulas

* **`full`**: ACA₀ with induction for all formulas derives none of the implications from `moSent`, `foSent`, `swSent` to `covcSent`, `ntSent`, `ktSent`. No hypothesis is left: `Gts.SepHG.full_of` with `Uni.covc_ml` (RCA₀ derives `covcSent` ⟹ `mlSent`).
* `tmo_covc`: ACA₀ with induction for all formulas and transfinite induction along the system M for all formulas derives none of the last three.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepHG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

/-- **ACA₀ with induction for all formulas derives none of these nine implications.** -/
theorem full {φ ψ : Sentence} (hφ : φ = Uni.moSent ∨ φ = Uni.foSent ∨ φ = Uni.swSent) (hψ : ψ = Uni.covcSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (φ ⟹ ψ) :=
  full_of Uni.covc_ml hφ hψ
/-- **Transfinite induction along M for all formulas gives neither the covering of the canonical codes** nor Kruskal's theorem for the terms or trees behind them. -/
theorem tmo_covc : ¬ Prv TMo Uni.covcSent ∧ ¬ Prv TMo Uni.ntSent ∧ ¬ Prv TMo Uni.ktSent := by
  have c : ¬ Prv TMo Uni.covcSent := fun p => tmo_ml.2 (tmo_mp Uni.covc_ml p)
  exact ⟨c, fun p => c (tmo_mp Uni.nt_covc_prv p), fun p => c (tmo_mp Uni.kt_covc_prv p)⟩
end LogicUnity.CrossRepo.WeakBase.Gts.SepHG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepHG.full
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepHG.tmo_covc
