import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndFin
import LogicUnity.CrossRepo.RoadWeakBaseSepKEnd

/-!
# WEAK BASE, separations above the covering of the canonical codes, without a hypothesis

* **`full_covc'`**: ACA₀ with induction for all formulas derives none of the implications from `covcSent`, the covering of the canonical codes, to `mgSent`, `ntSent`, `covSent` (the covering of all recognized tapes), `fuSent`, `ktSent`. This is `full_covc` of `RoadWeakBaseSepKEnd` with its hypothesis proved (`Uni.ml_covc`).

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepKG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

/-- **ACA₀ with induction for all formulas derives none of these five implications from the covering of the canonical codes.** -/
theorem full_covc' {ψ : Sentence} (hψ : ψ = Uni.mgSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.covSent ∨ ψ = Uni.fuSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.covcSent ⟹ ψ) :=
  full_covc Uni.ml_covc hψ
end LogicUnity.CrossRepo.WeakBase.Gts.SepKG
