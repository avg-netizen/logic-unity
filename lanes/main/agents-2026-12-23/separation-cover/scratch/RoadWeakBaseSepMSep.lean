import RoadWeakBaseSepMGMain
import RoadWeakBaseSepMRed
import LogicUnity.CrossRepo.RoadWeakBaseSocTree

/-!
# WEAK BASE: the covering of the canonical codes does not follow in ACA₀ from Kruskal's theorem for the terms over c, g, h, f

* **`mnext_not`**: ACA₀ with "N₀(M) is a well-order" does not derive "N(M) is a well-order". N₀(M): nested Cantor normal forms over one ε-number for each expression of the system M. N(M): the same with one more ε-number above these.
* **`msep`**, `msep_rca`: ACA₀ derives neither `covcSent` (covering for canonical codes) nor `ntSent` from any of `foSent`, `swSent` (Kruskal's theorem for the terms over c, g, h, f, without and with exchange of the two places of h), `moSent` (no sequence in M descends). `msep_kt`: nor `ktSent`, KT(Σ).

No hypothesis is left, and no theorem is quoted. The steps are those of `RoadWeakBaseSepGSep`, with M in place of the canonical codes.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.MSepG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0

/-- **ACA₀ with "N₀(M) is a well-order" does not derive "N(M) is a well-order".** -/
theorem mnext_not : ¬ Prv (ACA ∪ {Uni.mnzerWOSent}) Uni.mnextWOSent := sep_red fun _ _ w => MSep.con_of_next w
/-- **The second separation: ACA₀ derives none of these six implications.** -/
theorem msep {φ ψ : Sentence} (hφ : φ = Uni.foSent ∨ φ = Uni.swSent ∨ φ = Uni.moSent) (hψ : ψ = Uni.covcSent ∨ ψ = Uni.ntSent) : ¬ Prv ACA (φ ⟹ ψ) := Uni.msep_of mnext_not hφ hψ
/-- The same for RCA₀. -/
theorem msep_rca {φ ψ : Sentence} (hφ : φ = Uni.foSent ∨ φ = Uni.swSent ∨ φ = Uni.moSent) (hψ : ψ = Uni.covcSent ∨ ψ = Uni.ntSent) : ¬ Prv RCA (φ ⟹ ψ) := Uni.msep_of_rca mnext_not hφ hψ
/-- **Nor does ACA₀ derive KT(Σ) from these.** -/
theorem msep_kt {φ : Sentence} (hφ : φ = Uni.foSent ∨ φ = Uni.swSent ∨ φ = Uni.moSent) : ¬ Prv ACA (φ ⟹ Uni.ktSent) := fun h =>
  msep hφ (.inl rfl) (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mpr fun p =>
    sat_imp.mp (Uni.kt_covc_prv.sound 𝔐 (rca_iff.mpr (aca_iff.mp M).1)) (sat_imp.mp (h.sound 𝔐 M) p))
end LogicUnity.CrossRepo.WeakBase.MSepG
#print axioms LogicUnity.CrossRepo.WeakBase.MSepG.mnext_not
#print axioms LogicUnity.CrossRepo.WeakBase.MSepG.msep
#print axioms LogicUnity.CrossRepo.WeakBase.MSepG.msep_kt
