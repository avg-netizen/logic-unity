import LogicUnity.CrossRepo.RoadWeakBaseSepGEnd
import LogicUnity.CrossRepo.RoadWeakBaseSepRed

/-!
# WEAK BASE, the separation without a hypothesis

N: the nested Cantor normal forms over the canonical codes and one point K above them. N₀: those below K.
* `con_all`: in every model of RCA₀, if no sequence in N descends, then no derivation of PAT with the rule of transfinite induction along N₀ has the empty end sequent (`RoadWeakBaseSepRed`).
* **`next_not`**: ACA₀ with "N₀ is a well-order" does not derive "N is a well-order".
* **`sep_all`**: ACA₀ does not derive the implication from any of `gfSent`, `ndSent`, `codSent` to any of `swSent`, `foSent`, `covcSent`, `ntSent`. **`sep_rca`**: nor does RCA₀.

These are the theorems of `RoadWeakBaseNextEpsSen` without their hypothesis; no theorem is quoted. "Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms. Nothing is said about theories stronger than ACA₀ with the well-order of N₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.Sep
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 LogicUnity.CrossRepo.WeakBase.Uni

/-- **No descent in N gives the consistency of the system with TI along N₀**, in every model of RCA₀. -/
theorem con_all : SepG.Con := fun _ _ w => con_of_next w
/-- **ACA₀ with the well-order of N₀ does not derive the well-order of N.** -/
theorem next_not : ¬ Prv (ACA ∪ {nzerWOSent}) nextWOSent := SepG.sep_red con_all
/-- **The twelve implications are not derivable in ACA₀.** -/
theorem sep_all {φ ψ : Sentence} (hφ : φ = gfSent ∨ φ = ndSent ∨ φ = codSent) (hψ : ψ = swSent ∨ ψ = foSent ∨ ψ = covcSent ∨ ψ = ntSent) : ¬ Prv ACA (φ ⟹ ψ) := sep_of next_not hφ hψ
/-- The same for RCA₀. -/
theorem sep_rca {φ ψ : Sentence} (hφ : φ = gfSent ∨ φ = ndSent ∨ φ = codSent) (hψ : ψ = swSent ∨ ψ = foSent ∨ ψ = covcSent ∨ ψ = ntSent) : ¬ Prv RCA (φ ⟹ ψ) := sep_of_rca next_not hφ hψ
end LogicUnity.CrossRepo.WeakBase.Sep
#print axioms LogicUnity.CrossRepo.WeakBase.Sep.next_not
#print axioms LogicUnity.CrossRepo.WeakBase.Sep.sep_all
