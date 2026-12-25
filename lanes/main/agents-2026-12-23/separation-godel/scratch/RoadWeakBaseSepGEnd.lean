import LogicUnity.CrossRepo.RoadWeakBaseSepGMain

/-!
# WEAK BASE, the separation from one statement about the reduction

`Con`: in every model of RCA₀, if no sequence in N descends, then no derivation of PAT with the rule TI along N₀ has the empty end sequent.
* **`sep_con`**: from `Con` alone: ACA₀ does not derive the implication from any of `gfSent`, `ndSent`, `codSent` to any of `swSent`, `foSent`, `covcSent`, `ntSent`. Here no theorem is quoted; the hypothesis of `sep_of` is replaced by `Con`.
-/

namespace LogicUnity.CrossRepo.WeakBase.SepG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0

/-- **What the reduction has to give.** -/
def Con : Prop := ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NxE.NFW (f.val n)) ∧ ∀ n, NxE.nLt (f.val (n + 1)) (f.val n)) → ¬ ∃ d : 𝔐.N, Sep.Der d ∧ Sep.need d = 0
/-- **The twelve implications are not derivable in ACA₀, from `Con`.** -/
theorem sep_con (h : Con) {φ ψ : Sentence} (hφ : φ = Uni.gfSent ∨ φ = Uni.ndSent ∨ φ = Uni.codSent) (hψ : ψ = Uni.swSent ∨ ψ = Uni.foSent ∨ ψ = Uni.covcSent ∨ ψ = Uni.ntSent) : ¬ Prv ACA (φ ⟹ ψ) :=
  Uni.sep_of (sep_red h) hφ hψ
end LogicUnity.CrossRepo.WeakBase.SepG
#print axioms LogicUnity.CrossRepo.WeakBase.SepG.sep_con
