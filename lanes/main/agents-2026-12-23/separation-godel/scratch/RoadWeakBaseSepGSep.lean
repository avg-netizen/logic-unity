import LogicUnity.CrossRepo.RoadWeakBaseSepGEnd
import LogicUnity.CrossRepo.RoadWeakBaseSepRed
import LogicUnity.CrossRepo.RoadWeakBaseSocTree

/-!
# WEAK BASE: covering, and Kruskal's theorem with one more symbol, do not follow in ACA₀ from the well-order of the canonical codes

* **`next_not`**: ACA₀ with "N₀ is a well-order" does not derive "N is a well-order". N₀: nested Cantor normal forms over one ε-number for each canonical code. N: the same with one more ε-number above these.
* **`sep`**, `sep_rca`: ACA₀ derives none of the twelve implications from `gfSent` (Kruskal's theorem for the terms over c, g, f), `ndSent`, `codSent` (no sequence of canonical codes descends; they are a well-order) to `swSent`, `foSent` (the terms over c, g, h, f, with and without exchange of the two places of h), `covcSent` (covering for canonical codes), `ntSent`. `sep_kt`: nor to `ktSent`, KT(Σ).

No hypothesis is left, and no theorem is quoted. The steps: `Uni.next_of_arrow`; `cons_tl` (what ACA₀ with "N₀ is a well-order" derives without set variables, Peano arithmetic with transfinite induction along N₀ derives); `Sep.con_of_next` (if no sequence in N descends, then that system, on codes, is consistent, in every model of RCA₀); `tlx_con` (Gödel's second theorem for it).

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.SepG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0

/-- What the reduction gives. -/
theorem con : Con := fun _ _ w => Sep.con_of_next w
/-- **ACA₀ with "N₀ is a well-order" does not derive "N is a well-order".** -/
theorem next_not : ¬ Prv (ACA ∪ {Uni.nzerWOSent}) Uni.nextWOSent := sep_red con
/-- **The separation: ACA₀ derives none of these twelve implications.** -/
theorem sep {φ ψ : Sentence} (hφ : φ = Uni.gfSent ∨ φ = Uni.ndSent ∨ φ = Uni.codSent) (hψ : ψ = Uni.swSent ∨ ψ = Uni.foSent ∨ ψ = Uni.covcSent ∨ ψ = Uni.ntSent) : ¬ Prv ACA (φ ⟹ ψ) :=
  sep_con con hφ hψ
/-- The same for RCA₀. -/
theorem sep_rca {φ ψ : Sentence} (hφ : φ = Uni.gfSent ∨ φ = Uni.ndSent ∨ φ = Uni.codSent) (hψ : ψ = Uni.swSent ∨ ψ = Uni.foSent ∨ ψ = Uni.covcSent ∨ ψ = Uni.ntSent) : ¬ Prv RCA (φ ⟹ ψ) :=
  Uni.sep_of_rca next_not hφ hψ
/-- **Nor does ACA₀ derive KT(Σ) from the well-order of the canonical codes.** -/
theorem sep_kt {φ : Sentence} (hφ : φ = Uni.gfSent ∨ φ = Uni.ndSent ∨ φ = Uni.codSent) : ¬ Prv ACA (φ ⟹ Uni.ktSent) := fun h =>
  sep hφ (.inr (.inr (.inl rfl))) (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mpr fun p =>
    sat_imp.mp (Uni.kt_covc_prv.sound 𝔐 (rca_iff.mpr (aca_iff.mp M).1)) (sat_imp.mp (h.sound 𝔐 M) p))
/-- **The order of these statements over ACA₀**: covering gives the well-order of the canonical codes, and the well-order does not give covering. -/
theorem covc_above : Prv RCA (Uni.covcSent ⟹ Uni.ndSent) ∧ ¬ Prv ACA (Uni.ndSent ⟹ Uni.covcSent) :=
  ⟨rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun w =>
    have m := rca_iff.mpr (inferInstance : RCA0 𝔐)
    sat_imp.mp (Uni.nzer_nd_prv.sound 𝔐 m) (sat_imp.mp (Uni.next_nzer_prv.sound 𝔐 m) (sat_imp.mp (Uni.covc_next_prv.sound 𝔐 m) w)), sep (.inr (.inl rfl)) (.inr (.inr (.inl rfl)))⟩
end LogicUnity.CrossRepo.WeakBase.SepG
#print axioms LogicUnity.CrossRepo.WeakBase.SepG.next_not
#print axioms LogicUnity.CrossRepo.WeakBase.SepG.sep
#print axioms LogicUnity.CrossRepo.WeakBase.SepG.sep_kt
#print axioms LogicUnity.CrossRepo.WeakBase.SepG.covc_above
