import LogicUnity.CrossRepo.RoadWeakBaseDrvCmp
import LogicUnity.CrossRepo.RoadWeakBaseSynMain
import LogicUnity.CrossRepo.RoadWeakBaseSynLevel

/-!
# WEAK BASE: derivability in RCA₀

* **`rca_prv`**: a sentence that is true in every `Model` with `RCA0` is derivable from the axioms `RCA`. `rca_prv_tr`: the same for a formula of the readable layer. `aca_prv`, `bs2_prv`: for ACA₀ and RCA₀ + BΣ⁰₂.
* `ent_univ`: truth in all models of T does not depend on the universe of the numbers.
* **`level_prv`, `wo_prv`, `clos_prv`, `min_prv`**: the level of closed sets, for names, and the three equivalences are derivable from `RCA`. `level_parts`: each of the seven parts.
* `wo_prv_aca`, `aca_prv_wo` and so on: the forms with the schemes.

These derivations exist by the completeness theorem `prv_iff`; none is written down. The proof of their existence is a proof in Lean, which uses much more than RCA₀.
-/

universe u v

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

/-! ### General theorems -/

/-- **What is true in every model of RCA₀ is derivable from the axioms of RCA₀.** -/
theorem rca_prv {φ : Sentence} (h : ∀ 𝔐 : Model.{u}, RCA0 𝔐 → Tru 𝔐 φ) : Prv RCA φ := prv_iff.{u}.mpr fun 𝔐 m => h 𝔐 (rca_iff.mp m)
theorem rca_prv_iff {φ : Sentence} : Prv RCA φ ↔ ∀ 𝔐 : Model.{u}, RCA0 𝔐 → Tru 𝔐 φ := ⟨fun h 𝔐 m => h.sound 𝔐 (rca_iff.mpr m), rca_prv⟩
/-- For a formula of the readable layer: its translation is derivable. -/
theorem rca_prv_tr {φ : Fml XTm 0 0} (h : ∀ (𝔐 : Model.{u}) [RCA0 𝔐], Sat φ (nil (α := 𝔐.N)) nil) : Prv RCA (tr φ) := rca_prv fun 𝔐 _ => (tru_tr φ).mpr (h 𝔐)
theorem aca_prv {φ : Sentence} (h : ∀ 𝔐 : Model.{u}, RCA0 𝔐 → SigmaCA 𝔐 → Tru 𝔐 φ) : Prv ACA φ := prv_iff.{u}.mpr fun 𝔐 m => h 𝔐 (aca_iff.mp m).1 (aca_iff.mp m).2
theorem bs2_prv {φ : Sentence} (h : ∀ 𝔐 : Model.{u}, RCA0 𝔐 → BSig2 𝔐 → Tru 𝔐 φ) : Prv BS2 φ := prv_iff.{u}.mpr fun 𝔐 m => h 𝔐 (bs2_iff.mp m).1 (bs2_iff.mp m).2

/-- Truth in all models of T is the same for models in all universes. -/
theorem ent_univ {T : Set Sentence} {φ : Sentence} : Ent.{u} T φ ↔ Ent.{v} T φ := prv_iff.{u}.symm.trans prv_iff.{v}

/-- The deduction theorem, for sentences. -/
theorem prv_imp {T : Set Sentence} {φ ψ : Sentence} : Prv T (φ ⟹ ψ) ↔ Prv (T ∪ {φ}) ψ := by
  rw [prv_iff.{0}, prv_iff.{0}]
  exact ⟨fun h 𝔐 m => sat_imp.mp (h 𝔐 (mod_union.mp m).1) (mod_one.mp (mod_union.mp m).2), fun h 𝔐 m => sat_imp.mpr fun p => h 𝔐 (mod_union.mpr ⟨m, mod_one.mpr p⟩)⟩

/-- A derivation that is written down, as an example of the calculus: 0 + 1 ≠ 0. -/
example : Drv [Fml.all ∼(.add v0 .one ≐ .zero)] (∼(.add .zero .one ≐ .zero) : Sentence) := .allE .zero (.ax (.head _))

/-! ### The results -/

/-- **RCA₀ proves the level of closed sets**, for names. -/
theorem level_prv : Prv RCA levelSent := prv_iff.{0}.mpr level_sentence
theorem level_parts : ∀ φ ∈ [repX, uniqX, occX, leastX, cmpX, agreeX, recX], Prv RCA (tr φ) := by
  have h : Prv RCA (tr repX ⋏ tr uniqX ⋏ tr occX ⋏ tr leastX ⋏ tr cmpX ⋏ tr agreeX ⋏ tr recX) := level_prv
  have h2 := h.map .andR; have h3 := h2.map .andR; have h4 := h3.map .andR; have h5 := h4.map .andR; have h6 := h5.map .andR
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h.map .andL, h2.map .andL, h3.map .andL, h4.map .andL, h5.map .andL, h6.map .andL, h6.map .andR⟩

/-- **RCA₀ proves: ACA₀ (as one sentence) iff the names over every well-order are a well-order.** -/
theorem wo_prv : Prv RCA (rangeSent ⟺ woSent) := prv_iff.{0}.mpr wo_sentence
/-- **RCA₀ proves: ACA₀ (as one sentence) iff along every well-order one function gives all least copies.** -/
theorem clos_prv : Prv RCA (rangeSent ⟺ closSent) := prv_iff.{0}.mpr clos_sentence
/-- **RCA₀ proves: BΣ⁰₂ (as one sentence) iff every nonempty set of copies of a datum has a minimal element.** -/
theorem min_prv : Prv RCA (collSent ⟺ minSent) := prv_iff.{0}.mpr min_sentence

/-! The single sentences and the schemes prove each other over RCA₀. -/
theorem range_prv : Prv ACA rangeSent := prv_iff.{0}.mpr fun _ m => mod_one.mp (mod_union.mp (aca_range.mp m)).2
theorem aca_prv_range : ∀ φ ∈ ACA, Prv (RCA ∪ {rangeSent}) φ := fun φ h => prv_iff.{0}.mpr fun _ m => aca_range.mpr m φ h
theorem coll_prv : Prv BS2 collSent := prv_iff.{0}.mpr fun _ m => mod_one.mp (mod_union.mp (bs2_coll.mp m)).2
theorem bs2_prv_coll : ∀ φ ∈ BS2, Prv (RCA ∪ {collSent}) φ := fun φ h => prv_iff.{0}.mpr fun _ m => bs2_coll.mpr m φ h

/-! The forms with the schemes. -/
theorem wo_prv_aca : Prv ACA woSent := prv_iff.{0}.mpr wo_of_aca
theorem aca_prv_wo : ∀ φ ∈ ACA, Prv (RCA ∪ {woSent}) φ := fun φ h => prv_iff.{0}.mpr (aca_of_wo φ h)
theorem clos_prv_aca : Prv ACA closSent := prv_iff.{0}.mpr clos_of_aca
theorem aca_prv_clos : ∀ φ ∈ ACA, Prv (RCA ∪ {closSent}) φ := fun φ h => prv_iff.{0}.mpr (aca_of_clos φ h)
theorem min_prv_bs2 : Prv BS2 minSent := prv_iff.{0}.mpr min_of_bs2
theorem bs2_prv_min : ∀ φ ∈ BS2, Prv (RCA ∪ {minSent}) φ := fun φ h => prv_iff.{0}.mpr (bs2_of_min φ h)

#print axioms rca_prv
#print axioms ent_univ
#print axioms level_parts
#print axioms wo_prv
#print axioms clos_prv
#print axioms min_prv
#print axioms aca_prv_wo
#print axioms aca_prv_clos
#print axioms bs2_prv_min
end LogicUnity.CrossRepo.WeakBase.Syn
