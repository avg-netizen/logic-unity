import Mathlib.ModelTheory.ElementaryMaps

/-!
# Elementarity from directed coverage by a common elementary source
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open FirstOrder FirstOrder.Language
universe u v w w' t
variable {L : FirstOrder.Language.{u,v}} {P : Type w} {Q : Type w'} {J : Type t}
variable [L.Structure P] [L.Structure Q]

/-- Each new witness can be seen at a later copy of the source.
Only the maps on the common source are assumed elementary. -/
def Covers (f : J → P ↪[L] Q) :=
  ∀ i b, ∃ j a, ∃ (g : P ↪ₑ[L] P), f j a = b ∧ ∀ c, f j (g c) = f i c

variable {f : J → P ↪[L] Q} (h : Covers f)
include h

theorem Covers.bounded {S : Type*} {n : ℕ} (φ : L.BoundedFormula S n)
    (i : J) (xs : S → P) (ys : Fin n → P) :
    φ.Realize (f i ∘ xs) (f i ∘ ys) ↔ φ.Realize xs ys := by
  induction φ generalizing i xs with
  | falsum => rfl
  | equal => simp [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
  | rel R ts =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
    simp_rw [← Function.comp_apply (f := (f i : P → Q)),
      ← Function.comp_apply (f := Term.realize (Sum.elim xs ys)),
      ← Function.comp_apply (f := (f i : P → Q) ∘ Term.realize (Sum.elim xs ys))]
    rw [Function.comp_assoc, FirstOrder.Language.Embedding.map_rel (f i)]
  | imp _ _ u v => simp [u i xs ys, v i xs ys]
  | @all n ψ ih =>
    simp only [BoundedFormula.realize_all]
    constructor
    · intro t a
      rw [← ih i, Fin.comp_snoc]
      exact t (f i a)
    intro t b
    obtain ⟨j,a,g,rfl,e⟩ := h i b
    have w := (g.map_boundedFormula ψ.all xs ys).mpr t
    rw [BoundedFormula.realize_all] at w
    have u := (ih j _ _).mpr (w a)
    rw [Fin.comp_snoc,← Function.comp_assoc,← Function.comp_assoc,
      show (f j : P → Q) ∘ g = f i from funext e] at u
    exact u

def Covers.elementary (i : J) : P ↪ₑ[L] Q where
  toFun := f i
  map_formula' _ φ x := by
    have e := h.bounded φ i x default
    rw [Unique.eq_default (f i ∘ (default : Fin 0 → P))] at e
    exact e

#print axioms Covers.bounded
#print axioms Covers.elementary

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
