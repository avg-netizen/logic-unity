import RowCores
import RealSubmodel

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14 (see
`row-limit-sandbox/outside/RowCores.lean`).

**What remains of the count, as one statement on the models of Π¹₂-CA₀.** `Count R` says: for each k, in each model of `theory 2` in which a true
arithmetical sentence g holds, each non-empty set P of the model has a minimal element for the order C_k^∞, and it is enough to find it in some
family of sets of the model to which P belongs. From `Count R`:

* `derivations`: `theory 2` derives, for each k, that C_k^∞ (given by an arithmetical formula) is well-founded;
* `type_lt`: each C_k^∞ has order type less than `pto 2`;
* `core_two`: the core of R₂⁺ has order type `pto 2`; so it is the order type of the standard matrices with at most 3 rows (`core_two_matrices`).

The sentence g may be any arithmetical truth, for example a law of the program that lists C_k^∞: such laws need no proof in `theory 2`. -/
namespace QiOutside

open LogicUnity LogicUnity.CrossRepo LogicUnity.CrossRepo.PatMat Ordinal
open LogicUnity.OrderThree (Ord Core)
open LogicUnity.Strength (HasType MatLt hasType_unique hasType_type)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)
open Z2BM4.DiagramColumns (Num Real member)
open BMSBounds (pto theory guardFormula guard_read guardedProof arithmetic_subst)
open BMSBounds.RealSubmodel (Family)

/-- The remaining statement. `Rel M φ y x`: y is before x, as the structure M reads the formula φ. -/
def Count (R : ℕ → ℕ → ℕ → Prop) : Prop := ∀ k, ∃ (φ : FormulaR) (g : Sentence sig), Arithmetic φ ∧ Arithmetic g ∧ g.TrueIn fullModel ∧
  (∀ x y : ℕ, Rel fullModel φ x y ↔ R k x y ∧ x ≠ y) ∧
  ∀ M : Str, Theory.Models M (theory 2) → g.TrueIn M → ∀ P : Real M, ∃ C : Family M, C.belongs P ∧ Mins (BMSBounds.RealSubmodel.model C) φ

variable {R : ℕ → ℕ → ℕ → Prop}

/-- For each k there is a derivation from `theory 2` that C_k^∞ is well-founded. -/
def Derivable (R : ℕ → ℕ → ℕ → Prop) : Prop := ∀ k, ∃ ψ : FormulaR, Arithmetic ψ ∧ (∀ x y : ℕ, Rel fullModel ψ x y ↔ R k x y ∧ x ≠ y) ∧
  Nonempty (HilbertDerivation (theory 2) [] (sentence ψ))

/-- **The derivations**, one for each k. -/
theorem derivations (c : Count R) : Derivable R := fun k => by
  obtain ⟨φ, g, h1, h2, h3, h4, h5⟩ := c k
  refine ⟨guardFormula g φ, ⟨arithmetic_subst _ _ h2, h1⟩, fun x y => ?_, ⟨guardedProof g φ fun M hM hg => ?_⟩⟩
  · exact (guard_read (M := fullModel) g φ x y).trans ((and_iff_right h3).trans (h4 x y))
  · refine BMSBounds.RealSubmodel.minimum_of_local_domains φ h1 fun P => ?_
    obtain ⟨C, a, b⟩ := h5 M hM hg P
    exact ⟨C, a, (mins_read φ _).2 b⟩

theorem type_lt (c : Derivable R) (h : Codes R) {k : ℕ} {s : ℕ → CoreTwo.Stage} (hs : CoreTwo.Generation k s) {θ : Ord} (hθ : HasType (CoreTwo.Lt s) θ) :
    θ < pto 2 := by
  obtain ⟨ψ, h1, h2, ⟨D⟩⟩ := c k
  have L := h.lin
  have hR := h.1
  refine order_lt_pto (A := fun x => R k x x) (lt := fun x y => R k x y ∧ x ≠ y)
    (comp_comp hR (f := fun x : ℕ => (k, x, x)) ((Primrec.const k).pair (Primrec.id.pair Primrec.id)).to_comp)
    (comp_and (comp_comp hR (f := fun p : ℕ × ℕ => (k, p.1, p.2)) ((Primrec.const k).pair (Primrec.fst.pair Primrec.snd)).to_comp)
      (PrimrecPred.computablePred (Primrec.eq.comp Primrec.fst Primrec.snd)).not)
    (fun x y a => L.fld _ _ _ a.1) (fun x a => a.2 rfl) (fun x y z a b => ⟨L.trans _ _ _ _ a.1 b.1, ?_⟩) (fun x y a b => ?_) h1 h2 D (θ := θ) ?_
  · rintro rfl; exact a.2 (L.anti _ _ _ a.1 b.1)
  · by_cases e : x = y
    · exact .inr (.inl e)
    · exact (L.total _ _ _ a b).elim (fun q => .inl ⟨q, e⟩) fun q => .inr (.inr ⟨q, Ne.symm e⟩)
  · have t := h.type hs hθ
    have e : (fun x y : {x // R k x x} => R k x.1 y.1 ∧ x ≠ y) = fun x y => R k x.1 y.1 ∧ x.1 ≠ y.1 :=
      funext fun x => funext fun y => propext (and_congr_right fun _ => Subtype.ext_iff.not)
    rw [e] at t; exact t

/-- **From the derivations: the order type of the core of R₂⁺ is the ordinal of Π¹₂-CA₀.** -/
theorem core_two (c : Derivable R) (h : Codes R) : HasType (fun x y : Core 2 true => x < y) (pto 2) := by
  obtain ⟨κ, h1, h2⟩ := pto_le_core (n := 2) (by decide)
  choose s hs using gen
  have w : ∀ k, ∃ θ, HasType (CoreTwo.Lt (s k)) θ := fun k => by
    obtain ⟨θ, h, _⟩ := CoreTwo.wellOrdered k; exact ⟨θ, h _ (hs k)⟩
  choose θ hθ using w
  have up : κ ≤ pto 2 := (CoreTwo.typeIsSup s θ κ hs hθ h1).2 (by rintro _ ⟨k, rfl⟩; exact (type_lt c h (hs k) (hθ k)).le)
  exact le_antisymm h2 up ▸ h1

theorem core_two_matrices (c : Derivable R) (h : Codes R) : ∃ κ, HasType (fun x y : Core 2 true => x < y) κ ∧ HasType (MatLt 3) κ :=
  ⟨pto 2, core_two c h, pto_matrices 2⟩

#print axioms derivations
#print axioms core_two
#print axioms core_two_matrices
end QiOutside
