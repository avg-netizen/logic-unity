-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadRomegaPlain; whole file.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadStrengthPlain

/-!
# All Bashicu matrices and the core of R_ω: definitions and statements from the ground up

This file imports `RoadStrengthPlain` (the matrices) and, through it, `RoadOrderThreePlain` (Σₖ-formulas, elementary maps, closed sets) and mathlib. It has definitions and
statements; the only proofs are that the recursion for ≤ₖ goes down, and its equation `le_iff`. All statements at the end are proved, without hypotheses, in
`RoadRomegaPlainProof` (`romega`).

R_ω is the structure on the ordinals with all relations ≤₁, ≤₂, ≤₃, …, each of them also in the language; R_ω⁺ has the graph of addition as well (`plus = true`).

The main statement is `AllRows`: the order type of all standard matrices, with any number of rows, is smaller than the order type of the core of R_ω, with and without addition.
-/

namespace LogicUnity.Romega

open FirstOrder Ordinal Relation LogicUnity.OrderThree

set_option autoImplicit false

/-! ## 1. The relations ≤₁, ≤₂, … of R_ω -/

/-- The symbols, by number of places: `≤`; `row k` for ≤ₖ₊₁, for every k ∈ ℕ; and, if `plus` is true, the graph x + y = z. -/
inductive Sym (plus : Bool) : ℕ → Type
  | le : Sym plus 2
  | row (k : ℕ) : Sym plus 2
  | add (h : plus = true) : Sym plus 3

/-- The language: the relation symbols above, no function symbols. -/
def Lang (plus : Bool) : Language := ⟨fun _ => Empty, Sym plus⟩

/-- The structure (γ; ≤, ≤₁, ≤₂, …) or (γ; ≤, ≤₁, ≤₂, …, +) on the ordinals below γ. `E k` is the relation taken for ≤ₖ. -/
@[reducible] def str (plus : Bool) (γ : Ord) (E : ℕ → Set.Iio γ → Set.Iio γ → Prop) : (Lang plus).Structure (Set.Iio γ) where
  funMap f := f.elim
  RelMap r x := match r with
    | .le => x 0 ≤ x 1
    | .row k => E (k + 1) (x 0) (x 1)
    | .add _ => (x 0).1 + (x 1).1 = (x 2).1

/-- **α ≤ₖ β**, by recursion on β: α ≤ β, and (α; ≤, ≤₁, ≤₂, …) is a Σₖ-elementary substructure of (β; ≤, ≤₁, ≤₂, …); with + in both if `plus` is true. -/
def Le (plus : Bool) (k : ℕ) (α β : Ord) : Prop :=
  ∃ h : α ≤ β, Elementary (Lang plus) k (str plus α fun j x y => Le plus j x.1 y.1) (str plus β fun j x y => Le plus j x.1 y.1)
    (Set.inclusion (Set.Iio_subset_Iio h))
termination_by β
decreasing_by
  · exact y.2.trans_le h
  · exact y.2

/-- The structure R_ω (`plus = false`) or R_ω⁺ (`plus = true`), cut off at γ. -/
@[reducible] def R (plus : Bool) (γ : Ord) : (Lang plus).Structure (Set.Iio γ) := str plus γ fun j x y => Le plus j x.1 y.1

/-- The recursion as an equivalence. -/
theorem le_iff (plus : Bool) (k : ℕ) (α β : Ord) : Le plus k α β ↔
    ∃ h : α ≤ β, Elementary (Lang plus) k (R plus α) (R plus β) (Set.inclusion (Set.Iio_subset_Iio h)) := by
  rw [Le]

/-! ## 2. The core -/

/-- An isomorphism of the finite set U onto a closed set, for the relations ≤ₖ with k ∈ K (and for +, if `plus` is true). -/
structure SetCopies (plus : Bool) (K : Set ℕ) (U : Finset Ord) (f : Ord → Ord) : Prop extends SetMap plus U f where
  rel : ∀ x ∈ U, ∀ y ∈ U, ∀ k ∈ K, 1 ≤ k → (Le plus k x y ↔ Le plus k (f x) (f y))

/-- Isominimal for the rows in K: closed, and no other closed set isomorphic to U lies pointwise below U. -/
def Isominimal (plus : Bool) (K : Set ℕ) (U : Finset Ord) : Prop := Closed plus U ∧ ∀ f, SetCopies plus K U f → (∀ x ∈ U, f x ≤ x) → ∀ x ∈ U, f x = x

/-- The union of the finite sets that are isominimal for the rows in K. -/
def CoreK (plus : Bool) (K : Set ℕ) : Set Ord := {α | ∃ U : Finset Ord, Isominimal plus K U ∧ α ∈ U}

/-- **The core of R_ω**: the union of the isominimal finite sets; an isomorphism keeps all relations ≤₁, ≤₂, …. -/
def Core (plus : Bool) : Set Ord := CoreK plus Set.univ

/-- The core of R_ω when each finite set is compared for finitely many relations ≤₁, …, ≤ₙ only, n depending on the set. The relations are those of R_ω. -/
def CoreFin (plus : Bool) : Set Ord := {α | ∃ n, α ∈ CoreK plus {k | k ≤ n}}

/-! ## 3. The statements -/

/-- All standard matrices, with any number of rows, and their order. -/
def MatAll : Type := {A : Strength.Matrix // Strength.Standard A}

def MatAllLt (A B : MatAll) : Prop := Strength.Below A.1 B.1

/-- The standard matrices are well-ordered, and so are the cores; the order types are unique, and all are ordinals of the first universe. -/
def Types : Prop := (∃! σ, Strength.HasType MatAllLt σ) ∧
  ∀ plus, (∃! κ, Strength.HasType (fun x y : Core plus => x < y) κ) ∧ ∃! κ, Strength.HasType (fun x y : CoreFin plus => x < y) κ

/-- **All rows.** The order type of all standard matrices is smaller than that of the core of R_ω, with and without addition. -/
def AllRows : Prop := ∀ plus, ∃ σ κ, Strength.HasType MatAllLt σ ∧ Strength.HasType (fun x y : Core plus => x < y) κ ∧ σ < κ

/-- One point of the core has below it a copy of all standard matrices in the core: a map that keeps the order. -/
def BelowOnePoint : Prop := ∀ plus, ∃ y ∈ Core plus, ∃ v : MatAll → Ord, (∀ A B, MatAllLt A B → v A < v B) ∧ ∀ A, v A ∈ Core plus ∧ v A < y

/-- The order type of all standard matrices is at most that of the core with finitely many relations for each finite set. -/
def FinRows : Prop := ∀ plus, ∃ σ κ, Strength.HasType MatAllLt σ ∧ Strength.HasType (fun x y : CoreFin plus => x < y) κ ∧ σ ≤ κ

/-- **The orders n together.** Each ordinal that is at least the order type of the core of Rₙ⁺ for every n is at least the order type of all standard matrices. -/
def AllOrders : Prop := ∃ σ, Strength.HasType MatAllLt σ ∧ ∀ Λ, (∀ n κ, Strength.HasType (fun x y : OrderThree.Core n true => x < y) κ → κ ≤ Λ) → σ ≤ Λ

/-- **All statements of this file.** -/
def Results : Prop := Types ∧ AllRows ∧ BelowOnePoint ∧ FinRows ∧ AllOrders

end LogicUnity.Romega
