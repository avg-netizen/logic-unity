-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadOrderThreePlain; whole file.
-- Author: Claude Opus 5.6 (co-author line of the commit).
-- Remark: `WallsEnumerated` and `WallLaw` are stated here but not proved in this project; see Selected.OrderThree.
import Mathlib.ModelTheory.Complexity
import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Patterns of resemblance of order 3: definitions and statements from the ground up

This file imports mathlib only. It has definitions and statements; the only proofs are that the recursion for ≤ₖ goes down, and its equation `le_iff`. All statements at the end
are proved, without hypotheses, in `RoadOrderThreePlainProof` (`orderThree`). A reader who wants to know what is claimed has to read this file only.

`n` is the order. `plus = false` is the pure language (≤, ≤₁, …, ≤ₙ), `plus = true` the language with the graph of addition as well.
Ordinals are those of the first universe, `Ordinal.{0}`.
-/

namespace LogicUnity.OrderThree

open FirstOrder Ordinal

set_option autoImplicit false

abbrev Ord := Ordinal.{0}

/-! ## 1. The relations ≤₁, …, ≤ₙ -/

/-- The symbols, by number of places: `≤`; `row k` for ≤ₖ₊₁, k < n; and, if `plus` is true, the graph x + y = z. -/
inductive Sym (n : ℕ) (plus : Bool) : ℕ → Type
  | le : Sym n plus 2
  | row (k : Fin n) : Sym n plus 2
  | add (h : plus = true) : Sym n plus 3

/-- The language: the relation symbols above, no function symbols. Equality belongs to the logic. -/
def Lang (n : ℕ) (plus : Bool) : Language := ⟨fun _ => Empty, Sym n plus⟩

/-- The structure (γ; ≤, ≤₁, …, ≤ₙ) or (γ; ≤, ≤₁, …, ≤ₙ, +) on the ordinals below γ. `E k` is the relation taken for ≤ₖ. -/
@[reducible] def str (n : ℕ) (plus : Bool) (γ : Ord) (E : ℕ → Set.Iio γ → Set.Iio γ → Prop) : (Lang n plus).Structure (Set.Iio γ) where
  funMap f := f.elim
  RelMap r x := match r with
    | .le => x 0 ≤ x 1
    | .row k => E (k + 1) (x 0) (x 1)
    | .add _ => (x 0).1 + (x 1).1 = (x 2).1

/-- **Σₖ-formulas.** Σ₀: no quantifiers. Σₖ₊₁: Σₖ-formulas, their negations, and what arises from these by putting ∃ in front, any number of times. -/
inductive IsSigma {L : Language} {α : Type} : ℕ → ∀ {m : ℕ}, L.BoundedFormula α m → Prop
  | qf {m : ℕ} {φ : L.BoundedFormula α m} : φ.IsQF → IsSigma 0 φ
  | up {k m : ℕ} {φ : L.BoundedFormula α m} : IsSigma k φ → IsSigma (k + 1) φ
  | neg {k m : ℕ} {φ : L.BoundedFormula α m} : IsSigma k φ → IsSigma (k + 1) φ.not
  | ex {k m : ℕ} {φ : L.BoundedFormula α (m + 1)} : IsSigma (k + 1) φ → IsSigma (k + 1) φ.ex

/-- `i : M → N` is Σₖ-elementary: a Σₖ-formula holds of points of M exactly if it holds of their images in N. -/
def Elementary (L : Language) (k : ℕ) {M N : Type*} (_ : L.Structure M) (_ : L.Structure N) (i : M → N) : Prop :=
  ∀ (m : ℕ) (φ : L.Formula (Fin m)), IsSigma k φ → ∀ v : Fin m → M, φ.Realize v ↔ φ.Realize (i ∘ v)

/-- **α ≤ₖ β**, by recursion on β: α ≤ β, and (α; ≤, ≤₁, …, ≤ₙ) is a Σₖ-elementary substructure of (β; ≤, ≤₁, …, ≤ₙ); with + in both if `plus` is true. -/
def Le (n : ℕ) (plus : Bool) (k : ℕ) (α β : Ord) : Prop :=
  ∃ h : α ≤ β, Elementary (Lang n plus) k (str n plus α fun j x y => Le n plus j x.1 y.1) (str n plus β fun j x y => Le n plus j x.1 y.1)
    (Set.inclusion (Set.Iio_subset_Iio h))
termination_by β
decreasing_by
  · exact y.2.trans_le h
  · exact y.2

/-- The structure Rₙ (`plus = false`) or Rₙ⁺ (`plus = true`), cut off at γ. -/
@[reducible] def R (n : ℕ) (plus : Bool) (γ : Ord) : (Lang n plus).Structure (Set.Iio γ) := str n plus γ fun j x y => Le n plus j x.1 y.1

/-- The recursion as an equivalence. -/
theorem le_iff (n : ℕ) (plus : Bool) (k : ℕ) (α β : Ord) : Le n plus k α β ↔
    ∃ h : α ≤ β, Elementary (Lang n plus) k (R n plus α) (R n plus β) (Set.inclusion (Set.Iio_subset_Iio h)) := by
  rw [Le]

/-! ## 2. Patterns, coverings, copies -/

section Patterns
variable {ι : Type} [LinearOrder ι]

/-- **A pure pattern of order n** on a finite linear order ι: relations `P 1`, …, `P n`, each reflexive and transitive and contained in the one before
(`P 1` in ≤), and each one respects the one before: x ≤ₖ y ≤ₖ z and x ≤ₖ₊₁ z give x ≤ₖ₊₁ y, k = 0, …, n − 1, where ≤₀ is ≤. -/
structure Pattern (n : ℕ) (P : ℕ → ι → ι → Prop) : Prop where
  refl : ∀ k, 1 ≤ k → k ≤ n → ∀ x, P k x x
  trans : ∀ k, 1 ≤ k → k ≤ n → ∀ x y z, P k x y → P k y z → P k x z
  sub_le : 1 ≤ n → ∀ x y, P 1 x y → x ≤ y
  sub : ∀ k, 1 ≤ k → k + 1 ≤ n → ∀ x y, P (k + 1) x y → P k x y
  respects_le : 1 ≤ n → ∀ x y z, x ≤ y → y ≤ z → P 1 x z → P 1 x y
  respects : ∀ k, 1 ≤ k → k + 1 ≤ n → ∀ x y z, P k x y → P k y z → P (k + 1) x z → P (k + 1) x y

/-- A covering of P in Rₙ: a strictly increasing map into the ordinals that keeps the relations. New relations may appear. -/
structure Covers (n : ℕ) (P : ℕ → ι → ι → Prop) (f : ι → Ord) : Prop where
  mono : StrictMono f
  rel : ∀ k, 1 ≤ k → k ≤ n → ∀ x y, P k x y → Le n false k (f x) (f y)

/-- An exact copy of P in Rₙ: a strictly increasing map with exactly the relations of P. -/
structure Copies (n : ℕ) (P : ℕ → ι → ι → Prop) (f : ι → Ord) : Prop where
  mono : StrictMono f
  rel : ∀ k, 1 ≤ k → k ≤ n → ∀ x y, Le n false k (f x) (f y) ↔ P k x y

/-- An additively indecomposable ordinal: not 0, and not a sum of two smaller ordinals. -/
def Indec (α : Ord) : Prop := α ≠ 0 ∧ ∀ a < α, ∀ b < α, a + b ≠ α

/-- **The sums of a pattern with addition.** `tm x` is the list of the terms of x (its normal form as a sum); x is indecomposable if `tm x = [x]`, and 0 has the empty list.
The terms are indecomposable, no list increases, the order of ι is the lexicographic order of the lists, and each x with two or more terms is a sum of two smaller points y, z:
its list is the one of z, with those terms of y in front that are at least as large as every term of z (the others vanish in the sum of ordinals). -/
structure Sums (tm : ι → List ι) : Prop where
  terms : ∀ x, ∀ t ∈ tm x, tm t = [t]
  sorted : ∀ x, (tm x).Pairwise (· ≥ ·)
  lex : ∀ x y, x < y → tm x < tm y
  closed : ∀ x, 2 ≤ (tm x).length → ∃ y z, y < x ∧ z < x ∧ tm x = (tm y).filter (fun t => ∀ u ∈ tm z, u ≤ t) ++ tm z

/-- **A pattern of order n with addition**: a pure pattern with sums, such that x is indecomposable if x ≤₁ y for some y > x, and y is indecomposable if x ≤₂ y for some x < y. -/
structure PatternAdd (n : ℕ) (tm : ι → List ι) (P : ℕ → ι → ι → Prop) : Prop extends Pattern n P, Sums tm where
  source : 1 ≤ n → ∀ x y, P 1 x y → x < y → tm x = [x]
  target : 2 ≤ n → ∀ x y, P 2 x y → x < y → tm y = [y]

/-- f gives indecomposable ordinals to the indecomposable points, and to each point the sum of the ordinals of its terms. -/
structure KeepsSums (tm : ι → List ι) (f : ι → Ord) : Prop where
  ind : ∀ x, tm x = [x] → Indec (f x)
  sum : ∀ x, f x = ((tm x).map f).sum

/-- A covering of a pattern with addition in Rₙ⁺. -/
structure CoversAdd (n : ℕ) (tm : ι → List ι) (P : ℕ → ι → ι → Prop) (f : ι → Ord) : Prop extends KeepsSums tm f where
  mono : StrictMono f
  rel : ∀ k, 1 ≤ k → k ≤ n → ∀ x y, P k x y → Le n true k (f x) (f y)

/-- An exact copy of a pattern with addition in Rₙ⁺. -/
structure CopiesAdd (n : ℕ) (tm : ι → List ι) (P : ℕ → ι → ι → Prop) (f : ι → Ord) : Prop extends KeepsSums tm f where
  mono : StrictMono f
  rel : ∀ k, 1 ≤ k → k ≤ n → ∀ x y, Le n true k (f x) (f y) ↔ P k x y

/-- f is minimal among the maps with property C: none other lies pointwise below it. -/
def IsMinimal (C : (ι → Ord) → Prop) (f : ι → Ord) : Prop := C f ∧ ∀ g, C g → (∀ x, g x ≤ f x) → g = f

end Patterns

/-! ## 3. Finite sets of ordinals, isominimal sets, the core -/

/-- U is closed: each x in U that is a sum of two smaller ordinals is a sum of two smaller members of U. In the pure language each set is closed. -/
def Closed (plus : Bool) (U : Finset Ord) : Prop := plus = true → ∀ x ∈ U, (∃ a b, a < x ∧ b < x ∧ a + b = x) → ∃ a ∈ U, ∃ b ∈ U, a < x ∧ b < x ∧ a + b = x

/-- f maps U in an increasing way onto a closed set and keeps sums in both directions. -/
structure SetMap (plus : Bool) (U : Finset Ord) (f : Ord → Ord) : Prop where
  mono : ∀ x ∈ U, ∀ y ∈ U, x < y → f x < f y
  sums : plus = true → ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x + y = z ↔ f x + f y = f z
  closed : Closed plus (U.image f)

/-- A covering of U in Rₙ or Rₙ⁺. -/
structure SetCovers (n : ℕ) (plus : Bool) (U : Finset Ord) (f : Ord → Ord) : Prop extends SetMap plus U f where
  rel : ∀ x ∈ U, ∀ y ∈ U, ∀ k, 1 ≤ k → k ≤ n → Le n plus k x y → Le n plus k (f x) (f y)

/-- An isomorphism of U, as a substructure of Rₙ or Rₙ⁺, onto a closed set. -/
structure SetCopies (n : ℕ) (plus : Bool) (U : Finset Ord) (f : Ord → Ord) : Prop extends SetMap plus U f where
  rel : ∀ x ∈ U, ∀ y ∈ U, ∀ k, 1 ≤ k → k ≤ n → (Le n plus k x y ↔ Le n plus k (f x) (f y))

/-- **Isominimal**: closed, and no other closed set isomorphic to U lies pointwise below U. -/
def Isominimal (n : ℕ) (plus : Bool) (U : Finset Ord) : Prop := Closed plus U ∧ ∀ f, SetCopies n plus U f → (∀ x ∈ U, f x ≤ x) → ∀ x ∈ U, f x = x

/-- Closed, and pointwise below every closed set isomorphic to U. This is at least as strong as `Isominimal`, and the same for order 3 (`SameNotion`). -/
def LeastIso (n : ℕ) (plus : Bool) (U : Finset Ord) : Prop := Closed plus U ∧ ∀ f, SetCopies n plus U f → ∀ x ∈ U, x ≤ f x

/-- `Isominimal` with coverings in place of isomorphisms, a stronger condition. -/
def CovMinimal (n : ℕ) (plus : Bool) (U : Finset Ord) : Prop := Closed plus U ∧ ∀ f, SetCovers n plus U f → (∀ x ∈ U, f x ≤ x) → ∀ x ∈ U, f x = x

/-- **The core** of Rₙ or Rₙ⁺: the members of isominimal sets. -/
def Core (n : ℕ) (plus : Bool) : Set Ord := {α | ∃ U, Isominimal n plus U ∧ α ∈ U}

/-- The members of sets that lie below all their copies; contained in the core. -/
def LeastCore (n : ℕ) (plus : Bool) : Set Ord := {α | ∃ U, LeastIso n plus U ∧ α ∈ U}

/-- The members of sets that are minimal for coverings. For order 3 this is the core (`CoresAgree`). -/
def CovCore (n : ℕ) (plus : Bool) : Set Ord := {α | ∃ U, CovMinimal n plus U ∧ α ∈ U}

/-! ## 4. Hard walls and values -/

/-- H is a hard wall: no u ≤ H is ≤₁ an ordinal y > H. -/
def Wall (n : ℕ) (plus : Bool) (H : Ord) : Prop := ¬ ∃ u y, u ≤ H ∧ H < y ∧ Le n plus 1 u y

/-- H is the value of a pure pattern of order n: the largest point of a minimal covering. -/
def Value (n : ℕ) (H : Ord) : Prop := ∃ (ι : Type) (_ : LinearOrder ι) (_ : Finite ι) (P : ℕ → ι → ι → Prop) (f : ι → Ord),
  Pattern n P ∧ IsMinimal (Covers n P) f ∧ IsGreatest (Set.range f) H

/-- H is the value of a pattern of order n with addition. -/
def ValueAdd (n : ℕ) (H : Ord) : Prop := ∃ (ι : Type) (_ : LinearOrder ι) (_ : Finite ι) (tm : ι → List ι) (P : ℕ → ι → ι → Prop) (f : ι → Ord),
  PatternAdd n tm P ∧ IsMinimal (CoversAdd n tm P) f ∧ IsGreatest (Set.range f) H

/-- w enumerates the hard walls of R₃ in increasing order; its domain is the ordinals below Θ. -/
def EnumWalls (Θ : Ord) (w : Ord → Ord) : Prop := StrictMonoOn w (Set.Iio Θ) ∧ w '' Set.Iio Θ = {H | Wall 3 false H}

/-- κ is the first point of the component of H: the least u ≤₁ H. -/
def First (H κ : Ord) : Prop := IsLeast {u | Le 3 false 1 u H} κ

/-- e is the last exponent in the Cantor normal form of ζ to the base ω; for ζ = 0 it is 0. -/
def LastExp (ζ e : Ord) : Prop := (ζ = 0 ∧ e = 0) ∨ ∃ γ, ζ = γ + ω ^ e

/-! ## 5. The statements

`veblen ζ` is mathlib's Veblen function φ_ζ, with φ_0(x) = ω^x; `Γ₀` is the least ordinal i with φ_i(0) = i. -/

section Statements

/-- **Pure, order 3.** Every pattern P has an exact copy f that lies pointwise below all coverings of P. -/
def LeastCopy : Prop := ∀ (ι : Type) [LinearOrder ι] [Finite ι] (P : ℕ → ι → ι → Prop), Pattern 3 P →
  ∃ f, Copies 3 P f ∧ ∀ g, Covers 3 P g → ∀ x, f x ≤ g x

/-- Every minimal covering of a pattern of order 3 is exact, and there is only one. -/
def MinimalExactUnique : Prop := ∀ (ι : Type) [LinearOrder ι] [Finite ι] (P : ℕ → ι → ι → Prop), Pattern 3 P →
  ∀ f, IsMinimal (Covers 3 P) f → Copies 3 P f ∧ ∀ g, IsMinimal (Covers 3 P) g → g = f

/-- The relations P on ι are those of a finite set of ordinals in R₃ if and only if they form a pattern. -/
def Occurs : Prop := ∀ (ι : Type) [LinearOrder ι] [Finite ι] (P : ℕ → ι → ι → Prop), Pattern 3 P ↔ ∃ f, Copies 3 P f

/-- **With addition, orders 2 and 3**: the same three statements. -/
def LeastCopyAdd : Prop := ∀ n, n = 2 ∨ n = 3 → ∀ (ι : Type) [LinearOrder ι] [Finite ι] (tm : ι → List ι) (P : ℕ → ι → ι → Prop), PatternAdd n tm P →
  ∃ f, CopiesAdd n tm P f ∧ ∀ g, CoversAdd n tm P g → ∀ x, f x ≤ g x

def MinimalExactUniqueAdd : Prop := ∀ n, n = 2 ∨ n = 3 → ∀ (ι : Type) [LinearOrder ι] [Finite ι] (tm : ι → List ι) (P : ℕ → ι → ι → Prop), PatternAdd n tm P →
  ∀ f, IsMinimal (CoversAdd n tm P) f → CopiesAdd n tm P f ∧ ∀ g, IsMinimal (CoversAdd n tm P) g → g = f

/-- The image of the copy is closed, and the lists `tm` do not increase. (Without the last clause the direction from right to left would fail, since equal sums can have several lists.) -/
def OccursAdd : Prop := ∀ n, n = 2 ∨ n = 3 → ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (tm : ι → List ι) (P : ℕ → ι → ι → Prop), PatternAdd n tm P ↔
  ∃ f, CopiesAdd n tm P f ∧ (∀ x, ∀ t ∈ tm x, Indec (f t)) ∧ Closed true (Finset.univ.image f) ∧ ∀ x, (tm x).Pairwise (· ≥ ·)

/-- **For finite closed sets of ordinals**, order 3 in both languages, and order 2 with addition: U has an isomorphic copy that is isominimal and lies pointwise below all coverings of U. -/
def LeastCopySet : Prop := ∀ (n : ℕ) (plus : Bool), n = 3 ∨ (n = 2 ∧ plus = true) → ∀ U, Closed plus U →
  ∃ f, SetCopies n plus U f ∧ Isominimal n plus (U.image f) ∧ ∀ g, SetCovers n plus U g → ∀ x ∈ U, f x ≤ g x

/-- Isominimal sets lie below all their copies: for order 3 in both languages, and for order 2 with addition. -/
def SameNotion : Prop := ∀ (n : ℕ) (plus : Bool), n = 3 ∨ (n = 2 ∧ plus = true) → ∀ U, Isominimal n plus U ↔ LeastIso n plus U

/-- Isomorphisms and coverings give the same core, for order 3 in both languages. -/
def CoresAgree : Prop := ∀ plus, Core 3 plus = CovCore 3 plus

/-- **Pure, order 3: the hard walls are exactly the values.** -/
def WallsAreValues : Prop := ∀ H, Wall 3 false H ↔ Value 3 H

/-- **With addition this fails, for every order n ≥ 3**: some hard wall below a point of the core is not a value. -/
def WallsNotValues : Prop := ∀ n, 3 ≤ n → ∃ H, Wall n true H ∧ (∃ c ∈ Core n true, H < c) ∧ ¬ ValueAdd n H

/-- **The core has a gap, for every order n ≥ 3**: there are a < b with b in the core and a not. In the pure language b is even in `LeastCore`, so that both forms of the core have the gap.
With addition this is stated for all n ≥ 3 with coverings, and for n = 3 with isomorphisms. -/
def Gap : Prop := (∀ n, 3 ≤ n → ∃ a b, a < b ∧ a ∉ Core n false ∧ b ∈ Core n false ∧ b ∈ LeastCore n false) ∧
  (∀ n, 3 ≤ n → ∃ a b, a < b ∧ a ∉ CovCore n true ∧ b ∈ CovCore n true) ∧ ∃ a b, a < b ∧ a ∉ Core 3 true ∧ b ∈ Core 3 true

/-- The supremum of the core of R₃ is the least ordinal that is ≤₁ every later one. -/
def CoreBound : Prop := ∃ κ, IsLUB (Core 3 false) κ ∧ κ ∉ Core 3 false ∧ IsLeast {κ | ∀ y, κ ≤ y → Le 3 false 1 κ y} κ

/-- The hard walls of R₃ can be enumerated, in one way only, and the domain Θ is larger than Γ₀. -/
def WallsEnumerated : Prop := ∃ Θ w, EnumWalls Θ w ∧ Γ₀ < Θ ∧ ∀ Θ' w', EnumWalls Θ' w' → Θ' = Θ ∧ ∀ i < Θ, w' i = w i

/-- **The law for the hard walls of R₃.** w enumerates them, i is the number of a wall, κ the first point of its component.
* If i = γ + ω^α with α < i, then w(i) = κ + w(α).
* If i = φ_ζ(x) with 0 < ζ < i and x < i, then w(i) = κ·ω^ζ + κ·ζ + w(e) + w(d), where e and d are the last exponents of ζ and x.
* Every other i > 0 is strongly critical: φ_i(0) = i. For these there is no law here.
* Up to Γ₀ the law is explicit: κ = i if ω^i = i, i ≤ Γ₀; and w(i) < Γ₀ for i < Γ₀. -/
def WallLaw : Prop := ∀ Θ w, EnumWalls Θ w →
  (∀ γ α κ, γ + ω ^ α < Θ → α < γ + ω ^ α → First (w (γ + ω ^ α)) κ → w (γ + ω ^ α) = κ + w α) ∧
  (∀ ζ x κ e d, 0 < ζ → ζ < veblen ζ x → x < veblen ζ x → veblen ζ x < Θ → First (w (veblen ζ x)) κ → LastExp ζ e → LastExp x d →
    w (veblen ζ x) = κ * ω ^ ζ + κ * ζ + w e + w d) ∧
  (∀ i : Ord, i = 0 ∨ (∃ γ α : Ord, i = γ + ω ^ α ∧ α < i) ∨ (∃ ζ x : Ord, 0 < ζ ∧ ζ < i ∧ x < i ∧ i = veblen ζ x) ∨ veblen i 0 = i) ∧
  (∀ i ≤ Γ₀, ω ^ i = i → First (w i) i) ∧ ∀ i < Γ₀, w i < Γ₀

/-- **All statements of this file.** -/
def Results : Prop := LeastCopy ∧ MinimalExactUnique ∧ Occurs ∧ LeastCopyAdd ∧ MinimalExactUniqueAdd ∧ OccursAdd ∧ LeastCopySet ∧ SameNotion ∧ CoresAgree ∧
  WallsAreValues ∧ WallsNotValues ∧ Gap ∧ CoreBound ∧ WallsEnumerated ∧ WallLaw

end Statements

end LogicUnity.OrderThree
