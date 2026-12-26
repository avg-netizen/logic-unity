-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadStrengthPlain; whole file.
-- Author: Claude Opus 5.6 (co-author line of the commit).
-- Remark: `TwoRows` is stated here but not proved in this project; see Selected.Strength.
import LogicUnity.CrossRepo.RoadOrderThreePlain

/-!
# Bashicu matrices and the core of Rₙ with addition: definitions and statements from the ground up

This file imports `RoadOrderThreePlain` (definitions of ≤ₖ, isominimal sets and the core) and, through it, mathlib. It has definitions and statements only, no proofs.
All statements at the end are proved, without hypotheses, in `RoadStrengthPlainProof` (`strength`). A reader who wants to know what is claimed has to read sections 1 and 3 of
`RoadOrderThreePlain` and this file.

The main statement is `Bound`: for n ≥ 1 the standard matrices with at most n + 1 rows have order type at most that of the core of Rₙ⁺.

Columns and rows are counted from 0, as in Hunter, *Well-orderedness of the Bashicu matrix system*, arXiv 2307.04606v3, Definition 1.1, which section 1 follows.
-/

namespace LogicUnity.Strength

open Ordinal Relation LogicUnity.OrderThree

set_option autoImplicit false

/-! ## 1. Bashicu's matrices, version 4 -/

/-- A matrix is a finite sequence of columns; `c m` is the entry of the column c in row m. A column has an entry in each row m ∈ ℕ, and only zeros from some row on.
Hunter's arrays have finitely many rows, and he removes the rows of zeros at the bottom. Here such a row is the same as no row. -/
abbrev Matrix := List (ℕ → ℕ)

/-- The entry in column i and row m; 0 if there is no column i. -/
def entry (A : Matrix) (i m : ℕ) : ℕ := A.getD i (fun _ => 0) m

/-- A has at most N rows. -/
def RowsLe (N : ℕ) (A : Matrix) : Prop := ∀ c ∈ A, ∀ m, N ≤ m → c m = 0

/-- i is the last of the columns with property P whose entry in row m is smaller than that of column j. -/
def Last (A : Matrix) (P : ℕ → Prop) (m i j : ℕ) : Prop := IsGreatest {x | P x ∧ entry A x m < entry A j m} i

/-- **Ancestors.** `Anc A (m + 1) i j`: column i is an m-ancestor of column j, that is, its m-parent, or the m-parent of this one, and so on.
The m-parent of j is the last (m−1)-ancestor of j with a smaller entry in row m; for m = 0 it is the last column before j with a smaller entry in row 0. So `Anc A 0 i j` is i < j. -/
def Anc (A : Matrix) : ℕ → ℕ → ℕ → Prop
  | 0 => fun i j => i < j
  | m + 1 => TransGen fun i j => Last A (fun x => Anc A m x j) m i j

/-- Column i is the m-parent of column j. -/
def Parent (A : Matrix) (m i j : ℕ) : Prop := Last A (fun x => Anc A m x j) m i j

/-- Row m is the greatest row in which the last column C has a parent, and column r is this parent. So A = G + B + (C), where G are the first r columns and B begins with column r. -/
def Root (A : Matrix) (m r : ℕ) : Prop := IsGreatest {m | ∃ r, Parent A m r (A.length - 1)} m ∧ Parent A m r (A.length - 1)

open Classical in
/-- The copy Bᵢ of B: in the rows k < m, the columns that are r, or have r as a k-ancestor, are raised by i times the difference of the entries of C and r. -/
noncomputable def copy (A : Matrix) (m r i : ℕ) : Matrix := (List.range (A.length - 1 - r)).map fun j k =>
  entry A (r + j) k + if k < m ∧ (j = 0 ∨ Anc A (k + 1) r (r + j)) then i * (entry A (A.length - 1) k - entry A r k) else 0

/-- **Expansion.** `Expands n A A'` means A' = A[n]. If C has a parent in some row, A[n] = G + B₀ + B₁ + … + Bₙ; if not, A[n] is A without C. For the empty matrix A[n] = A. -/
inductive Expands (n : ℕ) (A : Matrix) : Matrix → Prop
  | noRoot : (∀ m r, ¬ Parent A m r (A.length - 1)) → Expands n A A.dropLast
  | root {m r : ℕ} : Root A m r → Expands n A (A.take r ++ (List.range (n + 1)).flatMap (copy A m r))

/-- (0…0)(1…1)…(k…k) with N rows. -/
def stairs (N k : ℕ) : Matrix := (List.range (k + 1)).map fun i m => if m < N then i else 0

/-- **The standard matrices**: all (0…0)(1…1), with N rows, N ∈ ℕ, and what arises from them by expansions. -/
inductive Standard : Matrix → Prop
  | start (N : ℕ) : Standard (stairs N 1)
  | expand {A A' : Matrix} (n : ℕ) : Standard A → Expands n A A' → Standard A'

/-- **The order**: A' arises from A by one or more expansions, each of a matrix that is not empty. -/
def Below : Matrix → Matrix → Prop := TransGen fun A' A => A ≠ [] ∧ ∃ n, Expands n A A'

/-- The standard matrices with at most N rows, and their order. -/
def Mat (N : ℕ) : Type := {A : Matrix // Standard A ∧ RowsLe N A}

def MatLt (N : ℕ) (A B : Mat N) : Prop := Below A.1 B.1

/-! ## 2. Order types, chains, one more core -/

/-- The relation r on α has order type θ: it is isomorphic to the ordinals below θ. -/
def HasType {α : Type*} (r : α → α → Prop) (θ : Ord) : Prop := Nonempty (r ≃r fun x y : Set.Iio θ => x < y)

/-- **The standard matrices with at most N rows have order type at most that of the set C of ordinals.** -/
def AtMost (N : ℕ) (C : Set Ord) : Prop := ∃ σ κ, HasType (MatLt N) σ ∧ HasType (fun x y : C => x < y) κ ∧ σ ≤ κ

/-- The points g(0) < … < g(L) form a chain of order n: each one is ≤₁, …, ≤ₙ each later one, in Rₙ⁺. -/
def Chain (n L : ℕ) (g : ℕ → Ord) : Prop := ∀ i j, i < j → j ≤ L → g i < g j ∧ ∀ k, 1 ≤ k → k ≤ n → Le n true k (g i) (g j)

/-- The core of Rₙ⁺ when all finite sets are admitted, closed or not: the members of finite sets U such that no other set isomorphic to U lies pointwise below U. -/
def OpenCore (n : ℕ) : Set Ord := {α | ∃ U : Finset Ord, α ∈ U ∧ ∀ f : Ord → Ord, (∀ x ∈ U, ∀ y ∈ U, x < y → f x < f y) →
  (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x + y = z ↔ f x + f y = f z) → (∀ x ∈ U, ∀ y ∈ U, ∀ k, 1 ≤ k → k ≤ n → (Le n true k x y ↔ Le n true k (f x) (f y))) →
  (∀ x ∈ U, f x ≤ x) → ∀ x ∈ U, f x = x}

/-! ## 3. The ordinal 1^∞ (Wilken, *Pure Σ₂-elementarity beyond the core*, 2021, Definitions 2.1, 2.12, 2.17, for τ = 1) -/

/-- Ω₀ = 1, Ωₖ₊₁ = ω_{k+1}, the (k+1)-st uncountable cardinal. -/
noncomputable def Om : ℕ → Ord
  | 0 => 1
  | k + 1 => ω_ ((k : Ord) + 1)

/-- The hull Cⁿₘ(α, β), for given functions ϑ₀, …, ϑₙ₋₁: it contains the ordinals below Ωₘ and below β, and is closed under +, under ϑₖ for m < k < n on arguments below Ωₖ₊₂, and under ϑₘ on
arguments below α. -/
inductive Hull (ϑ : ℕ → Ord → Ord) (n m : ℕ) (α β : Ord) : Ord → Prop
  | small {ξ : Ord} : ξ < Om m → Hull ϑ n m α β ξ
  | low {ξ : Ord} : ξ < β → Hull ϑ n m α β ξ
  | add {ξ η : Ord} : Hull ϑ n m α β ξ → Hull ϑ n m α β η → Hull ϑ n m α β (ξ + η)
  | high {k : ℕ} {ξ : Ord} : m < k → k < n → ξ < Om (k + 2) → Hull ϑ n m α β ξ → Hull ϑ n m α β (ϑ k ξ)
  | self {ξ : Ord} : ξ < α → Hull ϑ n m α β ξ → Hull ϑ n m α β (ϑ m ξ)

/-- ϑ₀, …, ϑₙ₋₁ are Wilken's functions ϑⁿ₀, …, ϑⁿₙ₋₁: ϑₘ(α) is the least ξ < Ωₘ₊₁ such that Cⁿₘ(α, ξ) ∩ Ωₘ₊₁ ⊆ ξ and α ∈ Cⁿₘ(α, ξ), and Ωₘ₊₁ if there is none. -/
def IsTheta (n : ℕ) (ϑ : ℕ → Ord → Ord) : Prop := ∀ m < n, ∀ α,
  IsLeast ({ξ | ξ < Om (m + 1) ∧ (∀ x, Hull ϑ n m α ξ x → x < Om (m + 1) → x < ξ) ∧ Hull ϑ n m α ξ α} ∪ {Om (m + 1)}) (ϑ m α)

/-- ϑ₀(ϑ₁(…ϑₘ₋₁(x)…)). -/
def nest (ϑ : ℕ → Ord → Ord) : ℕ → Ord → Ord
  | 0, x => x
  | m + 1, x => nest ϑ m (ϑ m x)

/-- σ is 1^∞: the supremum of the ordinals ϑⁿ₀(ϑⁿ₁(…ϑⁿₙ₋₁(…ϑⁿₙ₋₁(0)…)…)) over all n ≥ 1 and all numbers k of repetitions of the innermost function. -/
def IsOneInf (σ : Ord) : Prop := (∃ ϑ : ℕ → ℕ → Ord → Ord, ∀ n, IsTheta n (ϑ n)) ∧
  ∀ ϑ : ℕ → ℕ → Ord → Ord, (∀ n, IsTheta n (ϑ n)) → IsLUB {x | ∃ n k, x = nest (ϑ (n + 1)) n ((ϑ (n + 1) n)^[k] 0)} σ

/-! ## 4. The statements -/

/-- A[n] exists and is unique, for each matrix with finitely many rows. -/
def ExpansionUnique : Prop := ∀ N A, RowsLe N A → ∀ n, ∃! A', Expands n A A'

/-- The standard matrices with at most N rows are (0…0)(1…1)…(k…k) with N rows, k ∈ ℕ, and what arises from these by expansions. -/
def FromStairs : Prop := ∀ N A, Standard A ∧ RowsLe N A ↔ ∃ k, A = stairs N k ∨ Below A (stairs N k)

/-- The standard matrices with at most N rows are well-ordered, and so is each core; the order types are unique, and those of the cores are ordinals of the first universe. -/
def Types : Prop := (∀ N, ∃! σ, HasType (MatLt N) σ) ∧ ∀ n, ∀ C ∈ [Core n true, CovCore n true, LeastCore n true], ∃! κ, HasType (fun x y : C => x < y) κ

/-- **The bound.** For n ≥ 1 the standard matrices with at most n + 1 rows have order type at most that of the core of Rₙ⁺, by isomorphisms as in Carlson 2009, Definition 2.6. -/
def Bound : Prop := ∀ n, 1 ≤ n → AtMost (n + 1) (Core n true)

/-- The same for the core by coverings, a subset of the core. -/
def BoundCov : Prop := ∀ n, 1 ≤ n → AtMost (n + 1) (CovCore n true)

/-- The same for the core by sets that lie below all their copies, as in Wilken 2020: proved for n = 2 and n = 3 only. -/
def BoundLeast : Prop := ∀ n, n = 2 ∨ n = 3 → AtMost (n + 1) (LeastCore n true)

/-- **Chains suffice.** If a set C of ordinals contains a chain of order n of each finite length, then each Λ above all members of C is at least the order type of the matrices with at most
n + 1 rows. Nothing else about C is used. -/
def BoundChains : Prop := ∀ n, 1 ≤ n → ∀ (C : Set Ord) (Λ : Ord), (∀ L, ∃ g, Chain n L g ∧ ∀ i ≤ L, g i ∈ C) → (∀ x ∈ C, x < Λ) → ∃ σ, HasType (MatLt (n + 1)) σ ∧ σ ≤ Λ

/-- Each form of the core contains chains of each finite length; for `LeastCore` this is proved for n = 2 and n = 3 only. -/
def ChainsInCores : Prop := (∀ n, 1 ≤ n → ∀ C ∈ [Core n true, CovCore n true, OpenCore n], ∀ L, ∃ g, Chain n L g ∧ ∀ i ≤ L, g i ∈ C) ∧
  ∀ n, n = 2 ∨ n = 3 → ∀ L, ∃ g, Chain n L g ∧ ∀ i ≤ L, g i ∈ LeastCore n true

/-- **The core lies below the chains**, n = 2 and n = 3: for each point x of the core there is an L such that x is below the last but one point of each chain with L + 2 points.
So an ordinal Λ is above all points of the core exactly if there are chains of each finite length below Λ. -/
def CoreBelowChains : Prop := ∀ n, n = 2 ∨ n = 3 → (∀ x ∈ Core n true, ∃ L, ∀ g, Chain n (L + 1) g → x < g L) ∧
  ∀ Λ, (∀ x ∈ Core n true, x < Λ) ↔ ∀ L, ∃ g, Chain n L g ∧ ∀ i ≤ L, g i < Λ

/-- **The standard matrices with at most two rows have order type 1^∞.** -/
def TwoRows : Prop := ∃ σ, HasType (MatLt 2) σ ∧ IsOneInf σ

/-- **All statements of this file.** -/
def Results : Prop := ExpansionUnique ∧ FromStairs ∧ Types ∧ Bound ∧ BoundCov ∧ BoundLeast ∧ BoundChains ∧ ChainsInCores ∧ CoreBelowChains ∧ TwoRows

end LogicUnity.Strength
