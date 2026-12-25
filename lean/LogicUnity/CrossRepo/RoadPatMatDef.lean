import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Bashicu matrices with N rows: the definitions

BM4, after Hunter (arXiv 2307.04606v3, Def. 1.1). Rows are counted from 0. An array is a function
`a : ℕ → ℕ → ℕ` (column, row); a matrix with `N` rows is a list of columns `Fin N → ℕ`, read through `ent`.

* `Par a m i j`: column `i` is the `m`-parent of column `j`: the last column before `j` with a smaller entry in
  row `m` among the `(m-1)`-ancestors of `j` (among all columns before `j` for `m = 0`).
* `Anc a k i j`: `i` is a `(k-1)`-ancestor of `j` (`k` = number of rows used); `Anc a 0` is `i < j`. The defining
  clause is a direct test; that `Anc a (m+1)` is the transitive closure of `Par a m`, which is Hunter's
  definition, is proved in `RoadPatMatAnc`.
* `root`: the greatest row `m₀` in which the last column has a parent, with this parent `r` (the bad root).
* `Ex a r L m₀`: the first `r` columns, then all copies of the columns `r, …, L-1`; `expand A n` is its beginning
  with the copies `0, …, n`, and `A` without its last column if there is no root.
* `Std N`: the matrices reached by expansions from the chains `(0…0)(1…1)…(k…k)`; `Lt`: reached by at least one
  expansion.
-/

namespace LogicUnity.CrossRepo.PatMat

/-- `i` is an ancestor of `j` for the first `k` rows. -/
def Anc (a : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, i, j => i < j
  | k + 1, i, j => Anc a k i j ∧ a i k < a j k ∧ ∀ x < j, i < x → Anc a k x j → a i k < a x k

instance decAnc (a : ℕ → ℕ → ℕ) : ∀ k i j, Decidable (Anc a k i j)
  | 0, i, j => inferInstanceAs (Decidable (i < j))
  | k + 1, i, j =>
    have := decAnc a k
    inferInstanceAs (Decidable (Anc a k i j ∧ a i k < a j k ∧
      ∀ x < j, i < x → Anc a k x j → a i k < a x k))

/-- `i` is the `m`-parent of `j`. -/
def Par (a : ℕ → ℕ → ℕ) (m i j : ℕ) : Prop :=
  Anc a m i j ∧ a i m < a j m ∧ ∀ x < j, i < x → Anc a m x j → a j m ≤ a x m

instance decPar (a : ℕ → ℕ → ℕ) (m i j : ℕ) : Decidable (Par a m i j) :=
  inferInstanceAs (Decidable (Anc a m i j ∧ a i m < a j m ∧ ∀ x < j, i < x → Anc a m x j → a j m ≤ a x m))

/-- The greatest row below `N` in which column `L` has a parent, and this parent. -/
def root (a : ℕ → ℕ → ℕ) (L : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | m + 1 => match (List.range L).find? (fun i => decide (Par a m i L)) with
    | some r => some (m, r)
    | none => root a L m

/-- The columns before `r`, then all copies of the columns `r, …, L-1`. -/
def Ex (a : ℕ → ℕ → ℕ) (r L m₀ p m : ℕ) : ℕ :=
  if p < r then a p m else
    a (r + (p - r) % (L - r)) m +
      if m < m₀ ∧ ((p - r) % (L - r) = 0 ∨ Anc a (m + 1) r (r + (p - r) % (L - r)))
      then (p - r) / (L - r) * (a L m - a r m) else 0

/-- Matrices with `N` rows, as lists of columns. -/
abbrev Mx (N : ℕ) := List (Fin N → ℕ)

/-- Entry of column `p` in row `m`; 0 outside. -/
def ent {N : ℕ} (A : Mx N) (p m : ℕ) : ℕ := if h : m < N then A.getD p (fun _ => 0) ⟨m, h⟩ else 0

/-- `A[n]`. -/
def expand {N : ℕ} (A : Mx N) (n : ℕ) : Mx N :=
  match root (ent A) (A.length - 1) N with
  | none => A.dropLast
  | some (m₀, r) => (List.range (r + (n + 1) * (A.length - 1 - r))).map
      (fun p (m : Fin N) => Ex (ent A) r (A.length - 1) m₀ p m)

/-- `(0…0)(1…1)…(k…k)`. -/
def chain (N k : ℕ) : Mx N := (List.range (k + 1)).map (fun p _ => p)

/-- The standard matrices with `N` rows. -/
inductive Std (N : ℕ) : Mx N → Prop
  | chain (k : ℕ) : Std N (chain N k)
  | expand {A : Mx N} (n : ℕ) : Std N A → Std N (expand A n)

/-- `A` is an expansion of `B`. -/
def Red {N : ℕ} (A B : Mx N) : Prop := B ≠ [] ∧ ∃ n, A = expand B n

/-- `A` is reached from `B` by one or more expansions. -/
def Lt {N : ℕ} : Mx N → Mx N → Prop := Relation.TransGen Red

/-- Writing for tests. -/
def show' {N : ℕ} (A : Mx N) : List (List ℕ) := A.map List.ofFn

/-! Tests in the kernel. -/
example : show' (expand (chain 2 1) 2) = [[0, 0], [1, 0], [2, 0]] := by decide
example : show' (expand (chain 3 1) 2) = [[0, 0, 0], [1, 1, 0], [2, 2, 0]] := by decide
example : show' (expand (chain 2 2) 1) = [[0, 0], [1, 1], [2, 1]] := by decide

end LogicUnity.CrossRepo.PatMat
