-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadPatMatDef; 47 of 95 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib.Tactic

/-! # RoadPatMatDef

13 of the 14 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.PatMat:
`Anc`, `decAnc`, `Par`, `decPar`, `root`, `Ex`, `Mx`, `ent`, `expand`, `chain`, `Std`, `Red`, `Lt`.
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

end LogicUnity.CrossRepo.PatMat
