import Mathlib.Data.List.Basic
import Mathlib.Logic.Relation

/-! Matrices given by their parents, and their expansion. A column is the list of its
parents in rows 0, 1, …; the empty list is a zero column. -/
namespace LogicUnity.CrossRepo.ParentMatrix

abbrev Col := List ℕ
abbrev Mat := List Col

/-- The parent of column `j` in row `r`. -/
def par (P : Mat) (r j : ℕ) : Option ℕ := (P.getD j [])[r]?

/-- Proper ancestors in row `r`: `Anc P r p j` says that `p` is an ancestor of `j`. -/
def Anc (P : Mat) (r : ℕ) : ℕ → ℕ → Prop := Relation.TransGen (fun p j => par P r j = some p)

def Leftward (P : Mat) : Prop := ∀ r j p, par P r j = some p → p < j
def Nested (P : Mat) : Prop := ∀ r j p, par P (r + 1) j = some p → Anc P r p j

structure Good (P : Mat) : Prop where
  left : Leftward P
  nest : Nested P

/-- Parents from `c` on move by `e`. -/
def sh (c e p : ℕ) : ℕ := if p < c then p else p + e

/-- One copy of the block `c, …, |S|-1` (the copy with number `i`, from 0): its first column takes the
rows below the control row from the last column `L`, the others from column `c`. -/
def copyBlock (S : Mat) (L : Col) (c i : ℕ) : Mat :=
  (L.dropLast.map (sh c (i * (S.length - c))) ++ (S.getD c []).drop (L.length - 1)) ::
    (S.drop (c + 1)).map (List.map (sh c ((i + 1) * (S.length - c))))

/-- `S ++ [L]` with control `c` (the last entry of `L`), expanded with index `n`. -/
def expandAt (S : Mat) (L : Col) (c n : ℕ) : Mat :=
  S ++ (List.range n).flatMap (copyBlock S L c)

/-- The expansion `P[n]`. -/
def expand (P : Mat) (n : ℕ) : Mat :=
  match P.getLast? with
  | none => []
  | some L => match L.getLast? with
    | none => P.dropLast
    | some c => expandAt P.dropLast L c n

/-- `Expands Q P`: `Q` is an expansion of the nonempty matrix `P`. -/
def Expands (Q P : Mat) : Prop := P ≠ [] ∧ ∃ n, Q = expand P n

/-- The expansions that Qi's calls carry out on the tape of a matrix. `Call Q P`: `P` calls `Q`. -/
inductive Call : Mat → Mat → Prop
  | zero (S : Mat) : Call S (S ++ [[]])
  | one (S : Mat) (c m : ℕ) : Call (expandAt S [c] c (2 ^ (m + 1) - 1)) (S ++ [[c]])
  | high (S : Mat) (L : Col) (c : ℕ) : 2 ≤ L.length → L.getLast? = some c →
      Call (expandAt S L c 1) (S ++ [L])

/-- What the tapes give: no good matrix has an infinite path of calls. -/
def CallsEnd : Prop := ∀ P, Good P → Acc Call P

/-- What is wanted: no good matrix has an infinite path of expansions. -/
def ExpansionsEnd : Prop := ∀ P, Good P → Acc Expands P

@[simp] theorem expand_nil (n : ℕ) : expand [] n = [] := rfl

@[simp] theorem expand_zero (S : Mat) (n : ℕ) : expand (S ++ [[]]) n = S := by
  simp [expand]

theorem expand_append {S : Mat} {L : Col} {c : ℕ} (h : L.getLast? = some c) (n : ℕ) :
    expand (S ++ [L]) n = expandAt S L c n := by
  simp [expand, h]

theorem Call.expands {Q P : Mat} (h : Call Q P) : Expands Q P := by
  cases h with
  | zero => exact ⟨by simp, 0, (expand_zero _ 0).symm⟩
  | one S c m => exact ⟨by simp, _, (expand_append rfl _).symm⟩
  | high S L c _ e => exact ⟨by simp, 1, (expand_append e 1).symm⟩

/-- The seeds `(0^K)(1^K)` and the matrices generated from them. -/
def seed (K : ℕ) : Mat := [[], List.replicate K 0]
def Standard (P : Mat) : Prop := ∃ K, Relation.ReflTransGen (fun P Q => Expands Q P) (seed K) P

example : expand [[], [0, 0, 0]] 3 = [[], [0, 0], [1, 1], [2, 2]] := by decide
example : expand [[], [0, 0], [1, 1], [0, 0]] 2 =
    [[], [0, 0], [1, 1], [0], [3, 3], [4, 4], [3], [6, 6], [7, 7]] := by decide

end LogicUnity.CrossRepo.ParentMatrix
