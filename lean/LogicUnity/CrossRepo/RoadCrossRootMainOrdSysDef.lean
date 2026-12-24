import Mathlib.SetTheory.Ordinal.Principal

/-!
# Finite systems of facts about unknown ordinals

An atom is x < y, x + y = z, x·ω^(ω^j) = y for a given number j, or x = 1, with variables x, y, z. A system is a finite list of atoms, each with a sign: it has to be true,
or it has to be false. x = y can be said by two negations. All operations are those of `Ordinal` in mathlib. Products x·y = z with unknown x and y are not admitted: the
natural numbers are the x with 1 + x = x + 1, so with such products every polynomial equation in natural numbers would be a system.
-/

namespace LogicUnity.CrossRepo.OrdSys
open Ordinal

universe u

/-- **The atoms.** Variables are numbers. -/
inductive Atom
  | lt (a b : ℕ)
  | add (a b c : ℕ)
  | mul (j a b : ℕ)
  | one (a : ℕ)
  deriving DecidableEq

/-- The atom is true of the ordinals x. -/
def Atom.holds (x : ℕ → Ordinal.{u}) : Atom → Prop
  | .lt a b => x a < x b
  | .add a b c => x a + x b = x c
  | .mul j a b => x a * ω ^ (ω ^ j : Ordinal.{u}) = x b
  | .one a => x a = 1

/-- **A system**: atoms with signs. -/
abbrev Sys : Type := List (Atom × Bool)

/-- **x is a solution of S.** -/
def Sol (S : Sys) (x : ℕ → Ordinal.{u}) : Prop := ∀ f ∈ S, f.1.holds x ↔ f.2 = true

/-- The numbers j in S are at most J. -/
def Upto (S : Sys) (J : ℕ) : Prop := ∀ j a b s, (Atom.mul j a b, s) ∈ S → j ≤ J

/-- The ordinal of a list of lists of numbers: [[k₁, k₂, …], …] stands for ω^(ω^k₁ + ω^k₂ + …) + …. -/
noncomputable def num (L : List (List ℕ)) : Ordinal.{u} := (L.map fun l => ω ^ (l.map fun k => (ω : Ordinal.{u}) ^ k).sum).sum

/-- A list of such lists, as values of the variables 0, 1, 2, …; the other variables get 0. -/
noncomputable def vals (v : List (List (List ℕ))) (a : ℕ) : Ordinal.{u} := num (v.getD a [])

end LogicUnity.CrossRepo.OrdSys
