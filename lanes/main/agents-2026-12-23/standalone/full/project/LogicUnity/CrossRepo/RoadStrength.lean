-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadStrength; 6 of 301 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import Proofs.N61.Reflection

/-! # RoadStrength

1 of the 29 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadStrength:
`exists_chain`.
-/

namespace LogicUnity.CrossRepo.RoadStrength

open Classical OriginalProblems.Patterns Ordinal

open Proofs.N61

variable {N c k r i j l x : ℕ}

section Three

variable {R : Rows} {f g : ℕ → Ord}

theorem exists_chain (hR : presents (· ≤ 3) false R) : ∃ e : ℕ → Ord, StrictMono e ∧ ∀ k, 1 ≤ k → k ≤ 3 → ∀ i j, i < j → R k (e i) (e j) := by
  choose u u1 u2 using exists_reflecting_above R (· ≤ 3) false
  let e : ℕ → Ord := fun i => Nat.rec (u 0) (fun _ x => u x) i
  have lt : StrictMono e := strictMono_nat_of_lt_succ fun i => u1 (e i)
  have cl : ∀ i, WitnessClosed R (· ≤ 3) false (e i) := fun i => by cases i <;> exact u2 _
  exact ⟨e, lt, fun k k1 k3 i j h => presenting_row_of_closed hR (lt h).le (cl i) (cl j) k1 k3⟩

end Three

end LogicUnity.CrossRepo.RoadStrength
