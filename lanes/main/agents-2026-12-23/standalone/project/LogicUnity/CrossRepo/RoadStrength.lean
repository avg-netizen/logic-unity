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

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Patterns of order N against matrices with N rows

`κ_N = canonicalAnswer N` is the order type of the values of the pure patterns of order `N`, `τ_N = type (StdLt N)` that of
the standard matrices with `N` rows; `τ_N ≤ κ_N` is `type_std_le`.

* `exists_matrix`: every pattern of order `N` is the pattern of ancestors of a matrix with `N` rows, standard or not: the
  entry in row `r` is the number of points that are `≤ᵣ₊₁` this one. So the values are those of all matrices (`exists_val`).
* **`answer_eq_iff`**: `κ_N = τ_N` iff for each `k` the number of the value of `(0…0)(1…1)…(k…k)` is less than `τ_N`.
* `exact_label`, `label_lt`, `label_order`: for three rows each matrix has a least stable label, it is an exact copy of its pattern of
  ancestors, and on standard matrices its last value follows the order of the matrices.
-/

namespace LogicUnity.CrossRepo.RoadStrength

open Classical OriginalProblems.Patterns Ordinal

open Proofs.N61

variable {N c k r i j l x : ℕ}

/-! ### Three rows: the least stable label is an exact copy -/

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
