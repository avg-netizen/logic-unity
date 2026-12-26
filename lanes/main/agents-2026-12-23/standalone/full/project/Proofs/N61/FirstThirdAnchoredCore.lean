-- Origin: logic-lineages, module Proofs.N61.FirstThirdAnchoredCore; 4 of 124 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Proofs.N61.CoreExtraction

/-! # FirstThirdAnchoredCore

1 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`LeastSignedBelow`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

def LeastSignedBelow (S : Rows) (θ : Ord) : Prop :=
  ∀ m (f : Fin m→Ord), StrictMono f →
    ∃ g : Fin m→Ord, StrictMono g ∧ (∀ i, g i<θ) ∧
      signedDiagram S 2 false g=signedDiagram S 2 false f ∧ g≤f

end Proofs.N61
