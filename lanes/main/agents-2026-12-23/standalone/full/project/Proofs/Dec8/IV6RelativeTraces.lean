-- Origin: logic-lineages, module Proofs.Dec8.IV6RelativeTraces; 2 of 134 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6ShortTerminal

/-! # IV6RelativeTraces

1 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`MarkerClosed`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

set_option maxHeartbeats 4500000

def MarkerClosed (a c : Ord) : Prop :=
  ∀ s : Ord, a < (ω : Ord)^s → (ω : Ord)^s ≤ c → (ω : Ord)^s+trailingPower s ≤ c

end Proofs.Dec8
