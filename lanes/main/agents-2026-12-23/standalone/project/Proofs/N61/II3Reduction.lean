-- Origin: logic-lineages, module Proofs.N61.II3Reduction; 1 of 74 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.Minima

/-! # II3Reduction

1 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`canonicalRange`.
-/

namespace Proofs.N61

open Classical Ordinal OriginalProblems.Patterns Proofs.N27

def canonicalRange (n : ℕ) : Set Ord := canonicalValue n '' {c | pattern n c}

end Proofs.N61
