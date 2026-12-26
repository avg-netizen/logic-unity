-- Origin: logic-lineages, module Proofs.N61.II3Reduction; 1 of 74 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.Minima

/-! (Text of the whole file in the library; not everything it names is kept here.)
 The exact II-3 target reduces to computable comparison of explicit canonical minima. -/

namespace Proofs.N61

open Classical Ordinal OriginalProblems.Patterns Proofs.N27

def canonicalRange (n : ℕ) : Set Ord := canonicalValue n '' {c | pattern n c}

end Proofs.N61
