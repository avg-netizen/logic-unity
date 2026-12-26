-- Origin: logic-lineages, module Proofs.N61.PureInitial; 1 of 213 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import OriginalProblems.Patterns

/-! # PureInitial

1 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`PureCut`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

noncomputable abbrev PureCut : Ord := (ω : Ord)^ω

end Proofs.N61
