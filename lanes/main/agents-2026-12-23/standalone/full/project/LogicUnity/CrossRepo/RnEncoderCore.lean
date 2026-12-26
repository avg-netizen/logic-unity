-- Origin: logic-unity, module LogicUnity.CrossRepo.RnEncoderCore; 2 of 250 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnCanonicalValueLimit

/-! # RnEncoderCore

1 of the 21 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnEncoderCore:
`idx_lt`.
-/

namespace LogicUnity.CrossRepo.RnEncoderCore

open OriginalProblems.Patterns Ordinal Proofs.N61

open LogicUnity.CrossRepo.RnCanonicalValueLimit

theorem idx_lt {n : ℕ} (a b : canonicalRange n) : valueIndex a < valueIndex b ↔ a < b :=
  valueIndex_lt_iff a b

end LogicUnity.CrossRepo.RnEncoderCore
