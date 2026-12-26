-- Origin: logic-unity, module LogicUnity.CrossRepo.RnGapReduction; 7 of 144 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import Mathlib.SetTheory.Ordinal.Notation
import LogicUnity.CrossRepo.RnInitialReduct
import LogicUnity.CrossRepo.RnSemanticPresentation

/-! # RnGapReduction

1 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnGapReduction:
`first_iff_pureR1_upto`.
-/

namespace LogicUnity.CrossRepo.RnGapReduction

open Ordinal OriginalProblems.Patterns

open LogicUnity.CrossRepo.RnCorrespondenceCap

open LogicUnity.CrossRepo.RnExtentGap

open LogicUnity.CrossRepo.RnInitialReduct

open LogicUnity.CrossRepo.RnSemanticPresentation

/-- The initial row-1 reduct agrees with the calculator's actual semantic
pure-R₁ relation, including the threshold endpoint. -/
theorem first_iff_pureR1_upto {rows : Rows} {T : Ord}
    (hR : presents (· ≤ 2) false rows) (hT : PairTargetsAbove rows T)
    (b : Ord) (hb : b ≤ T) (a : Ord) :
    rows 1 a b ↔ R1Calculator.PureR1.R1 a b :=
  (first_agreement_canon hR hT b hb a).trans (canonical_first_iff a b)

end LogicUnity.CrossRepo.RnGapReduction
