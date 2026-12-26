-- Origin: logic-unity, module LogicUnity.CrossRepo.AnswerCoreChainFixed; 3 of 93 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.DotWilkenHeightUniformChainIndex

/-! # AnswerCoreChainFixed

1 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.AnswerCoreChainFixed:
`nativeChainIndex_strictMono`.
-/

namespace LogicUnity.CrossRepo.AnswerCoreChainFixed

open Ordinal

open scoped Ordinal

open LogicUnity.CrossRepo.DotWilkenHeight OriginalProblems.Patterns

open DotAnswerCoreWall (O A)

open RnKappaRecursion RnCanonicalValueLimit RnChainVeblenCube

open Alexander313.Carlson (coreBound)

theorem nativeChainIndex_strictMono : StrictMono nativeChainIndex :=
  strictMono_nat_of_lt_succ fun n =>
    (valueIndex_lt_iff _ _).2 (HeightChainReachUpsilon.chainValue_lt_succ n)

end LogicUnity.CrossRepo.AnswerCoreChainFixed
