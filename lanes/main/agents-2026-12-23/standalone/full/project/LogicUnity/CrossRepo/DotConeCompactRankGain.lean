-- Origin: logic-unity, module LogicUnity.CrossRepo.DotConeCompactRankGain; 9 of 47 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotConeOwnerCompositionPending

/-! # DotConeCompactRankGain

3 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotConeCompactRank:
`G0`, `R0`, `compactTree`.
-/

namespace LogicUnity.CrossRepo.DotConeCompactRank

open Ordinal

open DotConeForest (Term Items)

open DotConeOwnerComposition (Tree Config Ready Value OfForm pendingExact)

def G0 : Config [] where
  form i := Fin.elim0 i
  represented i := Fin.elim0 i

def R0 : Ready G0 where
  wellTyped i := Fin.elim0 i
  liftReply i := Fin.elim0 i
  capture i := Fin.elim0 i

def compactTree (n : ℕ) : Tree [] :=
  pendingExact n R0 none (DotConeOwnerComposition.bounded_none 0) .z

end LogicUnity.CrossRepo.DotConeCompactRank
