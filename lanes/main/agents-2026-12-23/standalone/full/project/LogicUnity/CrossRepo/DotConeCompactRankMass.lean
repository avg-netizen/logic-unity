-- Origin: logic-unity, module LogicUnity.CrossRepo.DotConeCompactRankMass; 6 of 119 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotConeOwnerCompositionDialog

/-! # DotConeCompactRankMass

2 of the 17 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotConeCompactRank:
`height`.
-/

namespace LogicUnity.CrossRepo.DotConeCompactRank

open Ordinal Order

open DotConeOwnerComposition (Tree)

private abbrev O := Ordinal.{0}

noncomputable def height : Tree [] → O
  | .z => 0
  | .s t => height t+1
  | .lim t => ⨆ n, height (t (n+1))
  | .ask i _ => Fin.elim0 i

end LogicUnity.CrossRepo.DotConeCompactRank
