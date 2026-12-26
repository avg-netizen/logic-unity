-- Origin: logic-unity, module LogicUnity.Lanes.AstraA3.Syntax; 7 of 129 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic

/-! # Syntax

2 of the 20 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.Lanes.AstraA3:
`Zone`, `Zone.under`.
-/

namespace LogicUnity.Lanes.AstraA3

/-- Five syntactic positions. Only items under an ordinary nonroot node admit units. -/
inductive Zone
  | roots | kids | items | forest | body
  deriving DecidableEq, Repr

def Zone.under : Zone → Zone
  | .roots => .kids
  | _ => .items

end LogicUnity.Lanes.AstraA3
