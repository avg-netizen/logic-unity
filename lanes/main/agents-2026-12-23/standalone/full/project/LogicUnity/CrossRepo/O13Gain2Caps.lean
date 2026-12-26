-- Origin: logic-unity, module LogicUnity.CrossRepo.O13Gain2Caps; 1 of 210 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import LogicUnity.CrossRepo.O6Gain2Trace

/-! # O13Gain2Caps

1 of the 29 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.O13Gain2:
`bill`.
-/

namespace LogicUnity.CrossRepo.O13Gain2

open Ordinal Order O6Gain2

open scoped Ordinal

variable {α β : Type} {p q t w : O}

noncomputable def bill (v t : O) := v+ω^t

end LogicUnity.CrossRepo.O13Gain2
