-- Origin: logic-unity, module LogicUnity.CrossRepo.DotConeCompactRankEndpoint; 3 of 48 lines, cut by cut.py.
-- Author: Dot (producer in our notes).
import LogicUnity.CrossRepo.DotConeCompactRankGain
import LogicUnity.CrossRepo.DotConeCompactRankMass

/-! # DotConeCompactRankEndpoint

3 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotConeCompactRank:
`fundamentalTree`, `Bheight`.
-/

namespace LogicUnity.CrossRepo.DotConeCompactRank

open Ordinal

private abbrev O := Ordinal.{0}

def fundamentalTree (m : ℕ) := compactTree (2^(m+1))

noncomputable def Bheight : O := ⨆ m,height (fundamentalTree m)

end LogicUnity.CrossRepo.DotConeCompactRank
