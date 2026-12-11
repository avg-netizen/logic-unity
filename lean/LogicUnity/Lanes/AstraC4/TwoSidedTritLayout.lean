import LogicUnity.Lanes.AstraC4.PaddedBitModel

/-! Marked binary prefixes between two ternary digits. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

/-- The first trit precedes the binary prefix and the second follows it. -/
def twoSidedTritPadWord (e : PadPoint) : List Sym :=
  [.lmark] ++ (e.trits.take 1).map tritSym ++ binWord e.prefixBits ++
    (e.trits.drop 1).map tritSym ++ binWord e.tailBits ++ [.rmark]

/-- A lower pair of trits consists of zero and one. -/
def lowerTrit (a : Fin 3) : Bool := decide (a.val ≤ 1)

/-- An upper pair of trits consists of one and two. -/
def upperTrit (a : Fin 3) : Bool := decide (1 ≤ a.val)

def twoSidedTritAllowed (left right : Fin 3 → Bool) : List (Fin 3) → Bool
  | [a, b] => left a && right b
  | _ => false

end LogicUnity.Lanes.AstraC4
