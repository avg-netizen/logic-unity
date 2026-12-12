import LogicUnity.Lanes.AstraC4.RegularMiddleSharedData

namespace LogicUnity.Lanes.AstraC4

/-- The trit alphabet used when binary zero is the only singular minor. -/
def zeroOneTrits (c : Fin 3) : Bool := decide (c ≠ 2)
/-- The trit alphabet used when binary one is the only singular minor. -/
def oneTwoTrits (c : Fin 3) : Bool := decide (c ≠ 0)

end LogicUnity.Lanes.AstraC4
