import LogicUnity.Lanes.AstraA6.FirstLimitStable

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA.Raw LogicUnity.Lanes.OpusA6

/-- Replace the first row with the header and translate every remaining address,
including those in the final row. -/
def headerShift (c : ℕ) (h p : Pat) : Pat :=
  h ++ (p.drop 1).map (relRow c false)

end LogicUnity.Lanes.AstraA6
