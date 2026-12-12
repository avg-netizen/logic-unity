import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart8

namespace LogicUnity.Lanes.AstraC4.RegularMiddlePacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 RegularMiddleRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def packed36 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[36]!))
theorem packed36_eq : packedChunk chunks[36]! = packed36 := by decide +kernel

def packed37 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[37]!))
theorem packed37_eq : packedChunk chunks[37]! = packed37 := by decide +kernel

end LogicUnity.Lanes.AstraC4.RegularMiddlePacked
