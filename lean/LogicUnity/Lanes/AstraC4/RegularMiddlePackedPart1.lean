import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart0

namespace LogicUnity.Lanes.AstraC4.RegularMiddlePacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 RegularMiddleRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def packed4 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[4]!))
theorem packed4_eq : packedChunk chunks[4]! = packed4 := by decide +kernel

def packed5 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[5]!))
theorem packed5_eq : packedChunk chunks[5]! = packed5 := by decide +kernel

def packed6 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[6]!))
theorem packed6_eq : packedChunk chunks[6]! = packed6 := by decide +kernel

def packed7 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[7]!))
theorem packed7_eq : packedChunk chunks[7]! = packed7 := by decide +kernel

end LogicUnity.Lanes.AstraC4.RegularMiddlePacked
