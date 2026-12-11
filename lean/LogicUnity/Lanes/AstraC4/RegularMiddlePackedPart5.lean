import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart4

namespace LogicUnity.Lanes.AstraC4.RegularMiddlePacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 RegularMiddleRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def packed20 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[20]!))
theorem packed20_eq : packedChunk chunks[20]! = packed20 := by decide +kernel

def packed21 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[21]!))
theorem packed21_eq : packedChunk chunks[21]! = packed21 := by decide +kernel

def packed22 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[22]!))
theorem packed22_eq : packedChunk chunks[22]! = packed22 := by decide +kernel

def packed23 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[23]!))
theorem packed23_eq : packedChunk chunks[23]! = packed23 := by decide +kernel

end LogicUnity.Lanes.AstraC4.RegularMiddlePacked
