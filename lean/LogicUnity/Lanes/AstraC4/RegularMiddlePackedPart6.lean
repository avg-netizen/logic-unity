import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart5

namespace LogicUnity.Lanes.AstraC4.RegularMiddlePacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 RegularMiddleRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def packed24 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[24]!))
theorem packed24_eq : packedChunk chunks[24]! = packed24 := by decide +kernel

def packed25 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[25]!))
theorem packed25_eq : packedChunk chunks[25]! = packed25 := by decide +kernel

def packed26 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[26]!))
theorem packed26_eq : packedChunk chunks[26]! = packed26 := by decide +kernel

def packed27 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[27]!))
theorem packed27_eq : packedChunk chunks[27]! = packed27 := by decide +kernel

end LogicUnity.Lanes.AstraC4.RegularMiddlePacked
