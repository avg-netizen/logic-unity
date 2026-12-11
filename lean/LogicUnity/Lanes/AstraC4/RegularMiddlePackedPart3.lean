import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart2

namespace LogicUnity.Lanes.AstraC4.RegularMiddlePacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 RegularMiddleRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def packed12 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[12]!))
theorem packed12_eq : packedChunk chunks[12]! = packed12 := by decide +kernel

def packed13 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[13]!))
theorem packed13_eq : packedChunk chunks[13]! = packed13 := by decide +kernel

def packed14 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[14]!))
theorem packed14_eq : packedChunk chunks[14]! = packed14 := by decide +kernel

def packed15 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[15]!))
theorem packed15_eq : packedChunk chunks[15]! = packed15 := by decide +kernel

end LogicUnity.Lanes.AstraC4.RegularMiddlePacked
