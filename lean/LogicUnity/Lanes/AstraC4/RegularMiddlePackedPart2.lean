import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart1

namespace LogicUnity.Lanes.AstraC4.RegularMiddlePacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 RegularMiddleRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def packed8 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[8]!))
theorem packed8_eq : packedChunk chunks[8]! = packed8 := by decide +kernel

def packed9 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[9]!))
theorem packed9_eq : packedChunk chunks[9]! = packed9 := by decide +kernel

def packed10 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[10]!))
theorem packed10_eq : packedChunk chunks[10]! = packed10 := by decide +kernel

def packed11 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[11]!))
theorem packed11_eq : packedChunk chunks[11]! = packed11 := by decide +kernel

end LogicUnity.Lanes.AstraC4.RegularMiddlePacked
