import LogicUnity.Lanes.AstraC4.RegularMiddleBalanceKernel

namespace LogicUnity.Lanes.AstraC4.RegularMiddlePacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 RegularMiddleRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def packed0 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[0]!))
theorem packed0_eq : packedChunk chunks[0]! = packed0 := by decide +kernel

def packed1 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[1]!))
theorem packed1_eq : packedChunk chunks[1]! = packed1 := by decide +kernel

def packed2 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[2]!))
theorem packed2_eq : packedChunk chunks[2]! = packed2 := by decide +kernel

def packed3 : List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[3]!))
theorem packed3_eq : packedChunk chunks[3]! = packed3 := by decide +kernel

end LogicUnity.Lanes.AstraC4.RegularMiddlePacked
