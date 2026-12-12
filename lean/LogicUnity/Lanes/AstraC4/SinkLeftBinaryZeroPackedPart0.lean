import LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroKernel

namespace LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SinkLeftBinaryZeroRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def packed0 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[0]!))
theorem packed0_eq : packedChunk chunks[0]! = packed0 := by decide +kernel

def packed1 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[1]!))
theorem packed1_eq : packedChunk chunks[1]! = packed1 := by decide +kernel

def packed2 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[2]!))
theorem packed2_eq : packedChunk chunks[2]! = packed2 := by decide +kernel

def packed3 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[3]!))
theorem packed3_eq : packedChunk chunks[3]! = packed3 := by decide +kernel


end LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPacked
