import LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPackedPart0

namespace LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SinkLeftBinaryZeroRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def packed4 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[4]!))
theorem packed4_eq : packedChunk chunks[4]! = packed4 := by decide +kernel

def packed5 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[5]!))
theorem packed5_eq : packedChunk chunks[5]! = packed5 := by decide +kernel

def packed6 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[6]!))
theorem packed6_eq : packedChunk chunks[6]! = packed6 := by decide +kernel

def packed7 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[7]!))
theorem packed7_eq : packedChunk chunks[7]! = packed7 := by decide +kernel


end LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPacked
