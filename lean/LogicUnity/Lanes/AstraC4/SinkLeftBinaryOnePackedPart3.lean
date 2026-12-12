import LogicUnity.Lanes.AstraC4.SinkLeftBinaryOnePackedPart2

namespace LogicUnity.Lanes.AstraC4.SinkLeftBinaryOnePacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SinkLeftBinaryOneRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def packed12 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[12]!))
theorem packed12_eq : packedChunk chunks[12]! = packed12 := by decide +kernel

def packed13 : List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[13]!))
theorem packed13_eq : packedChunk chunks[13]! = packed13 := by decide +kernel


end LogicUnity.Lanes.AstraC4.SinkLeftBinaryOnePacked
