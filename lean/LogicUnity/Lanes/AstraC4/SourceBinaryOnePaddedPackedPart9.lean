import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedPackedPart8

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def packed36 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[36]!))
theorem packed36_eq : packedChunk chunks[36]! = packed36 := by decide +kernel

def packed37 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[37]!))
theorem packed37_eq : packedChunk chunks[37]! = packed37 := by decide +kernel

def packed38 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[38]!))
theorem packed38_eq : packedChunk chunks[38]! = packed38 := by decide +kernel

def packed39 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[39]!))
theorem packed39_eq : packedChunk chunks[39]! = packed39 := by decide +kernel


end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
