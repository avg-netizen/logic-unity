import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedPackedPart9

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def packed40 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[40]!))
theorem packed40_eq : packedChunk chunks[40]! = packed40 := by decide +kernel

def packed41 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[41]!))
theorem packed41_eq : packedChunk chunks[41]! = packed41 := by decide +kernel

def packed42 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[42]!))
theorem packed42_eq : packedChunk chunks[42]! = packed42 := by decide +kernel

def packed43 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[43]!))
theorem packed43_eq : packedChunk chunks[43]! = packed43 := by decide +kernel


end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
