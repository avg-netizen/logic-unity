import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedPackedPart7

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def packed32 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[32]!))
theorem packed32_eq : packedChunk chunks[32]! = packed32 := by decide +kernel

def packed33 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[33]!))
theorem packed33_eq : packedChunk chunks[33]! = packed33 := by decide +kernel

def packed34 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[34]!))
theorem packed34_eq : packedChunk chunks[34]! = packed34 := by decide +kernel

def packed35 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[35]!))
theorem packed35_eq : packedChunk chunks[35]! = packed35 := by decide +kernel


end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
