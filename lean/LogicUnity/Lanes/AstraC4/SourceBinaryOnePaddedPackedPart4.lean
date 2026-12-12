import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedPackedPart3

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def packed16 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[16]!))
theorem packed16_eq : packedChunk chunks[16]! = packed16 := by decide +kernel

def packed17 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[17]!))
theorem packed17_eq : packedChunk chunks[17]! = packed17 := by decide +kernel

def packed18 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[18]!))
theorem packed18_eq : packedChunk chunks[18]! = packed18 := by decide +kernel

def packed19 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[19]!))
theorem packed19_eq : packedChunk chunks[19]! = packed19 := by decide +kernel


end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
