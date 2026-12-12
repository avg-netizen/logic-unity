import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedPackedPart10

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def packed44 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[44]!))
theorem packed44_eq : packedChunk chunks[44]! = packed44 := by decide +kernel

def packed45 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[45]!))
theorem packed45_eq : packedChunk chunks[45]! = packed45 := by decide +kernel

def packed46 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[46]!))
theorem packed46_eq : packedChunk chunks[46]! = packed46 := by decide +kernel

def packed47 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[47]!))
theorem packed47_eq : packedChunk chunks[47]! = packed47 := by decide +kernel


end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
