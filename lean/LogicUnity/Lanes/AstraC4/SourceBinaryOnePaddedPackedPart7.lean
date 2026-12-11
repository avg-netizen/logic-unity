import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedPackedPart6

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def packed28 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[28]!))
theorem packed28_eq : packedChunk chunks[28]! = packed28 := by decide +kernel

def packed29 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[29]!))
theorem packed29_eq : packedChunk chunks[29]! = packed29 := by decide +kernel

def packed30 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[30]!))
theorem packed30_eq : packedChunk chunks[30]! = packed30 := by decide +kernel

def packed31 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[31]!))
theorem packed31_eq : packedChunk chunks[31]! = packed31 := by decide +kernel


end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
