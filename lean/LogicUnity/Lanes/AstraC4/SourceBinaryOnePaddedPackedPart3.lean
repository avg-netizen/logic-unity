import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedPackedPart2

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def packed12 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[12]!))
theorem packed12_eq : packedChunk chunks[12]! = packed12 := by decide +kernel

def packed13 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[13]!))
theorem packed13_eq : packedChunk chunks[13]! = packed13 := by decide +kernel

def packed14 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[14]!))
theorem packed14_eq : packedChunk chunks[14]! = packed14 := by decide +kernel

def packed15 : List (PadBitKey × ℕ) × List (PadBitKey × ℕ) := by
  run_tac reduceChunk (← `(packedChunk chunks[15]!))
theorem packed15_eq : packedChunk chunks[15]! = packed15 := by decide +kernel


end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
