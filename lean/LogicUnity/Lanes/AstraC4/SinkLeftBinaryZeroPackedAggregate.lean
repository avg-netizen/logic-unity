import LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPackedPart3

namespace LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SinkLeftBinaryZeroRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def packedChunks : List (List (SinkPadKey × ℕ) × List (SinkPadKey × ℕ)) := [packed0, packed1, packed2, packed3, packed4, packed5, packed6, packed7, packed8, packed9, packed10, packed11, packed12, packed13]
theorem packedChunks_eq : chunks.map packedChunk = packedChunks := by
  change [packedChunk chunks[0]!, packedChunk chunks[1]!, packedChunk chunks[2]!, packedChunk chunks[3]!, packedChunk chunks[4]!, packedChunk chunks[5]!, packedChunk chunks[6]!, packedChunk chunks[7]!, packedChunk chunks[8]!, packedChunk chunks[9]!, packedChunk chunks[10]!, packedChunk chunks[11]!, packedChunk chunks[12]!, packedChunk chunks[13]!] = packedChunks
  simp only [packedChunks, packed0_eq, packed1_eq, packed2_eq, packed3_eq, packed4_eq, packed5_eq, packed6_eq, packed7_eq, packed8_eq, packed9_eq, packed10_eq, packed11_eq, packed12_eq, packed13_eq]
def packedSource := packedChunks.flatMap Prod.fst
def packedDest := packedChunks.flatMap Prod.snd

end LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPacked
