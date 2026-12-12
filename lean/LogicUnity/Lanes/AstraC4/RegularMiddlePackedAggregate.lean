import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart0
import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart1
import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart2
import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart3
import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart4
import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart5
import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart6
import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart7
import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart8
import LogicUnity.Lanes.AstraC4.RegularMiddlePackedPart9

namespace LogicUnity.Lanes.AstraC4.RegularMiddlePacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 RegularMiddleRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def packedChunks : List (List (RegularMiddleKey × ℕ) × List (RegularMiddleKey × ℕ)) := [packed0, packed1, packed2, packed3, packed4, packed5, packed6, packed7, packed8, packed9, packed10, packed11, packed12, packed13, packed14, packed15, packed16, packed17, packed18, packed19, packed20, packed21, packed22, packed23, packed24, packed25, packed26, packed27, packed28, packed29, packed30, packed31, packed32, packed33, packed34, packed35, packed36, packed37]

theorem packedChunks_eq : chunks.map packedChunk = packedChunks := by
  change [packedChunk chunks[0]!, packedChunk chunks[1]!, packedChunk chunks[2]!, packedChunk chunks[3]!, packedChunk chunks[4]!, packedChunk chunks[5]!, packedChunk chunks[6]!, packedChunk chunks[7]!, packedChunk chunks[8]!, packedChunk chunks[9]!, packedChunk chunks[10]!, packedChunk chunks[11]!, packedChunk chunks[12]!, packedChunk chunks[13]!, packedChunk chunks[14]!, packedChunk chunks[15]!, packedChunk chunks[16]!, packedChunk chunks[17]!, packedChunk chunks[18]!, packedChunk chunks[19]!, packedChunk chunks[20]!, packedChunk chunks[21]!, packedChunk chunks[22]!, packedChunk chunks[23]!, packedChunk chunks[24]!, packedChunk chunks[25]!, packedChunk chunks[26]!, packedChunk chunks[27]!, packedChunk chunks[28]!, packedChunk chunks[29]!, packedChunk chunks[30]!, packedChunk chunks[31]!, packedChunk chunks[32]!, packedChunk chunks[33]!, packedChunk chunks[34]!, packedChunk chunks[35]!, packedChunk chunks[36]!, packedChunk chunks[37]!] = packedChunks
  simp only [packedChunks, packed0_eq, packed1_eq, packed2_eq, packed3_eq, packed4_eq, packed5_eq, packed6_eq, packed7_eq, packed8_eq, packed9_eq, packed10_eq, packed11_eq, packed12_eq, packed13_eq, packed14_eq, packed15_eq, packed16_eq, packed17_eq, packed18_eq, packed19_eq, packed20_eq, packed21_eq, packed22_eq, packed23_eq, packed24_eq, packed25_eq, packed26_eq, packed27_eq, packed28_eq, packed29_eq, packed30_eq, packed31_eq, packed32_eq, packed33_eq, packed34_eq, packed35_eq, packed36_eq, packed37_eq]

def packedSource := packedChunks.flatMap Prod.fst
def packedDest := packedChunks.flatMap Prod.snd

end LogicUnity.Lanes.AstraC4.RegularMiddlePacked
