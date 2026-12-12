import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedBuckets1

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem bucket8 : slice 8 packedSource = slice 8 packedDest := by decide +kernel

theorem bucket9 : slice 9 packedSource = slice 9 packedDest := by decide +kernel

theorem bucket10 : slice 10 packedSource = slice 10 packedDest := by decide +kernel

theorem bucket11 : slice 11 packedSource = slice 11 packedDest := by decide +kernel


end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
