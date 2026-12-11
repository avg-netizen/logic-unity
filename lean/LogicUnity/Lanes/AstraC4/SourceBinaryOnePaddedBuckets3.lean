import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedBuckets2

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem bucket12 : slice 12 packedSource = slice 12 packedDest := by decide +kernel

theorem bucket13 : slice 13 packedSource = slice 13 packedDest := by decide +kernel

theorem bucket14 : slice 14 packedSource = slice 14 packedDest := by decide +kernel

theorem bucket15 : slice 15 packedSource = slice 15 packedDest := by decide +kernel


end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
