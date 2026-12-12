import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedBuckets0

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem bucket4 : slice 4 packedSource = slice 4 packedDest := by decide +kernel

theorem bucket5 : slice 5 packedSource = slice 5 packedDest := by decide +kernel

theorem bucket6 : slice 6 packedSource = slice 6 packedDest := by decide +kernel

theorem bucket7 : slice 7 packedSource = slice 7 packedDest := by decide +kernel


end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedKernel
