import LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPackedAggregate

namespace LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SinkLeftBinaryZeroRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem bucket0 : slice 0 packedSource = slice 0 packedDest := by decide +kernel

theorem bucket1 : slice 1 packedSource = slice 1 packedDest := by decide +kernel

theorem bucket2 : slice 2 packedSource = slice 2 packedDest := by decide +kernel

theorem bucket3 : slice 3 packedSource = slice 3 packedDest := by decide +kernel


end LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPacked
