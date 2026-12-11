import LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroBuckets3

namespace LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPacked
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SinkLeftBinaryZeroRoutes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem bucket_eq (b : Fin 16) : slice b packedSource = slice b packedDest := by
  fin_cases b
  · exact bucket0
  · exact bucket1
  · exact bucket2
  · exact bucket3
  · exact bucket4
  · exact bucket5
  · exact bucket6
  · exact bucket7
  · exact bucket8
  · exact bucket9
  · exact bucket10
  · exact bucket11
  · exact bucket12
  · exact bucket13
  · exact bucket14
  · exact bucket15

end LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroPacked
