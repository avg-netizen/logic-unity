import LogicUnity.Lanes.AstraA8.HistoryProfileFaces

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open SeamExample

theorem literal_packet_cuts :
    (M (literalPrefix true++[literalTag])).map
      (fun Y=>((Y.drop 8).map (fun f=>(cutLo f,cutHi f))))=some [(2,3),(3,4),(4,7)] := by
  decide

theorem literal_packet_predecessors :
    (M (literalPrefix true++[literalTag])).map
      (fun Y=>[predecessor Y 9,predecessor Y 10,predecessor Y 11])=some [7,9,10] := by
  decide

#print axioms literal_packet_cuts
#print axioms literal_packet_predecessors
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
