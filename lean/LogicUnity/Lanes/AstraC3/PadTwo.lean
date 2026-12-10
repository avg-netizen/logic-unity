import LogicUnity.Lanes.AstraC3.PaddedMoment

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def e0 : PadEdge := ⟨⟨[false,true],[2,2],[true,true,true]⟩,⟨[false,true],[2,0],[false,true,false]⟩,1648451,[
  (.t2,2),(.f2,1),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),
  (.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.fR,10),(.tR,9),(.f2,8),
  (.t1,7),(.f2,6),(.f1,5),(.f0,4),(.fR,9),(.fR,8)]⟩
private def e1 : PadEdge := ⟨⟨[true,false],[1,0],[true,true,true]⟩,⟨[true,false],[2,2],[false,false,false]⟩,89040,[
  (.f1,2),(.t0,1),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),
  (.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),
  (.f0,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),
  (.l1,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.fR,9),(.tR,8),(.f2,7),(.t1,6),
  (.f2,5),(.t1,4),(.fR,8)]⟩
private def e2 : PadEdge := ⟨⟨[true,false],[1,2],[true,true,true]⟩,⟨[true,false],[0,0],[false,false,true]⟩,158784,[
  (.f1,2),(.t0,1),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),
  (.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),
  (.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.fR,11),(.fR,10),(.fR,9),
  (.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.fR,8)]⟩
private def e3 : PadEdge := ⟨⟨[true,true],[0,2],[false,true,true]⟩,⟨[true,false],[0,1],[false,true,false]⟩,64920,[
  (.t0,2),(.t1,1),(.t2,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),
  (.f0,3),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.fR,8)]⟩
private def e4 : PadEdge := ⟨⟨[true,true],[1,1],[false,true,true]⟩,⟨[true,false],[0,0],[false,false,true]⟩,579888,[
  (.t1,2),(.f1,3),(.t2,1),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),
  (.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),
  (.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.fR,11),(.fR,10),(.fR,9),
  (.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.fR,8)]⟩
private def e5 : PadEdge := ⟨⟨[true,true],[1,2],[true,true,true]⟩,⟨[true,true],[0,2],[true,false,false]⟩,48480,[
  (.t1,2),(.f2,3),(.t2,1),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),
  (.f2,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.tR,9),
  (.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.fR,9),(.fR,8)]⟩
private def e6 : PadEdge := ⟨⟨[true,true],[2,2],[false,true,true]⟩,⟨[false,true],[0,0],[false,true,false]⟩,1437,[
  (.t2,2),(.t2,1),(.t2,3),(.t2,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),
  (.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),
  (.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.fR,9),(.fR,8)]⟩
private def e7 : PadEdge := ⟨⟨[true,true],[2,2],[true,true,true]⟩,⟨[false,true],[2,0],[false,true,false]⟩,65119,[
  (.t2,2),(.t2,1),(.t2,3),(.t2,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),
  (.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.tR,11),
  (.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.fR,11),(.fR,10),(.fR,9),(.fR,8)]⟩
private def e8 : PadEdge := ⟨⟨[false,true],[1,1],[false,true,true]⟩,⟨[true,false],[0,1],[true,false,true]⟩,521436,[
  (.t1,2),(.f1,3),(.f2,1),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.f1,3),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.fR,8)]⟩
private def e9 : PadEdge := ⟨⟨[true,false],[0,1],[false,true,true]⟩,⟨[true,false],[2,2],[false,true,true]⟩,2874,[
  (.f0,2),(.f1,3),(.t0,1),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),
  (.t2,4),(.t2,3),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.fR,8)]⟩
private def e10 : PadEdge := ⟨⟨[true,false],[0,2],[false,true,true]⟩,⟨[true,true],[0,0],[true,false,false]⟩,57456,[
  (.f0,2),(.f2,3),(.t0,1),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.tR,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.fR,8)]⟩
private def e11 : PadEdge := ⟨⟨[false,false],[0,2],[]⟩,⟨[false,false],[2,2],[]⟩,207090,[
  (.f0,2),(.f0,1),(.f2,3),(.f1,2),(.l0,0),(.t0,1),(.l1,0),(.fR,5),(.tR,4),(.t2,3),(.tR,4)]⟩
private def e12 : PadEdge := ⟨⟨[false,true],[2,2],[false,true,true]⟩,⟨[true,false],[2,0],[false,false,true]⟩,61101,[
  (.t2,2),(.f2,1),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.fR,8)]⟩
private def e13 : PadEdge := ⟨⟨[true,false],[0,1],[true,false,true]⟩,⟨[false,false],[1,2],[true,true,false]⟩,521436,[
  (.f0,2),(.t0,1),(.l1,0),(.f1,4),(.t0,3),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.fR,8)]⟩
private def e14 : PadEdge := ⟨⟨[true,false],[0,2],[true,true]⟩,⟨[false,false],[2,0],[true,false,true]⟩,558279,[
  (.f0,2),(.t0,1),(.l1,0),(.f2,4),(.t1,3),(.tR,7),(.t2,6),(.f2,5),(.f1,4)]⟩
private def e15 : PadEdge := ⟨⟨[false,true],[2,0],[true,false,true]⟩,⟨[false,false],[0,2],[true,true,false]⟩,1095594,[
  (.t2,2),(.f2,1),(.l1,0),(.t0,4),(.f1,3),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.fR,8)]⟩
private def e16 : PadEdge := ⟨⟨[true,false],[0,2],[false,false,true]⟩,⟨[false,false],[2,0],[false,false,true]⟩,938025,[
  (.f0,2),(.t0,1),(.l1,0),(.f2,4),(.t1,3),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.fR,8)]⟩
private def e17 : PadEdge := ⟨⟨[true,false],[1,0],[true,false,true]⟩,⟨[false,false],[2,1],[false,true,false]⟩,98256,[
  (.f1,2),(.t0,1),(.l1,0),(.t0,4),(.t1,3),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.fR,8)]⟩
private def e18 : PadEdge := ⟨⟨[true,true],[0,2],[false,false,true]⟩,⟨[false,true],[1,0],[true,true,true]⟩,178080,[
  (.t0,2),(.t1,1),(.l2,0),(.t2,4),(.f2,3),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.fR,8)]⟩
private def e19 : PadEdge := ⟨⟨[true,true],[2,2],[false,false,true]⟩,⟨[false,true],[2,2],[false,true,true]⟩,59664,[
  (.t2,2),(.t2,1),(.l2,0),(.t2,4),(.t2,3),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.fR,8)]⟩
private def e20 : PadEdge := ⟨⟨[true,false],[0,2],[true]⟩,⟨[false,false],[2,0],[true,false]⟩,357678,[
  (.f0,2),(.t0,1),(.l1,0),(.f2,4),(.t1,3),(.tR,6),(.f2,5),(.f1,4)]⟩
private def e21 : PadEdge := ⟨⟨[false,false],[1,1],[true,true]⟩,⟨[true,false],[2,1],[false,true]⟩,53424,[
  (.f1,2),(.f0,1),(.l0,0),(.t1,3),(.tR,6),(.t2,5),(.f2,4)]⟩
private def e22 : PadEdge := ⟨⟨[false,true],[1,1],[true,true]⟩,⟨[false,false],[0,1],[false,true,true]⟩,1291311,[
  (.t1,2),(.f2,1),(.l1,0),(.f1,4),(.f0,3),(.tR,7),(.t2,6),(.t2,5),(.f2,4)]⟩
private def e23 : PadEdge := ⟨⟨[true,false],[1,1],[false,true]⟩,⟨[false,false],[2,1],[true,true,false]⟩,2529138,[
  (.f1,2),(.t0,1),(.l1,0),(.t1,4),(.t2,3),(.tR,7),(.f2,6),(.f1,5),(.t0,4)]⟩
private def e24 : PadEdge := ⟨⟨[true,false],[2,1],[true,true]⟩,⟨[false,true],[0,1],[false,true,true]⟩,26712,[
  (.f2,2),(.t1,1),(.l2,0),(.f1,4),(.f0,3),(.tR,7),(.t2,6),(.t2,5),(.f2,4)]⟩
private def e25 : PadEdge := ⟨⟨[true,true],[0,0],[false,true]⟩,⟨[false,true],[0,2],[true,false,false]⟩,569916,[
  (.t0,2),(.t1,1),(.l2,0),(.t0,4),(.f1,3),(.tR,7),(.f2,6),(.t1,5),(.t2,4)]⟩
private def e26 : PadEdge := ⟨⟨[true,true],[0,1],[false,true]⟩,⟨[false,true],[1,0],[false,true,false]⟩,32460,[
  (.t0,2),(.t1,1),(.l2,0),(.t1,4),(.f2,3),(.tR,7),(.f2,6),(.f1,5),(.f0,4)]⟩
private def e27 : PadEdge := ⟨⟨[true,true],[2,1],[false,true]⟩,⟨[false,true],[2,1],[true,true,false]⟩,35616,[
  (.t2,2),(.t2,1),(.l2,0),(.t1,4),(.t2,3),(.tR,7),(.f2,6),(.f1,5),(.t0,4)]⟩
private def e28 : PadEdge := ⟨⟨[false,false],[0,1],[false,true,true]⟩,⟨[true,false],[0,2],[false,false,true]⟩,1294185,[
  (.f0,2),(.f0,1),(.l0,0),(.f1,3),(.tR,7),(.t2,6),(.f2,5),(.t1,4)]⟩
private def e29 : PadEdge := ⟨⟨[false,false],[1,1],[false,true,true]⟩,⟨[true,false],[2,0],[true,false,true]⟩,947780,[
  (.f1,2),(.f0,1),(.l0,0),(.t1,3),(.tR,7),(.t2,6),(.f2,5),(.f1,4)]⟩
private def e30 : PadEdge := ⟨⟨[false,true],[0,1],[false,true,true]⟩,⟨[true,true],[2,0],[true,false,true]⟩,20964,[
  (.t0,2),(.f1,1),(.l0,0),(.t1,3),(.tR,7),(.t2,6),(.f2,5),(.f1,4)]⟩
private def e31 : PadEdge := ⟨⟨[false,true],[0,2],[false,true,true]⟩,⟨[true,true],[2,2],[false,false,true]⟩,59664,[
  (.t0,2),(.f1,1),(.l0,0),(.t2,3),(.tR,7),(.t2,6),(.f2,5),(.t1,4)]⟩
private def e32 : PadEdge := ⟨⟨[false,true],[1,0],[true,false,true]⟩,⟨[false,false],[0,0],[true,false,false]⟩,178080,[
  (.t1,2),(.f2,1),(.l1,0),(.f0,4),(.f0,3),(.tR,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.fR,8)]⟩
private def e33 : PadEdge := ⟨⟨[false,true],[2,2],[false,false,true]⟩,⟨[false,false],[1,0],[true,true,true]⟩,142464,[
  (.t2,2),(.f2,1),(.l1,0),(.t2,4),(.f2,3),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.fR,8)]⟩
private def e34 : PadEdge := ⟨⟨[true,false],[2,0],[false,false,true]⟩,⟨[false,true],[0,0],[false,false,true]⟩,61101,[
  (.f2,2),(.t1,1),(.l2,0),(.f0,4),(.f0,3),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.fR,8)]⟩
private def e35 : PadEdge := ⟨⟨[true,false],[2,0],[true,false,true]⟩,⟨[false,true],[0,0],[true,false,false]⟩,431429,[
  (.f2,2),(.t1,1),(.l2,0),(.f0,4),(.f0,3),(.tR,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.fR,8)]⟩
private def e36 : PadEdge := ⟨⟨[true,true],[0,0],[false,false,true]⟩,⟨[false,true],[0,2],[false,true,true]⟩,369336,[
  (.t0,2),(.t1,1),(.l2,0),(.t0,4),(.f1,3),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.fR,8)]⟩
private def e37 : PadEdge := ⟨⟨[false,true],[1,1],[]⟩,⟨[false,false],[0,1],[false]⟩,620127,[
  (.t1,2),(.f2,1),(.l1,0),(.f1,4),(.f0,3),(.tR,5),(.f2,4)]⟩
private def e38 : PadEdge := ⟨⟨[false,true],[1,2],[]⟩,⟨[false,false],[0,2],[]⟩,16011,[
  (.t1,2),(.f2,1),(.l1,0),(.f2,4),(.f1,3),(.fR,5),(.tR,4)]⟩
private def e39 : PadEdge := ⟨⟨[true,false],[0,1],[]⟩,⟨[false,false],[1,2],[true]⟩,62046,[
  (.f0,2),(.t0,1),(.l1,0),(.f1,4),(.t0,3),(.tR,5),(.t2,4)]⟩
private def e40 : PadEdge := ⟨⟨[true,false],[2,1],[]⟩,⟨[false,true],[0,1],[false]⟩,26712,[
  (.f2,2),(.t1,1),(.l2,0),(.f1,4),(.f0,3),(.tR,5),(.f2,4)]⟩
private def e41 : PadEdge := ⟨⟨[true,false],[2,2],[]⟩,⟨[false,true],[0,2],[]⟩,710310,[
  (.f2,2),(.t1,1),(.l2,0),(.f2,4),(.f1,3),(.fR,5),(.tR,4)]⟩
private def e42 : PadEdge := ⟨⟨[true,true],[0,2],[]⟩,⟨[false,true],[1,1],[false]⟩,489768,[
  (.t0,2),(.t1,1),(.l2,0),(.t2,4),(.f2,3),(.tR,5),(.f2,4)]⟩
private def e43 : PadEdge := ⟨⟨[true,true],[1,1],[]⟩,⟨[false,true],[1,2],[true]⟩,130359,[
  (.t1,2),(.t2,1),(.l2,0),(.f1,4),(.t0,3),(.tR,5),(.t2,4)]⟩
private def e44 : PadEdge := ⟨⟨[false,true],[2,0],[true]⟩,⟨[false,false],[0,2],[true,true]⟩,1697571,[
  (.t2,2),(.f2,1),(.l1,0),(.t0,4),(.f1,3),(.tR,6),(.t2,5),(.t2,4)]⟩
private def e45 : PadEdge := ⟨⟨[true,false],[0,0],[true]⟩,⟨[false,false],[1,2],[false,false]⟩,34914,[
  (.f0,2),(.t0,1),(.l1,0),(.f0,4),(.t0,3),(.tR,6),(.f2,5),(.t1,4)]⟩
private def e46 : PadEdge := ⟨⟨[true,false],[2,0],[true]⟩,⟨[false,true],[0,0],[true,false]⟩,287896,[
  (.f2,2),(.t1,1),(.l2,0),(.f0,4),(.f0,3),(.tR,6),(.f2,5),(.f1,4)]⟩
private def e47 : PadEdge := ⟨⟨[true,true],[0,0],[true]⟩,⟨[false,true],[0,2],[true,true]⟩,939726,[
  (.t0,2),(.t1,1),(.l2,0),(.t0,4),(.f1,3),(.tR,6),(.t2,5),(.t2,4)]⟩
private def e48 : PadEdge := ⟨⟨[true,true],[1,2],[true]⟩,⟨[false,true],[2,0],[true,false]⟩,1079595,[
  (.t1,2),(.t2,1),(.l2,0),(.f2,4),(.t1,3),(.tR,6),(.f2,5),(.f1,4)]⟩
private def e49 : PadEdge := ⟨⟨[false,false],[1,1],[false,true]⟩,⟨[true,false],[2,0],[true,false]⟩,548194,[
  (.f1,2),(.f0,1),(.l0,0),(.t1,3),(.tR,6),(.f2,5),(.f1,4)]⟩
private def e50 : PadEdge := ⟨⟨[false,true],[0,0],[false,true]⟩,⟨[true,true],[1,2],[false,false]⟩,53817,[
  (.t0,2),(.f1,1),(.l0,0),(.t0,3),(.tR,6),(.f2,5),(.t1,4)]⟩
private def e51 : PadEdge := ⟨⟨[false,true],[0,1],[false,true]⟩,⟨[true,true],[2,0],[true,false]⟩,32460,[
  (.t0,2),(.f1,1),(.l0,0),(.t1,3),(.tR,6),(.f2,5),(.f1,4)]⟩
private def e52 : PadEdge := ⟨⟨[false,true],[1,0],[false,true]⟩,⟨[false,false],[0,0],[false,true,false]⟩,32460,[
  (.t1,2),(.f2,1),(.l1,0),(.f0,4),(.f0,3),(.tR,7),(.f2,6),(.f1,5),(.f0,4)]⟩
private def e53 : PadEdge := ⟨⟨[false,true],[2,1],[true,true]⟩,⟨[false,false],[1,0],[true,false,true]⟩,89040,[
  (.t2,2),(.f2,1),(.l1,0),(.t1,4),(.f2,3),(.tR,7),(.t2,6),(.f2,5),(.f1,4)]⟩
private def e54 : PadEdge := ⟨⟨[true,false],[0,0],[false,true]⟩,⟨[false,false],[1,1],[true,true,false]⟩,914298,[
  (.f0,2),(.t0,1),(.l1,0),(.f0,4),(.t0,3),(.tR,7),(.f2,6),(.f1,5),(.t0,4)]⟩
private def e55 : PadEdge := ⟨⟨[true,false],[2,0],[false,true]⟩,⟨[false,true],[0,0],[false,true,false]⟩,776649,[
  (.f2,2),(.t1,1),(.l2,0),(.f0,4),(.f0,3),(.tR,7),(.f2,6),(.f1,5),(.f0,4)]⟩
private def e56 : PadEdge := ⟨⟨[true,true],[0,2],[true,true]⟩,⟨[false,true],[1,1],[false,true,true]⟩,1943106,[
  (.t0,2),(.t1,1),(.l2,0),(.t2,4),(.f2,3),(.tR,7),(.t2,6),(.t2,5),(.f2,4)]⟩
private def e57 : PadEdge := ⟨⟨[true,true],[2,0],[false,true]⟩,⟨[false,true],[2,1],[false,false,false]⟩,53424,[
  (.t2,2),(.t2,1),(.l2,0),(.t0,4),(.t1,3),(.tR,7),(.f2,6),(.t1,5),(.f2,4)]⟩
private def e58 : PadEdge := ⟨⟨[false,false],[0,2],[false,true,true]⟩,⟨[true,false],[1,0],[true,false,true]⟩,187296,[
  (.f0,2),(.f0,1),(.l0,0),(.f2,3),(.tR,7),(.t2,6),(.f2,5),(.f1,4)]⟩
private def e59 : PadEdge := ⟨⟨[false,false],[1,0],[true,true,true]⟩,⟨[true,false],[1,2],[true,true,true]⟩,231504,[
  (.f1,2),(.f0,1),(.l0,0),(.t0,3),(.tR,7),(.t2,6),(.t2,5),(.t2,4)]⟩
private def e60 : PadEdge := ⟨⟨[false,true],[0,2],[false,false,true]⟩,⟨[true,true],[2,1],[true,true,false]⟩,178080,[
  (.t0,2),(.f1,1),(.l0,0),(.t2,3),(.tR,7),(.f2,6),(.f1,5),(.t0,4)]⟩
private def e61 : PadEdge := ⟨⟨[false,true],[0,2],[]⟩,⟨[true,true],[2,2],[]⟩,903840,[
  (.t0,2),(.f1,1),(.l0,0),(.t2,3),(.tR,4)]⟩
private def e62 : PadEdge := ⟨⟨[true,false],[1,2],[]⟩,⟨[false,false],[2,2],[true]⟩,72720,[
  (.f1,2),(.t0,1),(.l1,0),(.t2,4),(.t2,3),(.tR,5),(.t2,4)]⟩
private def e63 : PadEdge := ⟨⟨[false,false],[1,2],[true]⟩,⟨[true,false],[2,2],[true]⟩,72720,[
  (.f1,2),(.f0,1),(.l0,0),(.t2,3),(.tR,5),(.t2,4)]⟩
private def e64 : PadEdge := ⟨⟨[false,false],[2,0],[true]⟩,⟨[true,true],[0,1],[false]⟩,32460,[
  (.f2,2),(.f1,1),(.l0,0),(.f0,3),(.tR,5),(.f2,4)]⟩
private def e65 : PadEdge := ⟨⟨[false,true],[0,0],[true]⟩,⟨[true,true],[1,2],[true]⟩,1074258,[
  (.t0,2),(.f1,1),(.l0,0),(.t0,3),(.tR,5),(.t2,4)]⟩
private def e66 : PadEdge := ⟨⟨[false,true],[1,2],[true]⟩,⟨[false,false],[0,2],[false,false]⟩,114348,[
  (.t1,2),(.f2,1),(.l1,0),(.f2,4),(.f1,3),(.tR,6),(.f2,5),(.t1,4)]⟩
private def e67 : PadEdge := ⟨⟨[false,false],[0,0],[false,true]⟩,⟨[true,false],[0,0],[true,false]⟩,210540,[
  (.f0,2),(.f0,1),(.l0,0),(.f0,3),(.tR,6),(.f2,5),(.f1,4)]⟩
private def e68 : PadEdge := ⟨⟨[false,false],[0,2],[true,true]⟩,⟨[true,false],[1,1],[false,true]⟩,2268420,[
  (.f0,2),(.f0,1),(.l0,0),(.f2,3),(.tR,6),(.t2,5),(.f2,4)]⟩
private def e69 : PadEdge := ⟨⟨[false,false],[1,2],[true,true]⟩,⟨[true,false],[2,2],[true,true]⟩,521436,[
  (.f1,2),(.f0,1),(.l0,0),(.t2,3),(.tR,6),(.t2,5),(.t2,4)]⟩
private def e70 : PadEdge := ⟨⟨[false,false],[2,0],[false,true]⟩,⟨[true,true],[0,0],[true,false]⟩,883497,[
  (.f2,2),(.f1,1),(.l0,0),(.f0,3),(.tR,6),(.f2,5),(.f1,4)]⟩
private def e71 : PadEdge := ⟨⟨[false,false],[2,1],[false,true]⟩,⟨[true,true],[0,2],[false,false]⟩,116064,[
  (.f2,2),(.f1,1),(.l0,0),(.f1,3),(.tR,6),(.f2,5),(.t1,4)]⟩
private def e72 : PadEdge := ⟨⟨[false,false],[2,1],[true,true]⟩,⟨[true,true],[0,2],[true,true]⟩,2484618,[
  (.f2,2),(.f1,1),(.l0,0),(.f1,3),(.tR,6),(.t2,5),(.t2,4)]⟩
private def e73 : PadEdge := ⟨⟨[false,false],[2,2],[true,true]⟩,⟨[true,true],[1,1],[false,true]⟩,173812,[
  (.f2,2),(.f1,1),(.l0,0),(.f2,3),(.tR,6),(.t2,5),(.f2,4)]⟩
private def e74 : PadEdge := ⟨⟨[false,true],[0,2],[true,true]⟩,⟨[true,true],[2,2],[true,true]⟩,1447704,[
  (.t0,2),(.f1,1),(.l0,0),(.t2,3),(.tR,6),(.t2,5),(.t2,4)]⟩
private def e75 : PadEdge := ⟨⟨[true,true],[2,1],[true,true]⟩,⟨[false,true],[2,2],[false,false,true]⟩,142464,[
  (.t2,2),(.t2,1),(.l2,0),(.t1,4),(.t2,3),(.tR,7),(.t2,6),(.f2,5),(.t1,4)]⟩
private def e76 : PadEdge := ⟨⟨[false,false],[1,2],[true,true,true]⟩,⟨[true,false],[2,2],[true,true,true]⟩,24240,[
  (.f1,2),(.f0,1),(.l0,0),(.t2,3),(.tR,7),(.t2,6),(.t2,5),(.t2,4)]⟩
private def e77 : PadEdge := ⟨⟨[false,false],[2,0],[false,false,true]⟩,⟨[true,true],[0,0],[false,true,false]⟩,938025,[
  (.f2,2),(.f1,1),(.l0,0),(.f0,3),(.tR,7),(.f2,6),(.f1,5),(.f0,4)]⟩
private def e78 : PadEdge := ⟨⟨[false,false],[2,2],[true,true,true]⟩,⟨[true,true],[1,1],[false,true,true]⟩,105998,[
  (.f2,2),(.f1,1),(.l0,0),(.f2,3),(.tR,7),(.t2,6),(.t2,5),(.f2,4)]⟩
private def e79 : PadEdge := ⟨⟨[false,true],[0,0],[false,false,true]⟩,⟨[true,true],[1,1],[true,true,false]⟩,430437,[
  (.t0,2),(.f1,1),(.l0,0),(.t0,3),(.tR,7),(.f2,6),(.f1,5),(.t0,4)]⟩
private def e80 : PadEdge := ⟨⟨[false,false],[0,1],[]⟩,⟨[true,false],[0,2],[]⟩,617253,[
  (.f0,2),(.f0,1),(.l0,0),(.f1,3),(.tR,4)]⟩
private def e81 : PadEdge := ⟨⟨[false,false],[2,1],[]⟩,⟨[true,true],[0,2],[]⟩,26712,[
  (.f2,2),(.f1,1),(.l0,0),(.f1,3),(.tR,4)]⟩
private def e82 : PadEdge := ⟨⟨[false,false],[0,2],[true]⟩,⟨[true,false],[1,1],[false]⟩,260718,[
  (.f0,2),(.f0,1),(.l0,0),(.f2,3),(.tR,5),(.f2,4)]⟩
private def e83 : PadEdge := ⟨⟨[false,true],[2,2],[true]⟩,⟨[false,false],[1,1],[false,true]⟩,635100,[
  (.t2,2),(.f2,1),(.l1,0),(.t2,4),(.f2,3),(.tR,6),(.t2,5),(.f2,4)]⟩
private def e84 : PadEdge := ⟨⟨[true,true],[2,2],[]⟩,⟨[false,true],[2,2],[true]⟩,489660,[
  (.t2,2),(.t2,1),(.l2,0),(.t2,4),(.t2,3),(.tR,5),(.t2,4)]⟩
private def e85 : PadEdge := ⟨⟨[true,true],[2,2],[true,true]⟩,⟨[false,true],[2,2],[true,true,true]⟩,1795328,[
  (.t2,2),(.t2,1),(.l2,0),(.t2,4),(.t2,3),(.tR,7),(.t2,6),(.t2,5),(.t2,4)]⟩
private def e86 : PadEdge := ⟨⟨[false,false],[0,1],[false]⟩,⟨[false,false],[0,1],[]⟩,555207,[
  (.fR,5)]⟩
private def e87 : PadEdge := ⟨⟨[false,false],[2,1],[false]⟩,⟨[false,false],[2,1],[]⟩,26712,[
  (.fR,5)]⟩
private def e88 : PadEdge := ⟨⟨[false,true],[0,1],[false]⟩,⟨[false,true],[0,1],[]⟩,124092,[
  (.fR,5)]⟩
private def e89 : PadEdge := ⟨⟨[false,true],[0,2],[false]⟩,⟨[false,true],[0,2],[]⟩,171522,[
  (.fR,5)]⟩
private def e90 : PadEdge := ⟨⟨[false,true],[1,1],[false]⟩,⟨[false,true],[1,1],[]⟩,620127,[
  (.fR,5)]⟩
private def e91 : PadEdge := ⟨⟨[false,true],[1,2],[false]⟩,⟨[false,true],[1,2],[]⟩,52371,[
  (.fR,5)]⟩
private def e92 : PadEdge := ⟨⟨[true,false],[2,1],[false]⟩,⟨[true,false],[2,1],[]⟩,26712,[
  (.fR,5)]⟩
private def e93 : PadEdge := ⟨⟨[true,false],[2,2],[false]⟩,⟨[true,false],[2,2],[]⟩,89040,[
  (.fR,5)]⟩
private def e94 : PadEdge := ⟨⟨[true,true],[0,2],[false]⟩,⟨[true,true],[0,2],[]⟩,58890,[
  (.fR,5)]⟩
private def e95 : PadEdge := ⟨⟨[true,true],[1,1],[false]⟩,⟨[true,true],[1,1],[]⟩,130359,[
  (.fR,5)]⟩
private def e96 : PadEdge := ⟨⟨[true,true],[1,2],[false]⟩,⟨[true,true],[1,2],[]⟩,36360,[
  (.fR,5)]⟩
private def e97 : PadEdge := ⟨⟨[false,false],[2,1],[false,false]⟩,⟨[false,false],[2,1],[false]⟩,26712,[
  (.fR,6)]⟩
private def e98 : PadEdge := ⟨⟨[false,true],[0,0],[true,false]⟩,⟨[false,true],[0,0],[true]⟩,1091715,[
  (.fR,6)]⟩
private def e99 : PadEdge := ⟨⟨[false,true],[0,2],[false,false]⟩,⟨[false,true],[0,2],[false]⟩,171522,[
  (.fR,6)]⟩
private def e100 : PadEdge := ⟨⟨[false,true],[0,2],[true,false]⟩,⟨[false,true],[0,2],[true]⟩,569916,[
  (.fR,6)]⟩
private def e101 : PadEdge := ⟨⟨[false,true],[1,2],[false,false]⟩,⟨[false,true],[1,2],[false]⟩,16011,[
  (.fR,6)]⟩
private def e102 : PadEdge := ⟨⟨[false,true],[2,0],[true,false]⟩,⟨[false,true],[2,0],[true]⟩,1762491,[
  (.fR,6)]⟩
private def e103 : PadEdge := ⟨⟨[false,true],[2,2],[false,false]⟩,⟨[false,true],[2,2],[false]⟩,44520,[
  (.fR,6)]⟩
private def e104 : PadEdge := ⟨⟨[true,false],[1,2],[false,false]⟩,⟨[true,false],[1,2],[false]⟩,72720,[
  (.fR,6)]⟩
private def e105 : PadEdge := ⟨⟨[true,false],[2,0],[true,false]⟩,⟨[true,false],[2,0],[true]⟩,255436,[
  (.fR,6)]⟩
private def e106 : PadEdge := ⟨⟨[true,false],[2,1],[false,false]⟩,⟨[true,false],[2,1],[false]⟩,26712,[
  (.fR,6)]⟩
private def e107 : PadEdge := ⟨⟨[true,true],[0,0],[true,false]⟩,⟨[true,true],[0,0],[true]⟩,957183,[
  (.fR,6)]⟩
private def e108 : PadEdge := ⟨⟨[true,true],[0,2],[false,false]⟩,⟨[true,true],[0,2],[false]⟩,58890,[
  (.fR,6)]⟩
private def e109 : PadEdge := ⟨⟨[true,true],[0,2],[true,false]⟩,⟨[true,true],[0,2],[true]⟩,48480,[
  (.fR,6)]⟩
private def e110 : PadEdge := ⟨⟨[true,true],[2,2],[false,false]⟩,⟨[true,true],[2,2],[false]⟩,44520,[
  (.fR,6)]⟩
private def e111 : PadEdge := ⟨⟨[false,false],[0,0],[true,false,false]⟩,⟨[false,false],[0,0],[true,false]⟩,63168,[
  (.fR,7)]⟩
private def e112 : PadEdge := ⟨⟨[false,false],[0,1],[false,true,false]⟩,⟨[false,false],[0,1],[false,true]⟩,21640,[
  (.fR,7)]⟩
private def e113 : PadEdge := ⟨⟨[false,false],[0,2],[true,false,false]⟩,⟨[false,false],[0,2],[true,false]⟩,379944,[
  (.fR,7)]⟩
private def e114 : PadEdge := ⟨⟨[false,false],[0,2],[true,true,false]⟩,⟨[false,false],[0,2],[true,true]⟩,1095594,[
  (.fR,7)]⟩
private def e115 : PadEdge := ⟨⟨[false,false],[1,1],[true,true,false]⟩,⟨[false,false],[1,1],[true,true]⟩,914298,[
  (.fR,7)]⟩
private def e116 : PadEdge := ⟨⟨[false,false],[1,2],[true,true,false]⟩,⟨[false,false],[1,2],[true,true]⟩,521436,[
  (.fR,7)]⟩
private def e117 : PadEdge := ⟨⟨[false,false],[2,1],[false,true,false]⟩,⟨[false,false],[2,1],[false,true]⟩,98256,[
  (.fR,7)]⟩
private def e118 : PadEdge := ⟨⟨[false,false],[2,1],[true,true,false]⟩,⟨[false,false],[2,1],[true,true]⟩,2457906,[
  (.fR,7)]⟩
private def e119 : PadEdge := ⟨⟨[false,true],[0,0],[false,true,false]⟩,⟨[false,true],[0,0],[false,true]⟩,826776,[
  (.fR,7)]⟩
private def e120 : PadEdge := ⟨⟨[false,true],[0,0],[true,false,false]⟩,⟨[false,true],[0,0],[true,false]⟩,603797,[
  (.fR,7)]⟩
private def e121 : PadEdge := ⟨⟨[false,true],[1,0],[false,true,false]⟩,⟨[false,true],[1,0],[false,true]⟩,32460,[
  (.fR,7)]⟩
private def e122 : PadEdge := ⟨⟨[false,true],[2,0],[false,true,false]⟩,⟨[false,true],[2,0],[false,true]⟩,1713570,[
  (.fR,7)]⟩
private def e123 : PadEdge := ⟨⟨[false,true],[2,1],[false,false,false]⟩,⟨[false,true],[2,1],[false,false]⟩,53424,[
  (.fR,7)]⟩
private def e124 : PadEdge := ⟨⟨[false,true],[2,2],[false,false,false]⟩,⟨[false,true],[2,2],[false,false]⟩,44520,[
  (.fR,7)]⟩
private def e125 : PadEdge := ⟨⟨[true,false],[2,1],[true,true,false]⟩,⟨[true,false],[2,1],[true,true]⟩,284928,[
  (.fR,7)]⟩
private def e126 : PadEdge := ⟨⟨[true,true],[0,0],[false,true,false]⟩,⟨[true,true],[0,0],[false,true]⟩,921795,[
  (.fR,7)]⟩
private def e127 : PadEdge := ⟨⟨[true,true],[0,1],[false,true,false]⟩,⟨[true,true],[0,1],[false,true]⟩,43280,[
  (.fR,7)]⟩
private def e128 : PadEdge := ⟨⟨[true,true],[0,2],[true,false,false]⟩,⟨[true,true],[0,2],[true,false]⟩,238452,[
  (.fR,7)]⟩
private def e129 : PadEdge := ⟨⟨[true,true],[1,1],[true,true,false]⟩,⟨[true,true],[1,1],[true,true]⟩,430437,[
  (.fR,7)]⟩
private def e130 : PadEdge := ⟨⟨[true,true],[2,2],[false,false,false]⟩,⟨[true,true],[2,2],[false,false]⟩,44520,[
  (.fR,7)]⟩
private def others := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59,e60,e61,e62,e63,e64,e65,e66,e67,e68,e69,e70,e71,e72,e73,e74,e75,e76,e77,e78,e79,e80,e81,e82,e83,e84,e85,e86,e87,e88,e89,e90,e91,e92,e93,e94,e95,e96,e97,e98,e99,e100,e101,e102,e103,e104,e105,e106,e107,e108,e109,e110,e111,e112,e113,e114,e115,e116,e117,e118,e119,e120,e121,e122,e123,e124,e125,e126,e127,e128,e129,e130]
private def keys : List PadKey := [
  .offset [false,false] [0,0],
  .offset [false,false] [0,1],
  .offset [false,false] [0,2],
  .offset [false,false] [1,0],
  .offset [false,false] [1,1],
  .offset [false,false] [1,2],
  .offset [false,false] [2,0],
  .offset [false,false] [2,1],
  .offset [false,false] [2,2],
  .offset [false,true] [0,0],
  .offset [false,true] [0,1],
  .offset [false,true] [0,2],
  .offset [false,true] [1,0],
  .offset [false,true] [1,1],
  .offset [false,true] [1,2],
  .offset [false,true] [2,0],
  .offset [false,true] [2,1],
  .offset [false,true] [2,2],
  .offset [true,false] [0,0],
  .offset [true,false] [0,1],
  .offset [true,false] [0,2],
  .offset [true,false] [1,0],
  .offset [true,false] [1,1],
  .offset [true,false] [1,2],
  .offset [true,false] [2,0],
  .offset [true,false] [2,1],
  .offset [true,false] [2,2],
  .offset [true,true] [0,0],
  .offset [true,true] [0,1],
  .offset [true,true] [0,2],
  .offset [true,true] [1,1],
  .offset [true,true] [1,2],
  .offset [true,true] [2,0],
  .offset [true,true] [2,1],
  .offset [true,true] [2,2],
  .term [0,0] [false,false,true] 0,
  .term [0,0] [false,false,true] 1,
  .term [0,0] [false,true] 0,
  .term [0,0] [false,true] 1,
  .term [0,0] [false,true,false] 0,
  .term [0,0] [false,true,false] 1,
  .term [0,0] [true] 0,
  .term [0,0] [true] 1,
  .term [0,0] [true,false] 0,
  .term [0,0] [true,false] 1,
  .term [0,0] [true,false,false] 0,
  .term [0,0] [true,false,false] 1,
  .term [0,1] [] 0,
  .term [0,1] [] 1,
  .term [0,1] [false] 0,
  .term [0,1] [false] 1,
  .term [0,1] [false,true] 0,
  .term [0,1] [false,true] 1,
  .term [0,1] [false,true,false] 0,
  .term [0,1] [false,true,false] 1,
  .term [0,1] [false,true,true] 0,
  .term [0,1] [false,true,true] 1,
  .term [0,1] [true,false,true] 0,
  .term [0,1] [true,false,true] 1,
  .term [0,2] [] 0,
  .term [0,2] [] 1,
  .term [0,2] [false] 0,
  .term [0,2] [false] 1,
  .term [0,2] [false,false] 0,
  .term [0,2] [false,false] 1,
  .term [0,2] [false,false,true] 0,
  .term [0,2] [false,false,true] 1,
  .term [0,2] [false,true,true] 0,
  .term [0,2] [false,true,true] 1,
  .term [0,2] [true] 0,
  .term [0,2] [true] 1,
  .term [0,2] [true,false] 0,
  .term [0,2] [true,false] 1,
  .term [0,2] [true,false,false] 0,
  .term [0,2] [true,false,false] 1,
  .term [0,2] [true,true] 0,
  .term [0,2] [true,true] 1,
  .term [0,2] [true,true,false] 0,
  .term [0,2] [true,true,false] 1,
  .term [1,0] [false,true] 0,
  .term [1,0] [false,true] 1,
  .term [1,0] [false,true,false] 0,
  .term [1,0] [false,true,false] 1,
  .term [1,0] [true,false,true] 0,
  .term [1,0] [true,false,true] 1,
  .term [1,0] [true,true,true] 0,
  .term [1,0] [true,true,true] 1,
  .term [1,1] [] 0,
  .term [1,1] [] 1,
  .term [1,1] [false] 0,
  .term [1,1] [false] 1,
  .term [1,1] [false,true] 0,
  .term [1,1] [false,true] 1,
  .term [1,1] [false,true,true] 0,
  .term [1,1] [false,true,true] 1,
  .term [1,1] [true,true] 0,
  .term [1,1] [true,true] 1,
  .term [1,1] [true,true,false] 0,
  .term [1,1] [true,true,false] 1,
  .term [1,2] [] 0,
  .term [1,2] [] 1,
  .term [1,2] [false] 0,
  .term [1,2] [false] 1,
  .term [1,2] [false,false] 0,
  .term [1,2] [false,false] 1,
  .term [1,2] [true] 0,
  .term [1,2] [true] 1,
  .term [1,2] [true,true] 0,
  .term [1,2] [true,true] 1,
  .term [1,2] [true,true,false] 0,
  .term [1,2] [true,true,false] 1,
  .term [1,2] [true,true,true] 0,
  .term [1,2] [true,true,true] 1,
  .term [2,0] [false,false,true] 0,
  .term [2,0] [false,false,true] 1,
  .term [2,0] [false,true] 0,
  .term [2,0] [false,true] 1,
  .term [2,0] [false,true,false] 0,
  .term [2,0] [false,true,false] 1,
  .term [2,0] [true] 0,
  .term [2,0] [true] 1,
  .term [2,0] [true,false] 0,
  .term [2,0] [true,false] 1,
  .term [2,0] [true,false,true] 0,
  .term [2,0] [true,false,true] 1,
  .term [2,1] [] 0,
  .term [2,1] [] 1,
  .term [2,1] [false] 0,
  .term [2,1] [false] 1,
  .term [2,1] [false,false] 0,
  .term [2,1] [false,false] 1,
  .term [2,1] [false,false,false] 0,
  .term [2,1] [false,false,false] 1,
  .term [2,1] [false,true] 0,
  .term [2,1] [false,true] 1,
  .term [2,1] [false,true,false] 0,
  .term [2,1] [false,true,false] 1,
  .term [2,1] [true,true] 0,
  .term [2,1] [true,true] 1,
  .term [2,1] [true,true,false] 0,
  .term [2,1] [true,true,false] 1,
  .term [2,2] [] 0,
  .term [2,2] [] 1,
  .term [2,2] [false] 0,
  .term [2,2] [false] 1,
  .term [2,2] [false,false] 0,
  .term [2,2] [false,false] 1,
  .term [2,2] [false,false,false] 0,
  .term [2,2] [false,false,false] 1,
  .term [2,2] [false,false,true] 0,
  .term [2,2] [false,false,true] 1,
  .term [2,2] [false,true,true] 0,
  .term [2,2] [false,true,true] 1,
  .term [2,2] [true] 0,
  .term [2,2] [true] 1,
  .term [2,2] [true,true] 0,
  .term [2,2] [true,true] 1,
  .term [2,2] [true,true,true] 0,
  .term [2,2] [true,true,true] 1]
private def pos : Rule → ℕ
  | .fR => 10
  | .tR => 8
  | .f0 => 1
  | .f1 => 2
  | .f2 => 1
  | .t0 => 2
  | .t1 => 3
  | .t2 => 2
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem uses (r : Rule) : (r,pos r) ∈ e0.path := by cases r <;> decide
private theorem valid : (e0::others).all goodPadEdge = true := by decide
private theorem shape : (e0::others).all (goodShape 2 2) = true := by decide
private theorem allKeys : (e0::others).all (usesKeys 1 keys) = true := by decide
private theorem bal0 : (keys.drop 0 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal10 : (keys.drop 10 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal20 : (keys.drop 20 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal30 : (keys.drop 30 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal40 : (keys.drop 40 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal50 : (keys.drop 50 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal60 : (keys.drop 60 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal70 : (keys.drop 70 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal80 : (keys.drop 80 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal90 : (keys.drop 90 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal100 : (keys.drop 100 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal110 : (keys.drop 110 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal120 : (keys.drop 120 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal130 : (keys.drop 130 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal140 : (keys.drop 140 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal150 : (keys.drop 150 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem balances : keys.all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by
  change ((keys.drop 0 |>.take 10) ++ (keys.drop 10 |>.take 10) ++ (keys.drop 20 |>.take 10) ++ (keys.drop 30 |>.take 10) ++ (keys.drop 40 |>.take 10) ++ (keys.drop 50 |>.take 10) ++ (keys.drop 60 |>.take 10) ++ (keys.drop 70 |>.take 10) ++ (keys.drop 80 |>.take 10) ++ (keys.drop 90 |>.take 10) ++ (keys.drop 100 |>.take 10) ++ (keys.drop 110 |>.take 10) ++ (keys.drop 120 |>.take 10) ++ (keys.drop 130 |>.take 10) ++ (keys.drop 140 |>.take 10) ++ (keys.drop 150 |>.take 10)).all _ = true
  simp only [List.all_append,bal0,bal10,bal20,bal30,bal40,bal50,bal60,bal70,bal80,bal90,bal100,bal110,bal120,bal130,bal140,bal150,Bool.and_self]

theorem no_strict_pad2 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (m : PadModel I 2 2 1) : ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_pad I hw h00 m keys e0 others valid shape allKeys balances pos uses (by decide)

end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.no_strict_pad2
