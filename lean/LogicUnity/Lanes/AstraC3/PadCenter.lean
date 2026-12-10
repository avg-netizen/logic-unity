import LogicUnity.Lanes.AstraC3.PaddedMoment

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def e0 : PadEdge := ⟨⟨[true,false,true,true],[1],[]⟩,⟨[true,true,true,false],[1],[false]⟩,298967760,[
  (.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,6),(.tR,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6),
  (.f2,5)]⟩
private def e1 : PadEdge := ⟨⟨[true,true,true,false],[1],[]⟩,⟨[false,false,true,true],[1],[false,true]⟩,1406804070,[
  (.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5)]⟩
private def e2 : PadEdge := ⟨⟨[true,true,true,true],[1],[]⟩,⟨[true,true,true,false],[1],[false]⟩,1584757230,[
  (.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6),
  (.f2,5)]⟩
private def e3 : PadEdge := ⟨⟨[false,false,false,false],[1],[true,true]⟩,⟨[true,true,true,false],[1],[false,false,false]⟩,173647110,[
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),
  (.l1,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.f0,5),
  (.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),
  (.t2,1),(.l2,0),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),
  (.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.t1,1),(.l2,0),(.tR,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,8),(.f2,7),(.t1,6),(.f2,5)]⟩
private def e4 : PadEdge := ⟨⟨[true,false,false,true],[1],[false,true,true]⟩,⟨[false,false,false,false],[1],[false]⟩,141523200,[
  (.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),
  (.l2,0),(.fR,10),(.fR,9),(.fR,8),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,6),(.f2,5)]⟩
private def e5 : PadEdge := ⟨⟨[true,false,true,false],[1],[false,true,true]⟩,⟨[true,true,false,false],[1],[false,true]⟩,298967760,[
  (.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),
  (.l2,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10),
  (.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10),(.fR,9),
  (.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5)]⟩
private def e6 : PadEdge := ⟨⟨[true,true,true,false],[1],[false,true,true]⟩,⟨[true,false,false,false],[1],[false,true,true]⟩,760520670,[
  (.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,11),
  (.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),
  (.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),
  (.t1,8),(.t2,7),(.t2,6),(.f2,5),(.fR,10),(.fR,9)]⟩
private def e7 : PadEdge := ⟨⟨[true,true,true,true],[1],[true,false,true]⟩,⟨[true,true,true,false],[1],[false]⟩,109952640,[
  (.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),
  (.t2,2),(.f2,1),(.l1,0),(.fR,10),(.fR,9),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),
  (.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6),(.f2,5)]⟩
private def e8 : PadEdge := ⟨⟨[false,false,true,false],[1],[false,true]⟩,⟨[true,true,true,true],[1],[false]⟩,144925200,[
  (.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),
  (.l2,0),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5)]⟩
private def e9 : PadEdge := ⟨⟨[false,false,true,true],[1],[false,true]⟩,⟨[false,false,false,false],[1],[false,true,true]⟩,1167983670,[
  (.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),
  (.l2,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),
  (.t2,6),(.f2,5)]⟩
private def e10 : PadEdge := ⟨⟨[true,true,false,true],[1],[false,true]⟩,⟨[false,false,false,false],[1],[true,true,false]⟩,238820400,[
  (.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),
  (.f2,1),(.l1,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5)]⟩
private def e11 : PadEdge := ⟨⟨[false,false,false,false],[1],[false,true,true]⟩,⟨[false,false,true,false],[1],[true,false,true]⟩,1374680160,[
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.fR,9)]⟩
private def e12 : PadEdge := ⟨⟨[false,false,true,false],[1],[true,false,true]⟩,⟨[true,true,true,true],[1],[false,true]⟩,443892960,[
  (.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,7),(.t2,6),(.f2,5)]⟩
private def e13 : PadEdge := ⟨⟨[false,true,true,false],[1],[true,false,true]⟩,⟨[true,false,false,true],[1],[false,true]⟩,141523200,[
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.f2,5)]⟩
private def e14 : PadEdge := ⟨⟨[true,false,false,false],[1],[false,true,true]⟩,⟨[true,false,true,true],[1],[true,false,true]⟩,298967760,[
  (.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.fR,9)]⟩
private def e15 : PadEdge := ⟨⟨[false,false,true,false],[1],[]⟩,⟨[true,true,true,true],[1],[false]⟩,840101094,[
  (.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,6),
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5)]⟩
private def e16 : PadEdge := ⟨⟨[true,false,true,false],[1],[]⟩,⟨[false,true,true,false],[1],[false,true]⟩,141523200,[
  (.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.f2,5)]⟩
private def e17 : PadEdge := ⟨⟨[false,false,true,false],[1],[true,true]⟩,⟨[true,true,true,true],[1],[false,true,true]⟩,706281576,[
  (.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),
  (.l2,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),
  (.t2,6),(.f2,5)]⟩
private def e18 : PadEdge := ⟨⟨[true,true,false,false],[1],[true,true]⟩,⟨[false,true,false,true],[1],[false,true,true]⟩,48093864,[
  (.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5)]⟩
private def e19 : PadEdge := ⟨⟨[false,true,false,true],[1],[true,false,true]⟩,⟨[true,false,false,false],[1],[false]⟩,298967760,[
  (.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),
  (.f0,2),(.f0,1),(.l0,0),(.fR,9),(.fR,8),(.fR,7),(.tR,6),(.f2,5)]⟩
private def e20 : PadEdge := ⟨⟨[true,true,false,false],[1],[]⟩,⟨[false,true,false,true],[1],[false]⟩,250873896,[
  (.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,6),(.f2,5)]⟩
private def e21 : PadEdge := ⟨⟨[false,true,true,true],[1],[false,true]⟩,⟨[false,false,false,true],[1],[true,true,false]⟩,440490960,[
  (.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5)]⟩
private def e22 : PadEdge := ⟨⟨[true,false,false,false],[1],[true,true]⟩,⟨[false,false,true,false],[1],[false,true,true]⟩,191779770,[
  (.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5)]⟩
private def e23 : PadEdge := ⟨⟨[true,true,true,true],[1],[false,true]⟩,⟨[false,true,true,true],[1],[true,true,false]⟩,440490960,[
  (.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5)]⟩
private def e24 : PadEdge := ⟨⟨[true,false,false,false],[1],[]⟩,⟨[false,false,true,false],[1],[false]⟩,568740900,[
  (.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,6),(.f2,5)]⟩
private def e25 : PadEdge := ⟨⟨[false,false,false,true],[1],[true,false,true]⟩,⟨[true,false,true,false],[1],[false,false,false]⟩,440490960,[
  (.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.f2,5)]⟩
private def e26 : PadEdge := ⟨⟨[false,false,true,true],[1],[true,false,true]⟩,⟨[true,true,false,true],[1],[false,false,false]⟩,238820400,[
  (.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.f2,5)]⟩
private def e27 : PadEdge := ⟨⟨[false,false,true,false],[1],[false]⟩,⟨[false,false,true,false],[1],[]⟩,947908785,[
  (.fR,6)]⟩
private def e28 : PadEdge := ⟨⟨[true,false,false,true],[1],[false]⟩,⟨[true,false,false,true],[1],[]⟩,499747950,[
  (.fR,6)]⟩
private def e29 : PadEdge := ⟨⟨[true,true,true,false],[1],[false]⟩,⟨[true,true,true,false],[1],[]⟩,3644111415,[
  (.fR,6)]⟩
private def e30 : PadEdge := ⟨⟨[true,false,true,false],[1],[false,false]⟩,⟨[true,false,true,false],[1],[false]⟩,428914486,[
  (.fR,7)]⟩
private def e31 : PadEdge := ⟨⟨[true,true,false,true],[1],[false,false]⟩,⟨[true,true,false,true],[1],[false]⟩,354585140,[
  (.fR,7)]⟩
private def e32 : PadEdge := ⟨⟨[true,true,true,true],[1],[false,false]⟩,⟨[true,true,true,true],[1],[false]⟩,69458844,[
  (.fR,7)]⟩
private def e33 : PadEdge := ⟨⟨[false,false,true,false],[1],[true,true,false]⟩,⟨[false,false,true,false],[1],[true,true]⟩,985153104,[
  (.fR,8)]⟩
private def e34 : PadEdge := ⟨⟨[true,false,false,true],[1],[true,true,false]⟩,⟨[true,false,false,true],[1],[true,true]⟩,20723040,[
  (.fR,8)]⟩
private def e35 : PadEdge := ⟨⟨[true,false,true,false],[1],[false,false,false]⟩,⟨[true,false,true,false],[1],[false,false]⟩,410638410,[
  (.fR,8)]⟩
private def e36 : PadEdge := ⟨⟨[true,true,false,false],[1],[false,false,false]⟩,⟨[true,true,false,false],[1],[false,false]⟩,179115300,[
  (.fR,8)]⟩
private def e37 : PadEdge := ⟨⟨[true,true,false,false],[1],[true,true,false]⟩,⟨[true,true,false,false],[1],[true,true]⟩,113926176,[
  (.fR,8)]⟩
private def e38 : PadEdge := ⟨⟨[true,true,true,false],[1],[false,false,false]⟩,⟨[true,true,true,false],[1],[false,false]⟩,263204760,[
  (.fR,8)]⟩
private def others := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38]
private def keys : List PadKey := [
  .offset [false,false,false,false] [1],
  .offset [false,false,false,true] [1],
  .offset [false,false,true,false] [1],
  .offset [false,false,true,true] [1],
  .offset [false,true,false,true] [1],
  .offset [false,true,true,false] [1],
  .offset [false,true,true,true] [1],
  .offset [true,false,false,false] [1],
  .offset [true,false,false,true] [1],
  .offset [true,false,true,false] [1],
  .offset [true,false,true,true] [1],
  .offset [true,true,false,false] [1],
  .offset [true,true,false,true] [1],
  .offset [true,true,true,false] [1],
  .offset [true,true,true,true] [1],
  .term [1] [] 0,
  .term [1] [] 1,
  .term [1] [] 2,
  .term [1] [false] 0,
  .term [1] [false] 1,
  .term [1] [false] 2,
  .term [1] [false,false] 0,
  .term [1] [false,false] 1,
  .term [1] [false,false] 2,
  .term [1] [false,false,false] 0,
  .term [1] [false,false,false] 1,
  .term [1] [false,false,false] 2,
  .term [1] [false,true] 0,
  .term [1] [false,true] 1,
  .term [1] [false,true] 2,
  .term [1] [false,true,true] 0,
  .term [1] [false,true,true] 1,
  .term [1] [false,true,true] 2,
  .term [1] [true,false,true] 0,
  .term [1] [true,false,true] 1,
  .term [1] [true,false,true] 2,
  .term [1] [true,true] 0,
  .term [1] [true,true] 1,
  .term [1] [true,true] 2,
  .term [1] [true,true,false] 0,
  .term [1] [true,true,false] 1,
  .term [1] [true,true,false] 2]
private def pos : Rule → ℕ
  | .fR => 6
  | .tR => 5
  | .f0 => 1
  | .f1 => 3
  | .f2 => 2
  | .t0 => 2
  | .t1 => 4
  | .t2 => 3
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem uses (r : Rule) : (r,pos r) ∈ e0.path := by cases r <;> decide
private theorem valid : (e0::others).all goodPadEdge = true := by decide
private theorem shape : (e0::others).all (goodShape 4 1) = true := by decide
private theorem allKeys : (e0::others).all (usesKeys 2 keys) = true := by decide
private theorem bal0 : (keys.drop 0 |>.take 10).all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal10 : (keys.drop 10 |>.take 10).all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal20 : (keys.drop 20 |>.take 10).all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal30 : (keys.drop 30 |>.take 10).all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal40 : (keys.drop 40 |>.take 10).all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by decide
private theorem balances : keys.all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by
  change ((keys.drop 0 |>.take 10) ++ (keys.drop 10 |>.take 10) ++ (keys.drop 20 |>.take 10) ++ (keys.drop 30 |>.take 10) ++ (keys.drop 40 |>.take 10)).all _ = true
  simp only [List.all_append,bal0,bal10,bal20,bal30,bal40,Bool.and_self]

theorem no_strict_center_pad (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (m : PadModel I 4 1 2 (fun c => c == [1])) : ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_pad_where I hw h00 (fun c => c == [1]) m keys e0 others valid shape (by decide) allKeys balances pos uses (by decide)

end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.no_strict_center_pad
