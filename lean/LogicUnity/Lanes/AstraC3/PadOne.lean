import LogicUnity.Lanes.AstraC3.PaddedMoment

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def e0 : PadEdge := ⟨⟨[false,true,true],[2],[true,true]⟩,⟨[true,true,true],[0],[true,false]⟩,1275,[
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,8),(.t2,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.fR,8),(.fR,7)]⟩
private def e1 : PadEdge := ⟨⟨[true,false,true],[2],[true,true]⟩,⟨[false,true,false],[0],[true,false]⟩,3195,[
  (.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),
  (.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),
  (.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),
  (.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),
  (.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),
  (.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),
  (.t0,1),(.l1,0),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),
  (.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),
  (.l2,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.fR,8),(.fR,7)]⟩
private def e2 : PadEdge := ⟨⟨[true,true,false],[1],[true,true]⟩,⟨[true,false,true],[2],[true,true]⟩,8730,[
  (.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),
  (.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.fR,8),(.fR,7)]⟩
private def e3 : PadEdge := ⟨⟨[true,true,true],[1],[true,true]⟩,⟨[false,false,true],[2],[true,true]⟩,525,[
  (.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6),
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.fR,8),
  (.fR,7)]⟩
private def e4 : PadEdge := ⟨⟨[true,true,true],[2],[true,true]⟩,⟨[true,false,false],[2],[true,false]⟩,765,[
  (.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),
  (.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,10),(.fR,9),(.fR,8),(.tR,7),(.f2,6),(.t1,5),(.t2,4),(.fR,7)]⟩
private def e5 : PadEdge := ⟨⟨[false,true,true],[1],[true,true]⟩,⟨[true,false,true],[0],[false,true]⟩,1260,[
  (.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,7),(.f2,6),(.f1,5),(.f0,4),(.fR,7)]⟩
private def e6 : PadEdge := ⟨⟨[true,false,false],[2],[true,true]⟩,⟨[true,true,false],[1],[true,true]⟩,9360,[
  (.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,7),(.f2,6),(.f1,5),(.t0,4),(.fR,7)]⟩
private def e7 : PadEdge := ⟨⟨[true,true,false],[2],[true,true]⟩,⟨[false,false,false],[1],[false,true]⟩,840,[
  (.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.fR,8),(.fR,7)]⟩
private def e8 : PadEdge := ⟨⟨[false,true,true],[1],[false,true]⟩,⟨[false,false,false],[1],[true,true]⟩,6810,[
  (.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.fR,7)]⟩
private def e9 : PadEdge := ⟨⟨[true,true,false],[0],[false,true]⟩,⟨[false,true,false],[1],[true,true]⟩,630,[
  (.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.fR,7)]⟩
private def e10 : PadEdge := ⟨⟨[true,true,true],[1],[false,true]⟩,⟨[false,true,true],[1],[true,true]⟩,1575,[
  (.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.fR,7)]⟩
private def e11 : PadEdge := ⟨⟨[true,false,true],[1],[false,true]⟩,⟨[false,true,false],[0],[false,true]⟩,5850,[
  (.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.fR,7)]⟩
private def e12 : PadEdge := ⟨⟨[true,false,false],[1],[]⟩,⟨[false,false,true],[1],[false]⟩,2940,[
  (.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,5),(.f2,4)]⟩
private def e13 : PadEdge := ⟨⟨[true,true,false],[1],[]⟩,⟨[false,true,false],[2],[true]⟩,2940,[
  (.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,5),(.t2,4)]⟩
private def e14 : PadEdge := ⟨⟨[false,true,false],[0],[true]⟩,⟨[true,true,true],[1],[false]⟩,3825,[
  (.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,5),(.f2,4)]⟩
private def e15 : PadEdge := ⟨⟨[true,false,false],[2],[true]⟩,⟨[false,false,true],[2],[false,false]⟩,315,[
  (.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,6),(.f2,5),(.t1,4)]⟩
private def e16 : PadEdge := ⟨⟨[true,true,false],[2],[true]⟩,⟨[false,true,true],[0],[true,false]⟩,1260,[
  (.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,6),(.f2,5),(.f1,4)]⟩
private def e17 : PadEdge := ⟨⟨[true,true,true],[0],[true]⟩,⟨[false,true,true],[1],[false,true]⟩,6495,[
  (.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,6),(.t2,5),(.f2,4)]⟩
private def e18 : PadEdge := ⟨⟨[false,false,false],[2],[true,true]⟩,⟨[true,false,true],[1],[false,true]⟩,5850,[
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4)]⟩
private def e19 : PadEdge := ⟨⟨[false,false,true],[1],[true,true]⟩,⟨[true,true,false],[1],[false,true]⟩,2310,[
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4)]⟩
private def e20 : PadEdge := ⟨⟨[false,true,false],[0],[false,true]⟩,⟨[true,true,true],[0],[true,false]⟩,5220,[
  (.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5),(.f1,4)]⟩
private def e21 : PadEdge := ⟨⟨[false,true,false],[1],[false,true]⟩,⟨[true,true,true],[2],[false,false]⟩,630,[
  (.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5),(.t1,4)]⟩
private def e22 : PadEdge := ⟨⟨[false,true,true],[0],[false,true]⟩,⟨[false,false,false],[1],[false,false]⟩,1260,[
  (.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6),(.t1,5),(.f2,4),(.fR,7)]⟩
private def e23 : PadEdge := ⟨⟨[false,false,true],[2],[]⟩,⟨[true,true,false],[2],[]⟩,1056,[
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,4)]⟩
private def e24 : PadEdge := ⟨⟨[true,false,true],[2],[]⟩,⟨[false,true,false],[1],[false]⟩,5535,[
  (.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,5),(.f2,4)]⟩
private def e25 : PadEdge := ⟨⟨[true,true,true],[1],[]⟩,⟨[false,true,true],[2],[]⟩,1725,[
  (.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,5),(.tR,4)]⟩
private def e26 : PadEdge := ⟨⟨[false,false,true],[2],[true]⟩,⟨[true,true,false],[2],[true]⟩,1044,[
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,5),(.t2,4)]⟩
private def e27 : PadEdge := ⟨⟨[false,true,false],[2],[true]⟩,⟨[false,false,false],[0],[true,false]⟩,2940,[
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,6),(.f2,5),(.f1,4)]⟩
private def e28 : PadEdge := ⟨⟨[true,false,true],[0],[true]⟩,⟨[false,false,true],[2],[true,true]⟩,1260,[
  (.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4)]⟩
private def e29 : PadEdge := ⟨⟨[false,false,false],[1],[true,true]⟩,⟨[true,false,false],[2],[true,true]⟩,5550,[
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.t2,4)]⟩
private def e30 : PadEdge := ⟨⟨[false,false,true],[1],[false,true]⟩,⟨[true,true,false],[0],[true,false]⟩,630,[
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5),(.f1,4)]⟩
private def e31 : PadEdge := ⟨⟨[false,false,false],[1],[]⟩,⟨[true,false,false],[2],[]⟩,3360,[
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,4)]⟩
private def e32 : PadEdge := ⟨⟨[false,true,false],[1],[]⟩,⟨[true,true,true],[2],[]⟩,5535,[
  (.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,4)]⟩
private def e33 : PadEdge := ⟨⟨[false,true,true],[2],[]⟩,⟨[false,false,false],[2],[true]⟩,630,[
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,5),(.t2,4)]⟩
private def e34 : PadEdge := ⟨⟨[false,false,false],[0],[true]⟩,⟨[true,false,false],[1],[false]⟩,2940,[
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,5),(.f2,4)]⟩
private def e35 : PadEdge := ⟨⟨[false,true,true],[2],[true]⟩,⟨[false,false,false],[2],[true,true]⟩,5220,[
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4)]⟩
private def e36 : PadEdge := ⟨⟨[true,true,true],[2],[]⟩,⟨[false,true,true],[2],[true]⟩,5400,[
  (.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,5),(.t2,4)]⟩
private def e37 : PadEdge := ⟨⟨[false,false,false],[2],[false]⟩,⟨[false,false,false],[2],[]⟩,225,[
  (.fR,5)]⟩
private def e38 : PadEdge := ⟨⟨[false,false,true],[1],[false]⟩,⟨[false,false,true],[1],[]⟩,7975,[
  (.fR,5)]⟩
private def e39 : PadEdge := ⟨⟨[true,false,false],[1],[false]⟩,⟨[true,false,false],[1],[]⟩,5035,[
  (.fR,5)]⟩
private def e40 : PadEdge := ⟨⟨[true,true,false],[2],[false]⟩,⟨[true,true,false],[2],[]⟩,315,[
  (.fR,5)]⟩
private def e41 : PadEdge := ⟨⟨[true,true,true],[1],[false]⟩,⟨[true,true,true],[1],[]⟩,3490,[
  (.fR,5)]⟩
private def e42 : PadEdge := ⟨⟨[true,true,true],[2],[false]⟩,⟨[true,true,true],[2],[]⟩,405,[
  (.fR,5)]⟩
private def e43 : PadEdge := ⟨⟨[false,false,false],[0],[true,false]⟩,⟨[false,false,false],[0],[true]⟩,2400,[
  (.fR,6)]⟩
private def e44 : PadEdge := ⟨⟨[false,false,false],[1],[false,false]⟩,⟨[false,false,false],[1],[false]⟩,1260,[
  (.fR,6)]⟩
private def e45 : PadEdge := ⟨⟨[false,false,false],[2],[false,false]⟩,⟨[false,false,false],[2],[false]⟩,225,[
  (.fR,6)]⟩
private def e46 : PadEdge := ⟨⟨[false,true,false],[0],[true,false]⟩,⟨[false,true,false],[0],[true]⟩,5085,[
  (.fR,6)]⟩
private def e47 : PadEdge := ⟨⟨[true,false,false],[2],[true,false]⟩,⟨[true,false,false],[2],[true]⟩,765,[
  (.fR,6)]⟩
private def e48 : PadEdge := ⟨⟨[true,true,false],[2],[false,false]⟩,⟨[true,true,false],[2],[false]⟩,315,[
  (.fR,6)]⟩
private def e49 : PadEdge := ⟨⟨[true,true,true],[0],[true,false]⟩,⟨[true,true,true],[0],[true]⟩,7035,[
  (.fR,6)]⟩
private def e50 : PadEdge := ⟨⟨[true,true,true],[2],[false,false]⟩,⟨[true,true,true],[2],[false]⟩,405,[
  (.fR,6)]⟩
private def others := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40,e41,e42,e43,e44,e45,e46,e47,e48,e49,e50]
private def keys : List PadKey := [
  .offset [false,false,false] [0],
  .offset [false,false,false] [1],
  .offset [false,false,false] [2],
  .offset [false,false,true] [1],
  .offset [false,false,true] [2],
  .offset [false,true,false] [0],
  .offset [false,true,false] [1],
  .offset [false,true,false] [2],
  .offset [false,true,true] [0],
  .offset [false,true,true] [1],
  .offset [false,true,true] [2],
  .offset [true,false,false] [1],
  .offset [true,false,false] [2],
  .offset [true,false,true] [0],
  .offset [true,false,true] [1],
  .offset [true,false,true] [2],
  .offset [true,true,false] [0],
  .offset [true,true,false] [1],
  .offset [true,true,false] [2],
  .offset [true,true,true] [0],
  .offset [true,true,true] [1],
  .offset [true,true,true] [2],
  .term [0] [false,true] 0,
  .term [0] [false,true] 1,
  .term [0] [false,true] 2,
  .term [0] [true] 0,
  .term [0] [true] 1,
  .term [0] [true] 2,
  .term [0] [true,false] 0,
  .term [0] [true,false] 1,
  .term [0] [true,false] 2,
  .term [1] [] 0,
  .term [1] [] 1,
  .term [1] [] 2,
  .term [1] [false] 0,
  .term [1] [false] 1,
  .term [1] [false] 2,
  .term [1] [false,false] 0,
  .term [1] [false,false] 1,
  .term [1] [false,false] 2,
  .term [1] [false,true] 0,
  .term [1] [false,true] 1,
  .term [1] [false,true] 2,
  .term [1] [true,true] 0,
  .term [1] [true,true] 1,
  .term [1] [true,true] 2,
  .term [2] [] 0,
  .term [2] [] 1,
  .term [2] [] 2,
  .term [2] [false] 0,
  .term [2] [false] 1,
  .term [2] [false] 2,
  .term [2] [false,false] 0,
  .term [2] [false,false] 1,
  .term [2] [false,false] 2,
  .term [2] [true] 0,
  .term [2] [true] 1,
  .term [2] [true] 2,
  .term [2] [true,false] 0,
  .term [2] [true,false] 1,
  .term [2] [true,false] 2,
  .term [2] [true,true] 0,
  .term [2] [true,true] 1,
  .term [2] [true,true] 2]
private def pos : Rule → ℕ
  | .fR => 8
  | .tR => 7
  | .f0 => 1
  | .f1 => 2
  | .f2 => 1
  | .t0 => 2
  | .t1 => 3
  | .t2 => 3
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem uses (r : Rule) : (r,pos r) ∈ e0.path := by cases r <;> decide
private theorem valid : (e0::others).all goodPadEdge = true := by decide
private theorem shape : (e0::others).all (goodShape 3 1) = true := by decide
private theorem allKeys : (e0::others).all (usesKeys 2 keys) = true := by decide
private theorem bal0 : (keys.drop 0 |>.take 10).all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal10 : (keys.drop 10 |>.take 10).all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal20 : (keys.drop 20 |>.take 10).all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal30 : (keys.drop 30 |>.take 10).all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal40 : (keys.drop 40 |>.take 10).all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal50 : (keys.drop 50 |>.take 10).all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal60 : (keys.drop 60 |>.take 10).all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by decide
private theorem balances : keys.all (fun j => tally 2 (e0::others) PadEdge.src j == tally 2 (e0::others) PadEdge.dst j) = true := by
  change ((keys.drop 0 |>.take 10) ++ (keys.drop 10 |>.take 10) ++ (keys.drop 20 |>.take 10) ++ (keys.drop 30 |>.take 10) ++ (keys.drop 40 |>.take 10) ++ (keys.drop 50 |>.take 10) ++ (keys.drop 60 |>.take 10)).all _ = true
  simp only [List.all_append,bal0,bal10,bal20,bal30,bal40,bal50,bal60,Bool.and_self]

theorem no_strict_pad1 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (m : PadModel I 3 1 2) : ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_pad I hw h00 m keys e0 others valid shape allKeys balances pos uses (by decide)

end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.no_strict_pad1
