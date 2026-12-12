import LogicUnity.Lanes.AstraC3.PaddedMoment

/-! Exact degree-one moment balance for a binary zero followed by one trit. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def e0 : PadEdge := ⟨⟨[false,true,false,false],[2],[true]⟩,⟨[true,false,true,false],[2],[true]⟩,28350,[
  (.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,7),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5)]⟩
private def e1 : PadEdge := ⟨⟨[false,true,true,false],[2],[true]⟩,⟨[false,true,false,false],[2],[true,true]⟩,15960,[
  (.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),
  (.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),
  (.l2,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),
  (.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5)]⟩
private def e2 : PadEdge := ⟨⟨[true,false,true,false],[0],[true]⟩,⟨[false,true,true,false],[1],[false]⟩,1050,[
  (.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,6),(.f2,5)]⟩
private def e3 : PadEdge := ⟨⟨[true,true,true,false],[2],[true]⟩,⟨[true,false,true,false],[0],[true,false]⟩,1050,[
  (.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,8),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.f2,6),
  (.f1,5)]⟩
private def e4 : PadEdge := ⟨⟨[false,true,false,false],[2],[true,true]⟩,⟨[true,false,true,false],[1],[true,true]⟩,6510,[
  (.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),
  (.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),
  (.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),
  (.fR,8)]⟩
private def e5 : PadEdge := ⟨⟨[false,true,true,false],[2],[true,true]⟩,⟨[false,true,false,false],[2],[true,true]⟩,25200,[
  (.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,9),
  (.fR,8),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),
  (.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),
  (.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),
  (.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5)]⟩
private def e6 : PadEdge := ⟨⟨[true,false,true,false],[1],[true,true]⟩,⟨[false,true,false,false],[1],[false,false]⟩,1050,[
  (.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),
  (.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),
  (.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),
  (.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),
  (.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),
  (.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.f2,8),(.f1,7),
  (.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.f0,5),
  (.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.f2,5),(.fR,8)]⟩
private def e7 : PadEdge := ⟨⟨[true,true,false,false],[0],[false,true]⟩,⟨[true,false,true,false],[2],[true,true]⟩,2310,[
  (.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),
  (.f1,1),(.l0,0),(.fR,8),(.tR,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,8),
  (.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5)]⟩
private def e8 : PadEdge := ⟨⟨[true,true,false,false],[1],[true,true]⟩,⟨[true,false,false,false],[0],[true,false]⟩,4200,[
  (.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.fR,9),(.fR,8)]⟩
private def e9 : PadEdge := ⟨⟨[false,true,false,false],[2],[]⟩,⟨[true,false,true,false],[2],[true]⟩,10500,[
  (.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,5),
  (.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,6),(.t2,5)]⟩
private def e10 : PadEdge := ⟨⟨[false,false,true,false],[0],[true]⟩,⟨[false,true,false,false],[2],[]⟩,4200,[
  (.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,7),(.fR,6),(.tR,5)]⟩
private def e11 : PadEdge := ⟨⟨[false,false,false,false],[2],[true,true]⟩,⟨[true,true,false,false],[2],[false,false]⟩,6510,[
  (.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),
  (.f2,6),(.t1,5)]⟩
private def e12 : PadEdge := ⟨⟨[true,false,false,false],[2],[true,true]⟩,⟨[true,true,false,false],[0],[false,true]⟩,2310,[
  (.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),
  (.f1,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.fR,8)]⟩
private def e13 : PadEdge := ⟨⟨[true,false,true,false],[1],[false,true]⟩,⟨[false,true,true,false],[1],[false,true]⟩,5460,[
  (.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),
  (.f1,1),(.l0,0),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,7),
  (.t2,6),(.f2,5)]⟩
private def e14 : PadEdge := ⟨⟨[true,true,false,false],[2],[]⟩,⟨[false,false,false,false],[1],[false]⟩,6510,[
  (.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,6),(.tR,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,6),(.f2,5)]⟩
private def e15 : PadEdge := ⟨⟨[true,true,true,false],[1],[false,true]⟩,⟨[false,true,true,false],[2],[true,false]⟩,2040,[
  (.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.fR,8)]⟩
private def e16 : PadEdge := ⟨⟨[false,true,true,false],[1],[]⟩,⟨[false,false,false,false],[2],[true]⟩,6510,[
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5)]⟩
private def e17 : PadEdge := ⟨⟨[true,false,false,false],[2],[]⟩,⟨[false,false,true,false],[2],[]⟩,4200,[
  (.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,6),(.tR,5)]⟩
private def e18 : PadEdge := ⟨⟨[true,true,true,false],[1],[]⟩,⟨[false,true,true,false],[2],[true]⟩,39120,[
  (.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,6),(.t2,5)]⟩
private def e19 : PadEdge := ⟨⟨[false,true,false,false],[0],[true]⟩,⟨[true,true,true,false],[1],[false]⟩,41160,[
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5)]⟩
private def e20 : PadEdge := ⟨⟨[true,false,false,false],[0],[true]⟩,⟨[false,false,true,false],[0],[true,false]⟩,4200,[
  (.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5)]⟩
private def e21 : PadEdge := ⟨⟨[false,false,false,false],[1],[false,true]⟩,⟨[true,false,false,false],[2],[false,false]⟩,2160,[
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,7),(.f2,6),(.t1,5)]⟩
private def e22 : PadEdge := ⟨⟨[false,false,true,false],[2],[true,true]⟩,⟨[true,true,false,false],[1],[false,true]⟩,4200,[
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5)]⟩
private def e23 : PadEdge := ⟨⟨[false,true,false,false],[1],[true,true]⟩,⟨[true,true,true,false],[2],[true,true]⟩,1050,[
  (.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5)]⟩
private def e24 : PadEdge := ⟨⟨[true,false,true,false],[2],[true]⟩,⟨[false,true,false,false],[0],[true,false]⟩,41160,[
  (.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5)]⟩
private def e25 : PadEdge := ⟨⟨[false,false,false,false],[1],[true,true]⟩,⟨[true,false,false,false],[2],[true,true]⟩,210,[
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5)]⟩
private def e26 : PadEdge := ⟨⟨[false,false,false,false],[1],[]⟩,⟨[true,false,false,false],[2],[]⟩,4140,[
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,5)]⟩
private def e27 : PadEdge := ⟨⟨[false,false,true,false],[2],[false]⟩,⟨[false,false,true,false],[2],[]⟩,864,[
  (.fR,6)]⟩
private def e28 : PadEdge := ⟨⟨[true,false,true,false],[1],[false]⟩,⟨[true,false,true,false],[1],[]⟩,27510,[
  (.fR,6)]⟩
private def e29 : PadEdge := ⟨⟨[true,true,false,false],[2],[false]⟩,⟨[true,true,false,false],[2],[]⟩,7806,[
  (.fR,6)]⟩
private def e30 : PadEdge := ⟨⟨[true,true,true,false],[1],[false]⟩,⟨[true,true,true,false],[1],[]⟩,22260,[
  (.fR,6)]⟩
private def e31 : PadEdge := ⟨⟨[false,false,false,false],[0],[true,false]⟩,⟨[false,false,false,false],[0],[true]⟩,28896,[
  (.fR,7)]⟩
private def e32 : PadEdge := ⟨⟨[false,false,true,false],[1],[false,false]⟩,⟨[false,false,true,false],[1],[false]⟩,840,[
  (.fR,7)]⟩
private def e33 : PadEdge := ⟨⟨[false,false,true,false],[2],[true,false]⟩,⟨[false,false,true,false],[2],[true]⟩,1360,[
  (.fR,7)]⟩
private def e34 : PadEdge := ⟨⟨[true,false,true,false],[0],[true,false]⟩,⟨[true,false,true,false],[0],[true]⟩,21714,[
  (.fR,7)]⟩
private def e35 : PadEdge := ⟨⟨[true,false,true,false],[2],[false,false]⟩,⟨[true,false,true,false],[2],[false]⟩,6495,[
  (.fR,7)]⟩
private def e36 : PadEdge := ⟨⟨[true,true,false,false],[1],[false,false]⟩,⟨[true,true,false,false],[1],[false]⟩,210,[
  (.fR,7)]⟩
private def e37 : PadEdge := ⟨⟨[true,true,true,false],[2],[false,false]⟩,⟨[true,true,true,false],[2],[false]⟩,2175,[
  (.fR,7)]⟩
private def e38 : PadEdge := ⟨⟨[true,true,true,false],[2],[true,false]⟩,⟨[true,true,true,false],[2],[true]⟩,680,[
  (.fR,7)]⟩
private def others := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38]
private def keys : List PadKey := [
  .offset [false,false,false,false] [0],
  .offset [false,false,false,false] [1],
  .offset [false,false,false,false] [2],
  .offset [false,false,true,false] [0],
  .offset [false,false,true,false] [1],
  .offset [false,false,true,false] [2],
  .offset [false,true,false,false] [0],
  .offset [false,true,false,false] [1],
  .offset [false,true,false,false] [2],
  .offset [false,true,true,false] [1],
  .offset [false,true,true,false] [2],
  .offset [true,false,false,false] [0],
  .offset [true,false,false,false] [2],
  .offset [true,false,true,false] [0],
  .offset [true,false,true,false] [1],
  .offset [true,false,true,false] [2],
  .offset [true,true,false,false] [0],
  .offset [true,true,false,false] [1],
  .offset [true,true,false,false] [2],
  .offset [true,true,true,false] [1],
  .offset [true,true,true,false] [2],
  .term [0] [false,true] 0,
  .term [0] [false,true] 1,
  .term [0] [true] 0,
  .term [0] [true] 1,
  .term [0] [true,false] 0,
  .term [0] [true,false] 1,
  .term [1] [] 0,
  .term [1] [] 1,
  .term [1] [false] 0,
  .term [1] [false] 1,
  .term [1] [false,false] 0,
  .term [1] [false,false] 1,
  .term [1] [false,true] 0,
  .term [1] [false,true] 1,
  .term [1] [true,true] 0,
  .term [1] [true,true] 1,
  .term [2] [] 0,
  .term [2] [] 1,
  .term [2] [false] 0,
  .term [2] [false] 1,
  .term [2] [false,false] 0,
  .term [2] [false,false] 1,
  .term [2] [true] 0,
  .term [2] [true] 1,
  .term [2] [true,false] 0,
  .term [2] [true,false] 1,
  .term [2] [true,true] 0,
  .term [2] [true,true] 1]
private def pos : Rule → ℕ
  | .fR => 7
  | .tR => 6
  | .f0 => 1
  | .f1 => 3
  | .f2 => 4
  | .t0 => 2
  | .t1 => 4
  | .t2 => 3
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem uses (r : Rule) : (r,pos r) ∈ e0.path := by cases r <;> decide
private theorem valid : (e0::others).all goodPadEdge = true := by decide
private theorem shape : (e0::others).all (goodShape 4 1) = true := by decide
private theorem endsFalse : (e0::others).all (fun e => e.src.endsInFalse && e.dst.endsInFalse) = true := by decide
private theorem allKeys : (e0::others).all (usesKeys 1 keys) = true := by decide
private theorem bal0 : (keys.drop 0 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal10 : (keys.drop 10 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal20 : (keys.drop 20 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal30 : (keys.drop 30 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal40 : (keys.drop 40 |>.take 10).all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by decide
private theorem balances : keys.all (fun j => tally 1 (e0::others) PadEdge.src j == tally 1 (e0::others) PadEdge.dst j) = true := by
  change ((keys.drop 0 |>.take 10) ++ (keys.drop 10 |>.take 10) ++ (keys.drop 20 |>.take 10) ++ (keys.drop 30 |>.take 10) ++ (keys.drop 40 |>.take 10)).all _ = true
  simp only [List.all_append,bal0,bal10,bal20,bal30,bal40,Bool.and_self]

/-- The 39 weighted derivations balance the degree-one model, with all eleven
rules occurring in the first derivation. -/
theorem no_strict_of_binary_trit_moments (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (m : PadModelWhere I 4 1 1 PadPoint.endsInFalse) : ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_pad_point_where I hw h00 PadPoint.endsInFalse m keys e0 others valid shape endsFalse allKeys balances pos uses (by decide)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_binary_trit_moments
