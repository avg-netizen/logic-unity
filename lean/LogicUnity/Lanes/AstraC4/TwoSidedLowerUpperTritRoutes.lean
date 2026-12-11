import LogicUnity.Lanes.AstraC4.TwoSidedTritLayout

/-! Weighted marked paths for a binary prefix between two trits. -/

namespace LogicUnity.Lanes.AstraC4.TwoSidedLowerUpperTritRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def allow (e : PadPoint) : Bool := twoSidedTritAllowed lowerTrit upperTrit e.trits

def e0 : PadEdge :=
  ⟨⟨[true,false,false],[1,2],[]⟩, ⟨[true,true,true],[0,1],[]⟩,
  47828, [
  (.f2,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),
  (.l2,0),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.tR,6),(.f2,5),(.fR,6)]⟩

def pos : Rule → ℕ
  | .fR => 6
  | .tR => 6
  | .f0 => 1
  | .f1 => 1
  | .f2 => 5
  | .t0 => 2
  | .t1 => 1
  | .t2 => 5
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0

theorem uses (r : Rule) : (r, pos r) ∈ e0.path := by cases r <;> decide

theorem positive : 0 < e0.weight := by decide

private def e1 : PadEdge :=
  ⟨⟨[false,false,false],[0,1],[false]⟩, ⟨[false,false,false],[0,1],[]⟩,
  28524, [
  (.fR,6)]⟩

private def e2 : PadEdge :=
  ⟨⟨[false,false,false],[0,1],[false,true,true]⟩, ⟨[true,false,false],[1,2],[false,false,true]⟩,
  25872, [
  (.l0,0),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.tR,8),(.t2,7),(.f2,6),(.t1,5)]⟩

private def e3 : PadEdge :=
  ⟨⟨[false,false,false],[0,1],[false,true,true]⟩, ⟨[false,true,true],[0,1],[true,false,true,false]⟩,
  25445, [
  (.f1,4),(.f0,3),(.f0,2),(.l0,0),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),
  (.f1,2),(.f0,1),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5)]⟩

private def e4 : PadEdge :=
  ⟨⟨[false,false,false],[0,1],[true,true,false]⟩, ⟨[false,false,false],[0,1],[true,true]⟩,
  197, [
  (.fR,8)]⟩

private def e5 : PadEdge :=
  ⟨⟨[false,false,false],[0,1],[false,true,true,true]⟩, ⟨[true,false,false],[1,2],[false,false,true,true]⟩,
  427, [
  (.l0,0),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5)]⟩

private def e6 : PadEdge :=
  ⟨⟨[false,false,false],[0,1],[true,true,true,true]⟩, ⟨[true,false,false],[1,2],[true,true,true,true]⟩,
  624, [
  (.l0,0),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e7 : PadEdge :=
  ⟨⟨[false,false,false],[0,2],[true,true]⟩, ⟨[true,false,true],[1,1],[false,true]⟩,
  496, [
  (.l0,0),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,7),(.t2,6),(.f2,5)]⟩

private def e8 : PadEdge :=
  ⟨⟨[false,false,false],[0,2],[true,true]⟩, ⟨[true,true,true],[0,2],[false,false]⟩,
  15265, [
  (.f2,4),(.f1,3),(.f0,2),(.l0,0),(.t0,1),(.l1,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),
  (.f1,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),
  (.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.fR,8),(.tR,7),(.f2,6),(.t1,5)]⟩

private def e9 : PadEdge :=
  ⟨⟨[false,false,false],[0,2],[true,true]⟩, ⟨[true,true,true],[0,2],[false]⟩,
  18128, [
  (.f2,4),(.f1,3),(.f0,2),(.l0,0),(.t0,1),(.l1,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),
  (.f1,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),
  (.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.fR,8),(.tR,7),(.f2,6),(.t1,5),(.fR,7)]⟩

private def e10 : PadEdge :=
  ⟨⟨[false,false,false],[0,2],[false,false,true]⟩, ⟨[false,true,true],[0,2],[true]⟩,
  163164, [
  (.f2,4),(.f1,3),(.f0,2),(.l0,0),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),
  (.f1,2),(.f0,1),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.fR,8),(.fR,7)]⟩

private def e11 : PadEdge :=
  ⟨⟨[false,false,false],[0,2],[true,false,false]⟩, ⟨[false,false,false],[0,2],[true]⟩,
  570, [
  (.fR,8),(.fR,7)]⟩

private def e12 : PadEdge :=
  ⟨⟨[false,false,false],[0,2],[true,true,false]⟩, ⟨[true,true,true],[0,2],[false,false]⟩,
  153, [
  (.f2,4),(.f1,3),(.f0,2),(.l0,0),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,9),
  (.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.fR,8),(.tR,7),(.f2,6),(.t1,5)]⟩

private def e13 : PadEdge :=
  ⟨⟨[false,false,false],[0,2],[true,true,true]⟩, ⟨[true,false,true],[1,1],[false,true,true]⟩,
  1724, [
  (.l0,0),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,8),(.t2,7),(.t2,6),(.f2,5)]⟩

private def e14 : PadEdge :=
  ⟨⟨[false,false,false],[0,2],[true,true,false,false]⟩, ⟨[false,false,false],[0,2],[true,true,false]⟩,
  153, [
  (.fR,9)]⟩

private def e15 : PadEdge :=
  ⟨⟨[false,false,false],[0,2],[true,true,true,false]⟩, ⟨[false,false,false],[0,2],[true,true,true]⟩,
  649, [
  (.fR,9)]⟩

private def e16 : PadEdge :=
  ⟨⟨[false,false,false],[1,1],[false,false,false]⟩, ⟨[false,false,false],[1,1],[false]⟩,
  143, [
  (.fR,8),(.fR,7)]⟩

private def e17 : PadEdge :=
  ⟨⟨[false,false,false],[1,1],[false,true,false]⟩, ⟨[false,false,false],[1,1],[false,true]⟩,
  427, [
  (.fR,8)]⟩

private def e18 : PadEdge :=
  ⟨⟨[false,false,false],[1,1],[false,true,true]⟩, ⟨[false,false,false],[0,1],[false,false,false,true]⟩,
  855, [
  (.l1,0),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5)]⟩

private def e19 : PadEdge :=
  ⟨⟨[false,false,false],[1,1],[false,true,true]⟩, ⟨[true,false,false],[1,1],[true,false,true,false]⟩,
  855, [
  (.f1,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.t0,1),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5)]⟩

private def e20 : PadEdge :=
  ⟨⟨[false,false,false],[1,2],[false,false,true]⟩, ⟨[false,false,false],[0,1],[true,false,true,false]⟩,
  25018, [
  (.l1,0),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5)]⟩

private def chunk1 : List PadEdge := [
  e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]

private theorem valid_chunk1 : chunk1.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk1 : chunk1.all (goodShape 3 2) = true := by decide

private theorem admitted_chunk1 : chunk1.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e21 : PadEdge :=
  ⟨⟨[false,false,false],[1,2],[false,false,true]⟩, ⟨[false,false,false],[0,1],[true,false,true]⟩,
  854, [
  (.l1,0),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.fR,9)]⟩

private def e22 : PadEdge :=
  ⟨⟨[false,false,false],[1,2],[false,false,true,true]⟩, ⟨[true,false,false],[1,2],[true,false,false]⟩,
  427, [
  (.f2,4),(.f1,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),
  (.f1,4),(.f0,3),(.f0,2),(.t0,1),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.fR,10),(.fR,9)]⟩

private def e23 : PadEdge :=
  ⟨⟨[false,false,false],[1,2],[true,false,false,true]⟩, ⟨[false,false,false],[0,1],[true,true,true,true]⟩,
  624, [
  (.l1,0),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.fR,10)]⟩

private def e24 : PadEdge :=
  ⟨⟨[false,false,true],[0,1],[true,true]⟩, ⟨[true,false,false],[0,2],[true,false,false]⟩,
  2280, [
  (.t1,4),(.f2,3),(.f1,2),(.l0,0),(.t0,1),(.l1,0),(.tR,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),
  (.f1,1),(.tR,8),(.f2,7),(.t1,6),(.t2,5)]⟩

private def e25 : PadEdge :=
  ⟨⟨[false,false,true],[0,1],[false,true,true]⟩, ⟨[true,false,false],[0,2],[false,false,false]⟩,
  279, [
  (.t1,4),(.f2,3),(.f1,2),(.l0,0),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),
  (.f2,2),(.f1,1),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.fR,9)]⟩

private def e26 : PadEdge :=
  ⟨⟨[false,false,true],[0,1],[true,false,true]⟩, ⟨[true,true,false],[1,1],[false]⟩,
  25872, [
  (.l0,0),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.tR,8),(.f2,7),(.t1,6),(.f2,5),(.fR,8),(.fR,7)]⟩

private def e27 : PadEdge :=
  ⟨⟨[false,false,true],[0,1],[true,true,false]⟩, ⟨[true,true,false],[1,1],[false,true]⟩,
  18081, [
  (.l0,0),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.fR,8),(.tR,7),(.t2,6),(.f2,5)]⟩

private def e28 : PadEdge :=
  ⟨⟨[false,false,true],[0,1],[false,true,true,true]⟩, ⟨[true,false,false],[1,1],[false,false,false]⟩,
  6636, [
  (.t1,4),(.f2,3),(.f1,2),(.l0,0),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),
  (.t1,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.fR,10),
  (.fR,9),(.tR,8),(.f2,7),(.t1,6),(.f2,5)]⟩

private def e29 : PadEdge :=
  ⟨⟨[false,false,true],[0,1],[true,false,false,true]⟩, ⟨[false,false,false],[1,1],[false,false,false]⟩,
  143, [
  (.t1,4),(.f2,3),(.f1,2),(.l0,0),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),
  (.t1,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,10),
  (.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.fR,10),(.fR,9)]⟩

private def e30 : PadEdge :=
  ⟨⟨[false,false,true],[0,1],[true,false,true,false]⟩, ⟨[false,false,true],[0,1],[true,false,true]⟩,
  25445, [
  (.fR,9)]⟩

private def e31 : PadEdge :=
  ⟨⟨[false,false,true],[0,1],[true,true,false,true]⟩, ⟨[true,true,false],[1,1],[false,true,false,false]⟩,
  570, [
  (.l0,0),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5)]⟩

private def e32 : PadEdge :=
  ⟨⟨[false,false,true],[0,2],[true]⟩, ⟨[true,true,false],[1,2],[true]⟩,
  145386, [
  (.l0,0),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.tR,6),(.t2,5)]⟩

private def e33 : PadEdge :=
  ⟨⟨[false,false,true],[0,2],[true]⟩, ⟨[false,false,false],[1,2],[true,true]⟩,
  7619, [
  (.t2,4),(.f2,3),(.f1,2),(.l0,0),(.t0,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,7),(.t2,6),(.t2,5)]⟩

private def e34 : PadEdge :=
  ⟨⟨[false,false,true],[0,2],[true,false]⟩, ⟨[true,true,false],[1,2],[true]⟩,
  17948, [
  (.l0,0),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.fR,7),(.tR,6),(.t2,5)]⟩

private def e35 : PadEdge :=
  ⟨⟨[false,false,true],[0,2],[false,false,true]⟩, ⟨[true,true,false],[1,1],[true,true]⟩,
  629, [
  (.l0,0),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.fR,8)]⟩

private def e36 : PadEdge :=
  ⟨⟨[false,false,true],[0,2],[true,true,false]⟩, ⟨[false,false,true],[0,2],[true,true]⟩,
  702, [
  (.fR,8)]⟩

private def e37 : PadEdge :=
  ⟨⟨[false,false,true],[0,2],[true,true,true]⟩, ⟨[true,true,false],[1,2],[true,true,true]⟩,
  427, [
  (.l0,0),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.tR,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e38 : PadEdge :=
  ⟨⟨[false,false,true],[0,2],[false,false,true,true]⟩, ⟨[true,true,false],[1,1],[true,true,false,true]⟩,
  649, [
  (.l0,0),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5)]⟩

private def e39 : PadEdge :=
  ⟨⟨[false,false,true],[0,2],[false,false,true,true]⟩, ⟨[true,false,false],[0,2],[true,true,true,false]⟩,
  17755, [
  (.t2,4),(.f2,3),(.f1,2),(.l0,0),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.fR,10)]⟩

private def e40 : PadEdge :=
  ⟨⟨[false,false,true],[0,2],[true,false,true,true]⟩, ⟨[true,true,false],[1,2],[true,false,false,true]⟩,
  459, [
  (.l0,0),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5)]⟩

private def chunk2 : List PadEdge := [
  e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40]

private theorem valid_chunk2 : chunk2.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk2 : chunk2.all (goodShape 3 2) = true := by decide

private theorem admitted_chunk2 : chunk2.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e41 : PadEdge :=
  ⟨⟨[false,false,true],[1,1],[false,true]⟩, ⟨[true,false,true],[1,2],[]⟩,
  2928, [
  (.t1,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),
  (.f0,2),(.t0,1),(.fR,8),(.tR,7),(.f2,6),(.t1,5),(.fR,7),(.fR,6)]⟩

private def e42 : PadEdge :=
  ⟨⟨[false,false,true],[1,1],[true,false,true]⟩, ⟨[true,false,true],[1,2],[true]⟩,
  104, [
  (.t1,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),
  (.f1,3),(.f0,2),(.t0,1),(.fR,9),(.fR,8),(.fR,7),(.tR,6),(.t2,5)]⟩

private def e43 : PadEdge :=
  ⟨⟨[false,false,true],[1,2],[]⟩, ⟨[false,false,true],[0,1],[false]⟩,
  28524, [
  (.l1,0),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.tR,6),(.f2,5)]⟩

private def e44 : PadEdge :=
  ⟨⟨[false,false,true],[1,2],[true]⟩, ⟨[false,false,true],[0,1],[false,true]⟩,
  19125, [
  (.l1,0),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.tR,7),(.t2,6),(.f2,5)]⟩

private def e45 : PadEdge :=
  ⟨⟨[false,false,true],[1,2],[true,false,false]⟩, ⟨[false,false,true],[0,1],[false,true]⟩,
  32, [
  (.l1,0),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.f2,5)]⟩

private def e46 : PadEdge :=
  ⟨⟨[false,false,true],[1,2],[true,true,true]⟩, ⟨[false,false,true],[0,1],[false,true,true,true]⟩,
  5408, [
  (.l1,0),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5)]⟩

private def e47 : PadEdge :=
  ⟨⟨[false,false,true],[1,2],[true,false,false,true]⟩, ⟨[true,false,false],[0,1],[true,true,false,false]⟩,
  373, [
  (.t2,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),
  (.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.fR,10)]⟩

private def e48 : PadEdge :=
  ⟨⟨[false,true,false],[0,1],[false]⟩, ⟨[true,true,true],[1,2],[]⟩,
  8664, [
  (.l0,0),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.fR,6),(.tR,5)]⟩

private def e49 : PadEdge :=
  ⟨⟨[false,true,false],[0,1],[false,true]⟩, ⟨[true,true,true],[1,2],[false]⟩,
  7712, [
  (.l0,0),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.tR,7),(.f2,6),(.t1,5),(.fR,7)]⟩

private def e50 : PadEdge :=
  ⟨⟨[false,true,false],[0,1],[true,true]⟩, ⟨[true,false,true],[0,2],[true,true,true]⟩,
  17230, [
  (.f1,4),(.t0,3),(.f1,2),(.l0,0),(.t0,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),
  (.f1,1),(.tR,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e51 : PadEdge :=
  ⟨⟨[false,true,false],[0,1],[false,true,true]⟩, ⟨[true,true,true],[1,2],[false,false,true]⟩,
  997, [
  (.l0,0),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.tR,8),(.t2,7),(.f2,6),(.t1,5)]⟩

private def e52 : PadEdge :=
  ⟨⟨[false,true,false],[0,1],[false,true,true]⟩, ⟨[true,false,true],[0,2],[false,true,true,false]⟩,
  997, [
  (.f1,4),(.t0,3),(.f1,2),(.l0,0),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),
  (.f2,2),(.f1,1),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5)]⟩

private def e53 : PadEdge :=
  ⟨⟨[false,true,false],[0,1],[true,false,true]⟩, ⟨[true,true,true],[1,2],[true]⟩,
  427, [
  (.l0,0),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.fR,8),(.fR,7)]⟩

private def e54 : PadEdge :=
  ⟨⟨[false,true,false],[0,1],[true,true,false]⟩, ⟨[false,true,false],[0,1],[true,true]⟩,
  19313, [
  (.fR,8)]⟩

private def e55 : PadEdge :=
  ⟨⟨[false,true,false],[0,1],[true,true,false]⟩, ⟨[true,true,true],[1,2],[true,true]⟩,
  14033, [
  (.l0,0),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.fR,8),(.tR,7),(.t2,6),(.t2,5)]⟩

private def e56 : PadEdge :=
  ⟨⟨[false,true,false],[0,1],[false,false,false,true]⟩, ⟨[true,true,true],[1,1],[true,false,true,false]⟩,
  855, [
  (.l0,0),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5)]⟩

private def e57 : PadEdge :=
  ⟨⟨[false,true,false],[0,1],[true,false,true,false]⟩, ⟨[true,true,true],[1,2],[true,false]⟩,
  25445, [
  (.l0,0),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.fR,8)]⟩

private def e58 : PadEdge :=
  ⟨⟨[false,true,false],[0,2],[true]⟩, ⟨[true,true,false],[0,1],[false]⟩,
  37817, [
  (.f2,4),(.t1,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),
  (.fR,7),(.tR,6),(.f2,5)]⟩

private def e59 : PadEdge :=
  ⟨⟨[false,true,false],[0,2],[false,false,true]⟩, ⟨[false,false,true],[0,1],[false,true,true]⟩,
  629, [
  (.f2,4),(.t1,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),
  (.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.tR,8),(.t2,7),(.t2,6),(.f2,5)]⟩

private def e60 : PadEdge :=
  ⟨⟨[false,true,false],[0,2],[true,true,true]⟩, ⟨[false,false,true],[0,2],[false,false]⟩,
  3806, [
  (.f2,4),(.t1,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),
  (.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.fR,10),(.fR,9),(.fR,8),(.tR,7),
  (.f2,6),(.t1,5)]⟩

private def chunk3 : List PadEdge := [
  e41,e42,e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59,e60]

private theorem valid_chunk3 : chunk3.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk3 : chunk3.all (goodShape 3 2) = true := by decide

private theorem admitted_chunk3 : chunk3.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e61 : PadEdge :=
  ⟨⟨[false,true,false],[0,2],[true,false,false,true]⟩, ⟨[false,false,true],[0,1],[true,false,false,true]⟩,
  143, [
  (.f2,4),(.t1,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),
  (.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.fR,11),(.tR,10),
  (.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.fR,10)]⟩

private def e62 : PadEdge :=
  ⟨⟨[false,true,false],[0,2],[true,false,true,true]⟩, ⟨[true,true,false],[1,1],[false,true]⟩,
  7870, [
  (.f2,4),(.t1,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),
  (.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,11),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.fR,8),(.tR,7),(.t2,6),(.f2,5)]⟩

private def e63 : PadEdge :=
  ⟨⟨[false,true,false],[1,1],[false,true]⟩, ⟨[false,false,true],[0,2],[true,false]⟩,
  17948, [
  (.l1,0),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.fR,8)]⟩

private def e64 : PadEdge :=
  ⟨⟨[false,true,false],[1,1],[true,true]⟩, ⟨[false,false,true],[0,2],[true,true,true]⟩,
  1140, [
  (.l1,0),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.tR,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e65 : PadEdge :=
  ⟨⟨[false,true,false],[1,1],[true,false,true]⟩, ⟨[false,false,true],[0,2],[true,true,false,false]⟩,
  153, [
  (.l1,0),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5)]⟩

private def e66 : PadEdge :=
  ⟨⟨[false,true,false],[1,1],[true,false,true]⟩, ⟨[false,false,true],[0,2],[true,true,false]⟩,
  702, [
  (.l1,0),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.fR,9)]⟩

private def e67 : PadEdge :=
  ⟨⟨[false,true,false],[1,1],[false,true,false,false]⟩, ⟨[false,false,true],[0,2],[true,false,false]⟩,
  570, [
  (.l1,0),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.fR,10),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5)]⟩

private def e68 : PadEdge :=
  ⟨⟨[false,true,false],[1,1],[true,true,false,true]⟩, ⟨[false,false,true],[0,2],[true,true,true,false]⟩,
  649, [
  (.l1,0),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.fR,10)]⟩

private def e69 : PadEdge :=
  ⟨⟨[false,true,false],[1,2],[true,true,true]⟩, ⟨[true,true,true],[1,1],[false,false,false,true]⟩,
  427, [
  (.f2,4),(.t1,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),
  (.t0,3),(.f1,2),(.t0,1),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5)]⟩

private def e70 : PadEdge :=
  ⟨⟨[false,true,false],[1,2],[true,true,true,true]⟩, ⟨[true,false,true],[1,1],[false,false,true,true]⟩,
  197, [
  (.f2,4),(.t1,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),
  (.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),
  (.t1,2),(.t2,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),
  (.t1,2),(.f2,1),(.l1,0),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),
  (.t0,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.fR,10)]⟩

private def e71 : PadEdge :=
  ⟨⟨[false,true,true],[0,1],[false,true]⟩, ⟨[true,true,false],[0,2],[true,true]⟩,
  18403, [
  (.t1,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),
  (.f1,1),(.fR,8),(.tR,7),(.t2,6),(.t2,5)]⟩

private def e72 : PadEdge :=
  ⟨⟨[false,true,true],[0,1],[false,true]⟩, ⟨[false,true,false],[1,2],[true,false,false]⟩,
  32, [
  (.t1,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),
  (.f1,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),
  (.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.tR,8),(.f2,7),(.t1,6),(.t2,5)]⟩

private def e73 : PadEdge :=
  ⟨⟨[false,true,true],[0,1],[false,true,true]⟩, ⟨[true,true,false],[0,2],[true,true,false,false]⟩,
  153, [
  (.t1,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),
  (.t0,2),(.f1,1),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5)]⟩

private def e74 : PadEdge :=
  ⟨⟨[false,true,true],[0,1],[false,true,true,true]⟩, ⟨[true,false,true],[0,1],[false,true]⟩,
  15521, [
  (.t1,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),
  (.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),
  (.t2,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.fR,12),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.fR,10),
  (.fR,9),(.fR,8),(.tR,7),(.t2,6),(.f2,5)]⟩

private def e75 : PadEdge :=
  ⟨⟨[false,true,true],[0,2],[]⟩, ⟨[true,true,true],[0,1],[false]⟩,
  19025, [
  (.t2,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.tR,6),
  (.f2,5)]⟩

private def e76 : PadEdge :=
  ⟨⟨[false,true,true],[0,2],[true]⟩, ⟨[true,true,true],[0,1],[false,true]⟩,
  90508, [
  (.t2,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),
  (.tR,7),(.t2,6),(.f2,5)]⟩

private def e77 : PadEdge :=
  ⟨⟨[false,true,true],[0,2],[false,false]⟩, ⟨[true,true,true],[0,1],[false]⟩,
  15432, [
  (.t2,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),
  (.f1,1),(.tR,6),(.f2,5)]⟩

private def e78 : PadEdge :=
  ⟨⟨[false,true,true],[0,2],[true,true]⟩, ⟨[true,true,true],[0,1],[false,true,true]⟩,
  1950, [
  (.t2,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),
  (.f1,1),(.tR,8),(.t2,7),(.t2,6),(.f2,5)]⟩

private def e79 : PadEdge :=
  ⟨⟨[false,true,true],[0,2],[false,false,true]⟩, ⟨[false,true,false],[0,1],[false,true]⟩,
  6990, [
  (.t2,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),
  (.t0,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,10),(.fR,9),(.tR,8),
  (.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.fR,8),(.tR,7),(.t2,6),(.f2,5)]⟩

private def e80 : PadEdge :=
  ⟨⟨[false,true,true],[0,2],[true,true,true]⟩, ⟨[true,true,true],[0,1],[false,true,true,true]⟩,
  16749, [
  (.t2,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),
  (.t0,2),(.f1,1),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5)]⟩

private def chunk4 : List PadEdge := [
  e61,e62,e63,e64,e65,e66,e67,e68,e69,e70,e71,e72,e73,e74,e75,e76,e77,e78,e79,e80]

private theorem valid_chunk4 : chunk4.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk4 : chunk4.all (goodShape 3 2) = true := by decide

private theorem admitted_chunk4 : chunk4.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e81 : PadEdge :=
  ⟨⟨[false,true,true],[0,2],[true,true,true]⟩, ⟨[false,false,true],[1,1],[true,true,true,true]⟩,
  997, [
  (.t2,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),
  (.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),
  (.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),
  (.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),
  (.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.fR,12),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),
  (.f1,6),(.t0,5),(.fR,10)]⟩

private def e82 : PadEdge :=
  ⟨⟨[false,true,true],[0,2],[false,true,true,false]⟩, ⟨[true,true,true],[1,1],[true,true,true,true]⟩,
  997, [
  (.t2,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),
  (.l2,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),
  (.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),
  (.fR,10)]⟩

private def e83 : PadEdge :=
  ⟨⟨[false,true,true],[0,2],[true,false,false,true]⟩, ⟨[true,true,true],[0,1],[false,false,false,true]⟩,
  18135, [
  (.t2,4),(.t2,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),
  (.f1,3),(.t0,2),(.f1,1),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5)]⟩

private def e84 : PadEdge :=
  ⟨⟨[false,true,true],[1,1],[false]⟩, ⟨[false,true,false],[0,2],[]⟩,
  19025, [
  (.l1,0),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.fR,7),(.fR,6),(.tR,5)]⟩

private def e85 : PadEdge :=
  ⟨⟨[false,true,true],[1,1],[false,true,true]⟩, ⟨[false,true,false],[0,1],[true,true,false,true]⟩,
  570, [
  (.l1,0),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5)]⟩

private def e86 : PadEdge :=
  ⟨⟨[false,true,true],[1,1],[false,false,false,true]⟩, ⟨[true,true,true],[1,2],[false,true,true]⟩,
  427, [
  (.t1,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),
  (.f1,4),(.t0,3),(.f1,2),(.t0,1),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.fR,9)]⟩

private def e87 : PadEdge :=
  ⟨⟨[false,true,true],[1,1],[true,true,true,true]⟩, ⟨[false,false,true],[1,2],[true,false,false,true]⟩,
  997, [
  (.t1,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),
  (.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),
  (.t1,2),(.t2,1),(.l2,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),
  (.t1,2),(.f2,1),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.fR,11),(.fR,10)]⟩

private def e88 : PadEdge :=
  ⟨⟨[false,true,true],[1,2],[]⟩, ⟨[true,true,false],[0,1],[]⟩,
  88021, [
  (.t2,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),
  (.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.fR,7),(.tR,6),(.f2,5),(.fR,6)]⟩

private def e89 : PadEdge :=
  ⟨⟨[false,true,true],[1,2],[true,true]⟩, ⟨[false,true,false],[0,2],[true,true,true]⟩,
  7619, [
  (.l1,0),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.tR,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e90 : PadEdge :=
  ⟨⟨[false,true,true],[1,2],[true,true]⟩, ⟨[true,true,false],[0,1],[false,false,false,true]⟩,
  855, [
  (.t2,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.tR,9),
  (.t2,8),(.f2,7),(.t1,6),(.f2,5)]⟩

private def e91 : PadEdge :=
  ⟨⟨[false,true,true],[1,2],[false,false,true]⟩, ⟨[false,true,false],[0,2],[false,true,true,false]⟩,
  997, [
  (.l1,0),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5)]⟩

private def e92 : PadEdge :=
  ⟨⟨[false,true,true],[1,2],[true,true,true]⟩, ⟨[false,false,true],[0,2],[false,false]⟩,
  11626, [
  (.t2,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),
  (.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),
  (.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.fR,12),(.fR,11),
  (.fR,10),(.fR,9),(.fR,8),(.tR,7),(.f2,6),(.t1,5)]⟩

private def e93 : PadEdge :=
  ⟨⟨[false,true,true],[1,2],[true,false,false,true]⟩, ⟨[false,true,false],[0,2],[true,false,true,true]⟩,
  165, [
  (.l1,0),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.fR,10)]⟩

private def e94 : PadEdge :=
  ⟨⟨[true,false,false],[0,1],[true,false,true]⟩, ⟨[true,false,false],[1,1],[false]⟩,
  427, [
  (.f1,4),(.f0,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.fR,10),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,8),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.fR,7),(.tR,6),(.f2,5)]⟩

private def e95 : PadEdge :=
  ⟨⟨[true,false,false],[0,1],[true,true,false]⟩, ⟨[true,false,false],[1,1],[]⟩,
  176, [
  (.f1,4),(.f0,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.fR,9),(.fR,8),(.fR,7),(.tR,6),
  (.f2,5),(.fR,6)]⟩

private def e96 : PadEdge :=
  ⟨⟨[true,false,false],[0,1],[false,false,false,true]⟩, ⟨[true,true,true],[0,2],[true,true,false,false]⟩,
  855, [
  (.f1,4),(.f0,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),
  (.f1,3),(.t0,2),(.f1,1),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5)]⟩

private def e97 : PadEdge :=
  ⟨⟨[true,false,false],[0,1],[true,true,false,false]⟩, ⟨[true,false,false],[0,1],[true,true,false]⟩,
  373, [
  (.fR,9)]⟩

private def e98 : PadEdge :=
  ⟨⟨[true,false,false],[0,1],[true,true,false,true]⟩, ⟨[false,true,true],[0,1],[false]⟩,
  570, [
  (.f1,4),(.f0,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,10),(.fR,9),(.fR,8),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.fR,7),(.tR,6),(.f2,5)]⟩

private def e99 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[]⟩, ⟨[false,false,false],[1,2],[]⟩,
  19025, [
  (.f2,4),(.f1,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.fR,6),(.tR,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,5)]⟩

private def e100 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[false]⟩, ⟨[false,false,false],[1,2],[]⟩,
  279, [
  (.f2,4),(.f1,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.tR,5)]⟩

private def chunk5 : List PadEdge := [
  e81,e82,e83,e84,e85,e86,e87,e88,e89,e90,e91,e92,e93,e94,e95,e96,e97,e98,e99,e100]

private theorem valid_chunk5 : chunk5.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk5 : chunk5.all (goodShape 3 2) = true := by decide

private theorem admitted_chunk5 : chunk5.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e101 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[true,false]⟩, ⟨[true,false,false],[0,2],[true]⟩,
  5113, [
  (.fR,7)]⟩

private def e102 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[true,true]⟩, ⟨[false,false,false],[1,1],[true,true]⟩,
  570, [
  (.f2,4),(.f1,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),
  (.f2,1),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.fR,8)]⟩

private def e103 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[true,true]⟩, ⟨[false,false,false],[0,1],[false,true,true]⟩,
  19081, [
  (.f2,4),(.f1,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.fR,9),(.tR,8),
  (.t2,7),(.t2,6),(.f2,5)]⟩

private def e104 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[false,false,false]⟩, ⟨[true,false,false],[0,2],[false]⟩,
  279, [
  (.fR,8),(.fR,7)]⟩

private def e105 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[true,false,false]⟩, ⟨[true,false,false],[0,2],[true]⟩,
  1710, [
  (.fR,8),(.fR,7)]⟩

private def e106 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[true,true,true]⟩, ⟨[false,false,false],[0,1],[false,true,true]⟩,
  34033, [
  (.f2,4),(.f1,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.fR,10),(.fR,9)]⟩

private def e107 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[false,true,true,false]⟩, ⟨[false,false,false],[1,1],[false,true,false,false]⟩,
  570, [
  (.f2,4),(.f1,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),
  (.f2,3),(.t1,2),(.f2,1),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5)]⟩

private def e108 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[false,true,true,false]⟩, ⟨[false,false,false],[1,1],[false,true,false]⟩,
  427, [
  (.f2,4),(.f1,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),
  (.f2,3),(.t1,2),(.f2,1),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.fR,9)]⟩

private def e109 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[true,false,false,false]⟩, ⟨[true,false,false],[0,2],[true,false]⟩,
  5113, [
  (.fR,9),(.fR,8)]⟩

private def e110 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[true,true,true,false]⟩, ⟨[true,false,false],[0,2],[true,true,true]⟩,
  17106, [
  (.fR,9)]⟩

private def e111 : PadEdge :=
  ⟨⟨[true,false,false],[0,2],[true,true,true,true]⟩, ⟨[true,true,false],[0,2],[true,true,true,true]⟩,
  5113, [
  (.f2,4),(.f1,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),
  (.f0,1),(.l0,0),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),
  (.f1,1),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e112 : PadEdge :=
  ⟨⟨[true,false,false],[1,1],[]⟩, ⟨[false,true,true],[0,1],[false]⟩,
  176, [
  (.l1,0),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.tR,6),(.f2,5)]⟩

private def e113 : PadEdge :=
  ⟨⟨[true,false,false],[1,1],[false]⟩, ⟨[false,true,true],[0,1],[false]⟩,
  7206, [
  (.l1,0),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.fR,7),(.tR,6),(.f2,5)]⟩

private def e114 : PadEdge :=
  ⟨⟨[true,false,false],[1,1],[false,true]⟩, ⟨[false,true,true],[0,1],[false]⟩,
  712, [
  (.l1,0),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.tR,8),(.f2,7),(.t1,6),(.f2,5),(.fR,8),(.fR,7)]⟩

private def e115 : PadEdge :=
  ⟨⟨[true,false,false],[1,1],[false,false,false]⟩, ⟨[true,false,false],[1,1],[false]⟩,
  6636, [
  (.fR,8),(.fR,7)]⟩

private def e116 : PadEdge :=
  ⟨⟨[true,false,false],[1,1],[false,true,false,false]⟩, ⟨[true,false,false],[1,1],[false,true]⟩,
  570, [
  (.fR,9),(.fR,8)]⟩

private def e117 : PadEdge :=
  ⟨⟨[false,false,false],[0,1],[]⟩, ⟨[true,false,false],[1,2],[]⟩,
  28524, [
  (.l0,0),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.tR,5)]⟩

private def e118 : PadEdge :=
  ⟨⟨[true,false,false],[1,2],[true,false]⟩, ⟨[true,false,false],[1,2],[true]⟩,
  459, [
  (.fR,7)]⟩

private def e119 : PadEdge :=
  ⟨⟨[true,false,false],[1,2],[true,true]⟩, ⟨[false,true,true],[0,2],[false,false,true]⟩,
  7619, [
  (.l1,0),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.tR,8),(.t2,7),(.f2,6),(.t1,5)]⟩

private def e120 : PadEdge :=
  ⟨⟨[true,false,false],[1,2],[true,false,false]⟩, ⟨[true,false,false],[1,2],[true,false]⟩,
  459, [
  (.fR,8)]⟩

private def chunk6 : List PadEdge := [
  e101,e102,e103,e104,e105,e106,e107,e108,e109,e110,e111,e112,e113,e114,e115,e116,e117,e118,e119,e120]

private theorem valid_chunk6 : chunk6.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk6 : chunk6.all (goodShape 3 2) = true := by decide

private theorem admitted_chunk6 : chunk6.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e121 : PadEdge :=
  ⟨⟨[true,false,false],[1,2],[true,true,true,true]⟩, ⟨[false,false,true],[1,1],[false,false,false,true]⟩,
  427, [
  (.f2,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),
  (.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),
  (.t2,2),(.t2,1),(.l2,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),
  (.t2,2),(.f2,1),(.l1,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),
  (.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),
  (.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,14),(.fR,13),(.fR,12),(.tR,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7),
  (.t1,6),(.f2,5)]⟩

private def e122 : PadEdge :=
  ⟨⟨[true,false,true],[0,1],[false,true]⟩, ⟨[false,false,false],[0,2],[true,true]⟩,
  35137, [
  (.t1,4),(.f2,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),
  (.f2,1),(.l1,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.fR,8),(.tR,7),
  (.t2,6),(.t2,5)]⟩

private def e123 : PadEdge :=
  ⟨⟨[true,false,true],[0,1],[false,true,true]⟩, ⟨[true,false,true],[1,1],[false,true]⟩,
  2147, [
  (.t1,4),(.f2,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,10),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,7),(.t2,6),
  (.f2,5)]⟩

private def e124 : PadEdge :=
  ⟨⟨[true,false,true],[0,2],[true]⟩, ⟨[false,false,true],[1,2],[]⟩,
  25596, [
  (.t2,4),(.f2,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.tR,7),(.f2,6),(.t1,5),(.fR,7),(.fR,6)]⟩

private def e125 : PadEdge :=
  ⟨⟨[true,false,true],[0,2],[false,false]⟩, ⟨[true,false,true],[0,2],[]⟩,
  15432, [
  (.fR,7),(.fR,6)]⟩

private def e126 : PadEdge :=
  ⟨⟨[true,false,true],[0,2],[true,true]⟩, ⟨[false,false,true],[1,2],[false,false,true]⟩,
  26869, [
  (.t2,4),(.f2,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),
  (.f2,1),(.tR,8),(.t2,7),(.f2,6),(.t1,5)]⟩

private def e127 : PadEdge :=
  ⟨⟨[true,false,true],[0,2],[true,false,false]⟩, ⟨[true,false,true],[0,2],[true]⟩,
  570, [
  (.fR,8),(.fR,7)]⟩

private def e128 : PadEdge :=
  ⟨⟨[true,false,true],[0,2],[true,false,false,true]⟩, ⟨[false,false,true],[1,1],[true,true,false,true]⟩,
  649, [
  (.t2,4),(.f2,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),
  (.t0,3),(.t1,2),(.f2,1),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5)]⟩

private def e129 : PadEdge :=
  ⟨⟨[true,false,true],[0,2],[true,false,false,true]⟩, ⟨[true,false,true],[1,2],[true,false]⟩,
  18199, [
  (.t2,4),(.f2,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),
  (.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),
  (.fR,10),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.fR,8)]⟩

private def e130 : PadEdge :=
  ⟨⟨[true,false,true],[0,2],[true,true,true,false]⟩, ⟨[true,false,true],[1,2],[true,true,true,false]⟩,
  649, [
  (.t2,4),(.f2,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),
  (.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.tR,10),
  (.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.fR,10)]⟩

private def e131 : PadEdge :=
  ⟨⟨[true,false,true],[0,2],[true,true,true,true]⟩, ⟨[true,true,false],[0,1],[false,true,false]⟩,
  722, [
  (.t2,4),(.f2,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),
  (.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),
  (.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),
  (.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),
  (.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),
  (.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.fR,13),(.fR,12),(.tR,11),(.f2,10),
  (.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.fR,11),(.fR,10),(.fR,9)]⟩

private def e132 : PadEdge :=
  ⟨⟨[true,false,true],[1,1],[true,true]⟩, ⟨[false,true,false],[0,2],[true,true,true]⟩,
  570, [
  (.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),
  (.t0,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,9),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),
  (.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.tR,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e133 : PadEdge :=
  ⟨⟨[true,false,true],[1,1],[false,true,true]⟩, ⟨[true,true,true],[0,2],[false,false]⟩,
  14, [
  (.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),
  (.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),
  (.f1,1),(.fR,10),(.fR,9),(.fR,8),(.tR,7),(.f2,6),(.t1,5)]⟩

private def e134 : PadEdge :=
  ⟨⟨[true,false,true],[1,1],[true,false,true]⟩, ⟨[false,true,true],[1,2],[true,true]⟩,
  855, [
  (.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),
  (.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.fR,9),(.fR,8),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),
  (.f1,1),(.l0,0),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),
  (.t2,4),(.t2,3),(.t2,2),(.f2,1),(.tR,7),(.t2,6),(.t2,5)]⟩

private def e135 : PadEdge :=
  ⟨⟨[true,false,true],[1,1],[false,false,false,true]⟩, ⟨[true,true,true],[0,1],[true,false,true]⟩,
  427, [
  (.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),
  (.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),
  (.f1,3),(.t0,2),(.f1,1),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.fR,9)]⟩

private def e136 : PadEdge :=
  ⟨⟨[true,false,true],[1,1],[false,false,true,true]⟩, ⟨[true,true,true],[0,1],[true,true]⟩,
  197, [
  (.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),
  (.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),
  (.f1,3),(.t0,2),(.f1,1),(.fR,11),(.fR,10),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.fR,8)]⟩

private def e137 : PadEdge :=
  ⟨⟨[true,false,true],[1,1],[true,false,true,false]⟩, ⟨[true,true,true],[0,2],[true]⟩,
  855, [
  (.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.fR,9),(.fR,8),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),
  (.t0,2),(.f1,1),(.fR,7),(.tR,6),(.t2,5)]⟩

private def e138 : PadEdge :=
  ⟨⟨[true,false,true],[1,1],[true,true,false,true]⟩, ⟨[false,true,false],[0,2],[true,true,true]⟩,
  649, [
  (.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,11),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),
  (.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,9),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),
  (.l2,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.f1,2),(.f0,1),(.tR,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e139 : PadEdge :=
  ⟨⟨[true,false,true],[1,1],[true,true,true,true]⟩, ⟨[false,true,true],[1,2],[true]⟩,
  997, [
  (.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),
  (.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),
  (.t2,2),(.t2,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),
  (.t2,2),(.f2,1),(.fR,12),(.fR,11),(.fR,10),(.fR,9),(.fR,8),(.fR,7),(.tR,6),(.t2,5)]⟩

private def e140 : PadEdge :=
  ⟨⟨[true,false,true],[1,2],[true,false]⟩, ⟨[true,false,true],[1,2],[true]⟩,
  18199, [
  (.fR,7)]⟩

private def chunk7 : List PadEdge := [
  e121,e122,e123,e124,e125,e126,e127,e128,e129,e130,e131,e132,e133,e134,e135,e136,e137,e138,e139,e140]

private theorem valid_chunk7 : chunk7.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk7 : chunk7.all (goodShape 3 2) = true := by decide

private theorem admitted_chunk7 : chunk7.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e141 : PadEdge :=
  ⟨⟨[true,false,true],[1,2],[false,false,true]⟩, ⟨[true,true,true],[0,2],[true,false,false,true]⟩,
  26869, [
  (.t2,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),
  (.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),
  (.f1,1),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5)]⟩

private def e142 : PadEdge :=
  ⟨⟨[true,false,true],[1,2],[true,false,false]⟩, ⟨[true,false,true],[1,2],[true]⟩,
  363, [
  (.fR,8),(.fR,7)]⟩

private def e143 : PadEdge :=
  ⟨⟨[true,false,true],[1,2],[true,true,true]⟩, ⟨[true,false,false],[0,1],[false,true,true,true]⟩,
  1655, [
  (.l1,0),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5)]⟩

private def e144 : PadEdge :=
  ⟨⟨[true,false,true],[1,2],[true,true,true,false]⟩, ⟨[true,false,true],[1,2],[true,true,true]⟩,
  7063, [
  (.fR,9)]⟩

private def e145 : PadEdge :=
  ⟨⟨[true,false,true],[1,2],[true,true,true,true]⟩, ⟨[true,true,false],[0,1],[false,true,true]⟩,
  197, [
  (.t2,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),
  (.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),
  (.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),
  (.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,13),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.fR,11),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.f2,5)]⟩

private def e146 : PadEdge :=
  ⟨⟨[true,true,false],[0,1],[]⟩, ⟨[false,false,true],[0,2],[true]⟩,
  117596, [
  (.f1,4),(.t0,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.fR,7),(.tR,6),(.t2,5)]⟩

private def e147 : PadEdge :=
  ⟨⟨[true,true,false],[0,1],[false]⟩, ⟨[true,true,false],[0,1],[]⟩,
  29575, [
  (.fR,6)]⟩

private def e148 : PadEdge :=
  ⟨⟨[true,true,false],[0,1],[false]⟩, ⟨[false,true,false],[1,1],[false]⟩,
  18882, [
  (.f1,4),(.t0,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.tR,6),(.f2,5)]⟩

private def e149 : PadEdge :=
  ⟨⟨[true,true,false],[0,1],[true,true]⟩, ⟨[false,true,false],[1,1],[false,true,true]⟩,
  2280, [
  (.f1,4),(.t0,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),
  (.f2,1),(.tR,8),(.t2,7),(.t2,6),(.f2,5)]⟩

private def e150 : PadEdge :=
  ⟨⟨[true,true,false],[0,1],[false,true,false]⟩, ⟨[true,true,false],[0,1],[false,true]⟩,
  722, [
  (.fR,8)]⟩

private def e151 : PadEdge :=
  ⟨⟨[true,true,false],[0,1],[true,true,false]⟩, ⟨[false,false,true],[0,2],[true,false,false,true]⟩,
  18278, [
  (.f1,4),(.t0,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.tR,9),
  (.t2,8),(.f2,7),(.t1,6),(.t2,5)]⟩

private def e152 : PadEdge :=
  ⟨⟨[true,true,false],[0,1],[false,true,true,true]⟩, ⟨[false,false,true],[0,2],[false,false,true,true]⟩,
  18404, [
  (.f1,4),(.t0,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),
  (.f0,2),(.f0,1),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.fR,11),(.fR,10)]⟩

private def e153 : PadEdge :=
  ⟨⟨[true,true,false],[0,2],[true]⟩, ⟨[true,true,true],[1,1],[false]⟩,
  22618, [
  (.f2,4),(.t1,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,8),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),
  (.f0,4),(.t0,3),(.f1,2),(.t0,1),(.fR,7),(.tR,6),(.f2,5)]⟩

private def e154 : PadEdge :=
  ⟨⟨[true,true,false],[0,2],[true,true,true]⟩, ⟨[false,true,false],[1,2],[true,false,false,true]⟩,
  165, [
  (.f2,4),(.t1,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),
  (.t2,2),(.f2,1),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5)]⟩

private def e155 : PadEdge :=
  ⟨⟨[true,true,false],[0,2],[true,false,false,true]⟩, ⟨[false,true,false],[1,2],[false,false,true,true]⟩,
  427, [
  (.f2,4),(.t1,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),
  (.t1,3),(.t2,2),(.f2,1),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5)]⟩

private def e156 : PadEdge :=
  ⟨⟨[true,true,false],[0,2],[true,false,true,true]⟩, ⟨[true,false,true],[0,1],[false,true]⟩,
  459, [
  (.f2,4),(.t1,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),
  (.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),
  (.t0,1),(.l1,0),(.fR,11),(.fR,10),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.fR,8),(.tR,7),(.t2,6),(.f2,5)]⟩

private def e157 : PadEdge :=
  ⟨⟨[true,true,false],[1,1],[]⟩, ⟨[true,false,false],[0,2],[true]⟩,
  44754, [
  (.l1,0),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.tR,6),(.t2,5)]⟩

private def e158 : PadEdge :=
  ⟨⟨[true,true,false],[1,1],[false]⟩, ⟨[true,true,false],[1,1],[]⟩,
  44754, [
  (.fR,6)]⟩

private def e159 : PadEdge :=
  ⟨⟨[true,true,false],[1,1],[false,true]⟩, ⟨[true,false,false],[0,2],[true]⟩,
  8288, [
  (.l1,0),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.fR,8),(.fR,7)]⟩

private def e160 : PadEdge :=
  ⟨⟨[true,true,false],[1,1],[true,true]⟩, ⟨[true,false,false],[0,2],[true,true,true]⟩,
  59, [
  (.l1,0),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.tR,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def chunk8 : List PadEdge := [
  e141,e142,e143,e144,e145,e146,e147,e148,e149,e150,e151,e152,e153,e154,e155,e156,e157,e158,e159,e160]

private theorem valid_chunk8 : chunk8.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk8 : chunk8.all (goodShape 3 2) = true := by decide

private theorem admitted_chunk8 : chunk8.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e161 : PadEdge :=
  ⟨⟨[true,true,false],[1,1],[false,true,true]⟩, ⟨[true,false,false],[0,2],[true,false,false,true]⟩,
  570, [
  (.l1,0),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5)]⟩

private def e162 : PadEdge :=
  ⟨⟨[true,true,false],[1,1],[true,false,true,false]⟩, ⟨[true,true,false],[1,1],[true,false,true]⟩,
  855, [
  (.fR,9)]⟩

private def e163 : PadEdge :=
  ⟨⟨[true,true,false],[1,2],[true]⟩, ⟨[false,false,false],[0,2],[false,false,true]⟩,
  163793, [
  (.f2,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.tR,8),(.t2,7),(.f2,6),(.t1,5)]⟩

private def e164 : PadEdge :=
  ⟨⟨[true,true,false],[1,2],[false,false,true,true]⟩, ⟨[false,false,false],[0,1],[true,false,true,false]⟩,
  427, [
  (.f2,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),
  (.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5)]⟩

private def e165 : PadEdge :=
  ⟨⟨[true,true,true],[0,1],[]⟩, ⟨[true,true,false],[0,1],[false]⟩,
  47828, [
  (.t1,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),
  (.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.fR,7),(.tR,6),(.f2,5)]⟩

private def e166 : PadEdge :=
  ⟨⟨[true,true,true],[0,1],[false]⟩, ⟨[false,true,true],[1,2],[]⟩,
  71645, [
  (.t1,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.tR,5)]⟩

private def e167 : PadEdge :=
  ⟨⟨[true,true,true],[0,1],[false,true]⟩, ⟨[false,true,true],[1,1],[false,true]⟩,
  20449, [
  (.t1,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),
  (.f2,1),(.fR,8),(.tR,7),(.t2,6),(.f2,5)]⟩

private def e168 : PadEdge :=
  ⟨⟨[true,true,true],[0,1],[false,true]⟩, ⟨[false,true,false],[0,1],[true,true,false]⟩,
  51624, [
  (.t1,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),
  (.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.tR,8),(.f2,7),
  (.f1,6),(.t0,5)]⟩

private def e169 : PadEdge :=
  ⟨⟨[true,true,true],[0,1],[false,false,false,true]⟩, ⟨[false,true,false],[0,1],[false,true,true,true]⟩,
  17176, [
  (.t1,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),
  (.f1,2),(.f0,1),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5)]⟩

private def e170 : PadEdge :=
  ⟨⟨[true,true,true],[0,1],[false,false,false,true]⟩, ⟨[true,true,true],[1,2],[false,false,true,true]⟩,
  959, [
  (.t1,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),
  (.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5)]⟩

private def e171 : PadEdge :=
  ⟨⟨[true,true,true],[0,1],[true,true,false,true]⟩, ⟨[false,true,true],[1,1],[true,true]⟩,
  570, [
  (.t1,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),
  (.t2,3),(.t2,2),(.f2,1),(.fR,10),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.fR,8)]⟩

private def e172 : PadEdge :=
  ⟨⟨[true,true,true],[0,2],[]⟩, ⟨[false,true,true],[1,2],[true]⟩,
  18128, [
  (.t2,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.tR,6),
  (.t2,5)]⟩

private def e173 : PadEdge :=
  ⟨⟨[true,true,true],[0,2],[false]⟩, ⟨[true,true,true],[0,2],[]⟩,
  18128, [
  (.fR,6)]⟩

private def e174 : PadEdge :=
  ⟨⟨[true,true,true],[0,2],[true]⟩, ⟨[false,true,false],[0,2],[true,true,true]⟩,
  13076, [
  (.t2,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.tR,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e175 : PadEdge :=
  ⟨⟨[true,true,true],[0,2],[true,true]⟩, ⟨[false,true,true],[1,2],[true,true,true]⟩,
  16453, [
  (.t2,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),
  (.f2,1),(.tR,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e176 : PadEdge :=
  ⟨⟨[true,true,true],[0,2],[true,true,true]⟩, ⟨[false,true,true],[1,2],[true,true,true,true]⟩,
  197, [
  (.t2,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),
  (.t2,2),(.f2,1),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e177 : PadEdge :=
  ⟨⟨[true,true,true],[0,2],[true,false,false,true]⟩, ⟨[false,true,false],[0,2],[true,false,true,true]⟩,
  8164, [
  (.t2,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.fR,10)]⟩

private def e178 : PadEdge :=
  ⟨⟨[true,true,true],[0,2],[true,true,false,false]⟩, ⟨[false,true,true],[1,2],[true,true,true]⟩,
  1008, [
  (.t2,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),
  (.t2,3),(.t2,2),(.f2,1),(.tR,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e179 : PadEdge :=
  ⟨⟨[true,true,true],[0,2],[true,true,true,true]⟩, ⟨[true,false,false],[0,2],[true,false,false,false]⟩,
  5113, [
  (.t2,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),
  (.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,14),(.t2,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),
  (.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),
  (.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,15),(.f2,14),(.t1,13),(.f2,12),
  (.f1,11),(.f0,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.fR,15),(.fR,14),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.fR,12),(.fR,11),(.fR,10)]⟩

private def e180 : PadEdge :=
  ⟨⟨[true,true,true],[1,1],[false]⟩, ⟨[true,false,true],[0,2],[]⟩,
  3593, [
  (.l1,0),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.fR,7),(.fR,6),(.tR,5)]⟩

private def chunk9 : List PadEdge := [
  e161,e162,e163,e164,e165,e166,e167,e168,e169,e170,e171,e172,e173,e174,e175,e176,e177,e178,e179,e180]

private theorem valid_chunk9 : chunk9.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk9 : chunk9.all (goodShape 3 2) = true := by decide

private theorem admitted_chunk9 : chunk9.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e181 : PadEdge :=
  ⟨⟨[true,true,true],[1,1],[false,true]⟩, ⟨[true,false,true],[0,1],[true,true,false]⟩,
  18081, [
  (.l1,0),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.tR,8),(.f2,7),(.f1,6),(.t0,5)]⟩

private def e182 : PadEdge :=
  ⟨⟨[true,true,true],[1,1],[false,true]⟩, ⟨[true,false,true],[0,1],[true,true]⟩,
  2083, [
  (.l1,0),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.fR,8)]⟩

private def e183 : PadEdge :=
  ⟨⟨[true,true,true],[1,1],[false,true,true]⟩, ⟨[true,false,true],[0,1],[true,true,false,true]⟩,
  1140, [
  (.l1,0),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5)]⟩

private def e184 : PadEdge :=
  ⟨⟨[true,true,true],[1,2],[false]⟩, ⟨[true,true,true],[1,2],[]⟩,
  7712, [
  (.fR,6)]⟩

private def e185 : PadEdge :=
  ⟨⟨[true,true,true],[1,2],[true]⟩, ⟨[true,false,true],[0,2],[true,true]⟩,
  19125, [
  (.l1,0),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.tR,7),(.t2,6),(.t2,5)]⟩

private def e186 : PadEdge :=
  ⟨⟨[true,true,true],[1,2],[true,false]⟩, ⟨[true,false,true],[0,2],[true,true]⟩,
  25445, [
  (.l1,0),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.fR,8),(.tR,7),(.t2,6),(.t2,5)]⟩

private def e187 : PadEdge :=
  ⟨⟨[true,true,true],[1,2],[true,true]⟩, ⟨[true,false,true],[1,2],[true,true,true,false]⟩,
  6414, [
  (.t2,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),
  (.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),
  (.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),
  (.t2,5),(.fR,10)]⟩

private def e188 : PadEdge :=
  ⟨⟨[true,true,true],[1,2],[false,true,true]⟩, ⟨[true,false,true],[1,2],[true,false,false]⟩,
  427, [
  (.t2,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),
  (.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),
  (.f2,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.fR,10),(.fR,9),
  (.tR,8),(.f2,7),(.t1,6),(.t2,5)]⟩

private def e189 : PadEdge :=
  ⟨⟨[true,true,true],[1,2],[true,false,false]⟩, ⟨[true,true,true],[1,2],[true]⟩,
  32, [
  (.fR,8),(.fR,7)]⟩

private def e190 : PadEdge :=
  ⟨⟨[true,true,true],[1,2],[true,true,true]⟩, ⟨[true,false,true],[0,2],[true,true,true,true]⟩,
  5835, [
  (.l1,0),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5)]⟩

private def e191 : PadEdge :=
  ⟨⟨[true,true,true],[1,2],[false,false,true,true]⟩, ⟨[false,false,true],[1,1],[true,false,true]⟩,
  959, [
  (.t2,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),
  (.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),
  (.t0,3),(.t1,2),(.f2,1),(.fR,11),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.fR,9)]⟩

private def e192 : PadEdge :=
  ⟨⟨[true,true,true],[1,2],[true,false,false,true]⟩, ⟨[true,false,true],[0,2],[true,false,true,true]⟩,
  459, [
  (.l1,0),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.fR,10)]⟩

private def chunk10 : List PadEdge := [
  e181,e182,e183,e184,e185,e186,e187,e188,e189,e190,e191,e192]

private theorem valid_chunk10 : chunk10.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk10 : chunk10.all (goodShape 3 2) = true := by decide

private theorem admitted_chunk10 : chunk10.all (fun e => allow e.src && allow e.dst) = true := by decide

def chunks : List (List PadEdge) := [[e0],
  chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10]

def rest : List PadEdge := ([chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10] : List (List PadEdge)).flatten

theorem flatten_chunks : chunks.flatten = e0 :: rest := rfl

private theorem valid0 : (goodPadEdgeFor twoSidedTritPadWord) e0 = true := by decide

theorem valid : (e0 :: rest).all (goodPadEdgeFor twoSidedTritPadWord) = true := by
  simp only [
    rest,List.flatten_cons,List.flatten_nil,List.all_cons,List.all_append,List.all_nil,Bool.and_self,valid0,
    valid_chunk1,valid_chunk2,valid_chunk3,valid_chunk4,valid_chunk5,valid_chunk6,valid_chunk7,valid_chunk8,
    valid_chunk9,valid_chunk10]

private theorem shape0 : (goodShape 3 2) e0 = true := by decide

theorem shape : (e0 :: rest).all (goodShape 3 2) = true := by
  simp only [
    rest,List.flatten_cons,List.flatten_nil,List.all_cons,List.all_append,List.all_nil,Bool.and_self,shape0,
    shape_chunk1,shape_chunk2,shape_chunk3,shape_chunk4,shape_chunk5,shape_chunk6,shape_chunk7,shape_chunk8,
    shape_chunk9,shape_chunk10]

private theorem admitted0 : (fun e => allow e.src && allow e.dst) e0 = true := by decide

theorem admitted : (e0 :: rest).all (fun e => allow e.src && allow e.dst) = true := by
  simp only [
    rest,List.flatten_cons,List.flatten_nil,List.all_cons,List.all_append,List.all_nil,Bool.and_self,
    admitted0,admitted_chunk1,admitted_chunk2,admitted_chunk3,admitted_chunk4,admitted_chunk5,admitted_chunk6,
    admitted_chunk7,admitted_chunk8,admitted_chunk9,admitted_chunk10]

end LogicUnity.Lanes.AstraC4.TwoSidedLowerUpperTritRoutes
