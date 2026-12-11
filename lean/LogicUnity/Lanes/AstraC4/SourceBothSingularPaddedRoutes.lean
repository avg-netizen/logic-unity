import LogicUnity.Lanes.AstraC4.PaddedBitModel

/-! Weighted routes for a binary-zero pad followed by one arbitrary trit. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

/-- The right pad places binary zero immediately before the trit. -/
def sourceBothSingularPad (c : List (Fin 3)) : List Sym := .f :: c.map tritSym

namespace SourceBothSingularPaddedRoutes

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def e0 : PadEdge :=
  ⟨⟨[false,true,false,false],[1],[]⟩, ⟨[false,false,false,true],[1],[false]⟩,
  56079, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6)]⟩

def pos : Rule → ℕ
  | .f1 => 4
  | .f0 => 3
  | .t0 => 3
  | .l0 => 0
  | .tR => 7
  | .f2 => 6
  | .t1 => 3
  | .t2 => 2
  | .l2 => 0
  | .fR => 7
  | .l1 => 0

theorem uses (r : Rule) : (r, pos r) ∈ e0.path := by cases r <;> decide

theorem positive : 0 < e0.weight := by decide

theorem valid0 : (goodPadEdgeFor (rightContextPadWord sourceBothSingularPad)) e0 = true := by decide

theorem shape0 : (goodShape 4 1) e0 = true := by decide

private def e1 : PadEdge :=
  ⟨⟨[false,false,false,false],[0],[false,true]⟩, ⟨[true,false,false,false],[0],[true,false]⟩,
  7458, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6)]⟩

private def e2 : PadEdge :=
  ⟨⟨[false,false,false,false],[0],[false,true,false]⟩, ⟨[false,false,false,false],[0],[false,true]⟩,
  7738, [
  (.fR,9)]⟩

private def e3 : PadEdge :=
  ⟨⟨[false,false,false,false],[1],[false,false]⟩, ⟨[false,false,false,false],[1],[false]⟩,
  621, [
  (.fR,8)]⟩

private def e4 : PadEdge :=
  ⟨⟨[false,false,false,false],[1],[true,false,true]⟩, ⟨[true,false,false,false],[2],[true,false]⟩,
  889, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.fR,9)]⟩

private def e5 : PadEdge :=
  ⟨⟨[false,false,false,false],[2],[true,false]⟩, ⟨[false,false,false,false],[2],[true]⟩,
  1778, [
  (.fR,8)]⟩

private def e6 : PadEdge :=
  ⟨⟨[false,false,false,false],[2],[true,true]⟩, ⟨[true,true,true,true],[2],[true]⟩,
  1280, [
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),
  (.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6)]⟩

private def e7 : PadEdge :=
  ⟨⟨[false,false,false,false],[2],[true,false,false]⟩, ⟨[false,false,false,false],[2],[true]⟩,
  889, [
  (.fR,9),(.fR,8)]⟩

private def e8 : PadEdge :=
  ⟨⟨[false,false,false,false],[2],[true,true,false]⟩, ⟨[true,true,true,true],[2],[true]⟩,
  1506, [
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),
  (.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),
  (.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6)]⟩

private def e9 : PadEdge :=
  ⟨⟨[false,false,false,true],[0],[false,true]⟩, ⟨[false,false,true,true],[1],[false,true]⟩,
  536, [
  (.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),
  (.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6)]⟩

private def e10 : PadEdge :=
  ⟨⟨[false,false,false,true],[0],[false,false,true]⟩, ⟨[false,false,true,true],[1],[false,false,false]⟩,
  2369, [
  (.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),
  (.f1,2),(.t0,1),(.l1,0),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.f2,6)]⟩

private def e11 : PadEdge :=
  ⟨⟨[false,false,false,true],[1],[]⟩, ⟨[false,false,true,true],[2],[true]⟩,
  27226, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,7),(.t2,6)]⟩

private def e12 : PadEdge :=
  ⟨⟨[false,false,false,true],[1],[false]⟩, ⟨[false,false,true,true],[2],[true]⟩,
  58424, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.tR,7),(.t2,6)]⟩

private def e13 : PadEdge :=
  ⟨⟨[false,false,false,true],[1],[true,true]⟩, ⟨[false,false,true,true],[2],[true,true,true]⟩,
  15421, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),
  (.t0,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩

private def e14 : PadEdge :=
  ⟨⟨[false,false,false,true],[1],[false,true,true]⟩, ⟨[false,false,true,true],[2],[false,true,true]⟩,
  149, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),
  (.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.fR,10)]⟩

private def e15 : PadEdge :=
  ⟨⟨[false,false,false,true],[1],[true,false,true]⟩, ⟨[true,true,false,true],[1],[false,true]⟩,
  3347, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),
  (.f1,2),(.t0,1),(.l1,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,8),(.t2,7),(.f2,6)]⟩

private def e16 : PadEdge :=
  ⟨⟨[false,false,false,true],[2],[false,false,true]⟩, ⟨[true,false,true,false],[0],[false,true]⟩,
  7788, [
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.fR,9)]⟩

private def e17 : PadEdge :=
  ⟨⟨[false,false,false,true],[2],[true,false,false]⟩, ⟨[false,false,false,true],[2],[true,false]⟩,
  889, [
  (.fR,9)]⟩

private def e18 : PadEdge :=
  ⟨⟨[false,false,false,true],[2],[true,false,false]⟩, ⟨[false,false,false,true],[2],[true]⟩,
  12466, [
  (.fR,9),(.fR,8)]⟩

private def e19 : PadEdge :=
  ⟨⟨[false,false,false,true],[2],[true,true,true]⟩, ⟨[true,false,true,false],[1],[false,true,true]⟩,
  5567, [
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩

private def e20 : PadEdge :=
  ⟨⟨[false,false,true,false],[0],[true]⟩, ⟨[true,false,true,true],[1],[false]⟩,
  11961, [
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.f2,6)]⟩

private def chunk1 : List PadEdge := [
  e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]

private theorem valid_chunk1 : chunk1.all (goodPadEdgeFor (rightContextPadWord sourceBothSingularPad)) = true := by decide

private theorem shape_chunk1 : chunk1.all (goodShape 4 1) = true := by decide

private def e21 : PadEdge :=
  ⟨⟨[false,false,true,false],[0],[false,true]⟩, ⟨[true,false,true,true],[0],[true,false]⟩,
  6478, [
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6)]⟩

private def e22 : PadEdge :=
  ⟨⟨[false,false,true,false],[0],[true,false]⟩, ⟨[false,false,true,false],[0],[true]⟩,
  11961, [
  (.fR,8)]⟩

private def e23 : PadEdge :=
  ⟨⟨[false,false,true,false],[0],[false,false,true]⟩, ⟨[true,false,true,true],[0],[false,true,false]⟩,
  2369, [
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩

private def e24 : PadEdge :=
  ⟨⟨[false,false,true,false],[0],[true,false,true]⟩, ⟨[true,false,true,true],[1],[false,false,false]⟩,
  803, [
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6)]⟩

private def e25 : PadEdge :=
  ⟨⟨[false,false,true,false],[0],[true,true,true]⟩, ⟨[true,false,true,true],[1],[false,true,true]⟩,
  2905, [
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩

private def e26 : PadEdge :=
  ⟨⟨[false,false,true,false],[1],[]⟩, ⟨[false,true,false,false],[1],[false]⟩,
  16469, [
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,7),(.fR,6),(.tR,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),
  (.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6)]⟩

private def e27 : PadEdge :=
  ⟨⟨[false,false,true,false],[1],[false]⟩, ⟨[true,false,true,true],[2],[]⟩,
  12050, [
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6)]⟩

private def e28 : PadEdge :=
  ⟨⟨[false,false,true,false],[1],[false,true,true]⟩, ⟨[true,false,true,true],[2],[false,false,true]⟩,
  4236, [
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩

private def e29 : PadEdge :=
  ⟨⟨[false,false,true,false],[2],[]⟩, ⟨[false,true,false,false],[1],[false]⟩,
  25276, [
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),
  (.l2,0),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6)]⟩

private def e30 : PadEdge :=
  ⟨⟨[false,false,true,false],[2],[true,false,false]⟩, ⟨[false,false,true,false],[2],[true]⟩,
  3937, [
  (.fR,9),(.fR,8)]⟩

private def e31 : PadEdge :=
  ⟨⟨[false,false,true,false],[2],[true,true,false]⟩, ⟨[true,true,true,true],[1],[false,true]⟩,
  5125, [
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),
  (.f2,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,9),(.tR,8),(.t2,7),(.f2,6)]⟩

private def e32 : PadEdge :=
  ⟨⟨[false,false,true,true],[0],[false,true,false]⟩, ⟨[false,true,false,true],[2],[true,true]⟩,
  3629, [
  (.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),
  (.t0,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6)]⟩

private def e33 : PadEdge :=
  ⟨⟨[false,false,true,true],[0],[true,false,true]⟩, ⟨[false,false,false,false],[2],[]⟩,
  1180, [
  (.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),
  (.t0,2),(.t1,1),(.l2,0),(.fR,10),(.fR,9),(.fR,8),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,6)]⟩

private def e34 : PadEdge :=
  ⟨⟨[false,false,true,true],[0],[true,true,true]⟩, ⟨[false,false,false,false],[1],[false,false]⟩,
  889, [
  (.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),
  (.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.fR,11),(.fR,10),(.fR,9)]⟩

private def e35 : PadEdge :=
  ⟨⟨[false,false,true,true],[1],[false,false]⟩, ⟨[false,false,true,true],[1],[false]⟩,
  268, [
  (.fR,8)]⟩

private def e36 : PadEdge :=
  ⟨⟨[false,false,true,true],[1],[false,false,false]⟩, ⟨[false,false,true,true],[1],[false]⟩,
  2636, [
  (.fR,9),(.fR,8)]⟩

private def e37 : PadEdge :=
  ⟨⟨[false,false,true,true],[1],[true,true,false]⟩, ⟨[true,false,false,false],[2],[true,true,false]⟩,
  2905, [
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),
  (.t0,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),
  (.t1,8),(.t2,7),(.t2,6),(.fR,10)]⟩

private def e38 : PadEdge :=
  ⟨⟨[false,false,true,true],[2],[true]⟩, ⟨[true,true,false,true],[1],[]⟩,
  91610, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.fR,7)]⟩

private def e39 : PadEdge :=
  ⟨⟨[false,false,true,true],[2],[true,true]⟩, ⟨[true,true,false,true],[1],[false,true]⟩,
  3327, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6)]⟩

private def e40 : PadEdge :=
  ⟨⟨[false,false,true,true],[2],[false,false,true]⟩, ⟨[true,true,false,true],[0],[false,true]⟩,
  6432, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.fR,9)]⟩

private def chunk2 : List PadEdge := [
  e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40]

private theorem valid_chunk2 : chunk2.all (goodPadEdgeFor (rightContextPadWord sourceBothSingularPad)) = true := by decide

private theorem shape_chunk2 : chunk2.all (goodShape 4 1) = true := by decide

private def e41 : PadEdge :=
  ⟨⟨[false,true,false,false],[0],[false,true]⟩, ⟨[true,true,true,false],[0],[true,false]⟩,
  803, [
  (.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6)]⟩

private def e42 : PadEdge :=
  ⟨⟨[false,false,false,false],[0],[true]⟩, ⟨[true,false,false,false],[1],[]⟩,
  28643, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,7),(.f2,6),(.fR,7)]⟩

private def e43 : PadEdge :=
  ⟨⟨[false,true,false,false],[1],[false]⟩, ⟨[true,true,true,false],[2],[]⟩,
  30584, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6)]⟩

private def e44 : PadEdge :=
  ⟨⟨[false,true,false,false],[1],[false,true]⟩, ⟨[true,true,true,false],[2],[false]⟩,
  13641, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.fR,8)]⟩

private def e45 : PadEdge :=
  ⟨⟨[false,true,false,false],[1],[true,true]⟩, ⟨[false,false,false,true],[0],[true,true,true]⟩,
  2905, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),
  (.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩

private def e46 : PadEdge :=
  ⟨⟨[false,true,false,false],[1],[true,true,false]⟩, ⟨[false,true,false,false],[1],[true,true]⟩,
  2905, [
  (.fR,9)]⟩

private def e47 : PadEdge :=
  ⟨⟨[false,true,false,false],[1],[true,true,false]⟩, ⟨[true,true,true,false],[2],[true,true]⟩,
  6091, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6)]⟩

private def e48 : PadEdge :=
  ⟨⟨[false,true,false,false],[2],[false,false,true]⟩, ⟨[false,false,false,true],[1],[false,true]⟩,
  2936, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),
  (.t1,2),(.t2,1),(.l2,0),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.f2,6)]⟩

private def e49 : PadEdge :=
  ⟨⟨[false,true,false,false],[2],[false,true,true]⟩, ⟨[false,false,true,true],[2],[false,true,true]⟩,
  149, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),
  (.t1,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),
  (.t0,7),(.t1,6),(.fR,10)]⟩

private def e50 : PadEdge :=
  ⟨⟨[false,true,false,false],[2],[true,false,false]⟩, ⟨[false,true,false,false],[2],[true]⟩,
  2403, [
  (.fR,9),(.fR,8)]⟩

private def e51 : PadEdge :=
  ⟨⟨[false,true,false,false],[2],[true,true,true]⟩, ⟨[false,false,false,true],[1],[true,true,false]⟩,
  2905, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),
  (.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.fR,11),(.fR,10)]⟩

private def e52 : PadEdge :=
  ⟨⟨[false,true,false,false],[2],[true,true,true]⟩, ⟨[false,false,false,true],[1],[true,true]⟩,
  15421, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),
  (.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.fR,11),(.fR,10),(.fR,9)]⟩

private def e53 : PadEdge :=
  ⟨⟨[false,true,false,true],[0],[true,false]⟩, ⟨[false,true,false,false],[1],[false,true]⟩,
  9087, [
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),
  (.t2,1),(.l2,0),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.t2,6),
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),
  (.l2,0),(.tR,8),(.t2,7),(.f2,6)]⟩

private def e54 : PadEdge :=
  ⟨⟨[false,true,false,true],[0],[true,false,true]⟩, ⟨[true,true,true,false],[2],[false,false]⟩,
  803, [
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),
  (.t2,2),(.t2,1),(.l2,0),(.fR,10),(.fR,9),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5),(.f2,4),
  (.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,8),(.f2,7),(.t1,6)]⟩

private def e55 : PadEdge :=
  ⟨⟨[false,true,false,true],[0],[true,true,true]⟩, ⟨[false,true,false,false],[0],[true,false,true]⟩,
  803, [
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),
  (.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,11),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,10),
  (.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩

private def e56 : PadEdge :=
  ⟨⟨[false,true,false,true],[1],[false]⟩, ⟨[false,true,false,false],[1],[false,true,true]⟩,
  1647, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),
  (.l2,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),
  (.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩

private def e57 : PadEdge :=
  ⟨⟨[false,true,false,true],[1],[false,true]⟩, ⟨[false,true,false,false],[1],[false,true,true]⟩,
  4069, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),
  (.t2,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,8),
  (.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),
  (.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩

private def e58 : PadEdge :=
  ⟨⟨[false,true,false,true],[1],[false,true,true]⟩, ⟨[true,true,true,false],[1],[true,false,true]⟩,
  889, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),
  (.t2,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,11),(.tR,10),
  (.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),
  (.f0,7),(.t0,6),(.fR,10)]⟩

private def e59 : PadEdge :=
  ⟨⟨[false,true,false,true],[2],[true]⟩, ⟨[false,false,false,false],[0],[true,false]⟩,
  5089, [
  (.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6)]⟩

private def e60 : PadEdge :=
  ⟨⟨[false,true,false,true],[2],[true]⟩, ⟨[false,false,false,false],[0],[true]⟩,
  28643, [
  (.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6),(.fR,8)]⟩

private def chunk3 : List PadEdge := [
  e41,e42,e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59,e60]

private theorem valid_chunk3 : chunk3.all (goodPadEdgeFor (rightContextPadWord sourceBothSingularPad)) = true := by decide

private theorem shape_chunk3 : chunk3.all (goodShape 4 1) = true := by decide

private def e61 : PadEdge :=
  ⟨⟨[false,true,false,true],[2],[false,false]⟩, ⟨[false,true,false,true],[2],[]⟩,
  2365, [
  (.fR,8),(.fR,7)]⟩

private def e62 : PadEdge :=
  ⟨⟨[false,true,true,false],[0],[true,false]⟩, ⟨[true,true,false,false],[0],[true,false]⟩,
  10693, [
  (.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),
  (.f0,2),(.f0,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,8),
  (.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6)]⟩

private def e63 : PadEdge :=
  ⟨⟨[false,true,true,false],[1],[false,true,false]⟩, ⟨[false,true,true,false],[1],[false,true]⟩,
  2220, [
  (.fR,9)]⟩

private def e64 : PadEdge :=
  ⟨⟨[false,true,true,false],[1],[false,true,true]⟩, ⟨[true,false,false,true],[0],[false,false,true]⟩,
  2369, [
  (.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.fR,10)]⟩

private def e65 : PadEdge :=
  ⟨⟨[false,true,true,false],[2],[]⟩, ⟨[true,false,false,true],[2],[]⟩,
  6489, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,6)]⟩

private def e66 : PadEdge :=
  ⟨⟨[false,true,true,false],[2],[false,false]⟩, ⟨[false,true,true,false],[2],[]⟩,
  149, [
  (.fR,8),(.fR,7)]⟩

private def e67 : PadEdge :=
  ⟨⟨[false,true,true,false],[2],[false,false,true]⟩, ⟨[true,false,false,true],[1],[false,false]⟩,
  2812, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.fR,9)]⟩

private def e68 : PadEdge :=
  ⟨⟨[false,true,true,false],[2],[true,false,false]⟩, ⟨[false,true,true,false],[2],[true,false]⟩,
  889, [
  (.fR,9)]⟩

private def e69 : PadEdge :=
  ⟨⟨[false,true,true,false],[2],[true,true,true]⟩, ⟨[true,true,false,false],[2],[true,true,true]⟩,
  33747, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩

private def e70 : PadEdge :=
  ⟨⟨[false,true,true,false],[2],[true,true,true]⟩, ⟨[true,false,false,false],[0],[false,true,false]⟩,
  17058, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),
  (.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),
  (.f2,8),(.f1,7),(.f0,6),(.fR,11),(.fR,10)]⟩

private def e71 : PadEdge :=
  ⟨⟨[false,true,true,true],[1],[false,true,true]⟩, ⟨[true,false,true,false],[0],[true,true,true]⟩,
  2931, [
  (.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩

private def e72 : PadEdge :=
  ⟨⟨[false,true,true,true],[2],[false,false,true]⟩, ⟨[true,false,true,false],[1],[true,true,false]⟩,
  2756, [
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩

private def e73 : PadEdge :=
  ⟨⟨[false,true,true,true],[2],[false,false,true]⟩, ⟨[true,false,true,false],[1],[true,true]⟩,
  2220, [
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.fR,9)]⟩

private def e74 : PadEdge :=
  ⟨⟨[false,true,true,true],[2],[false,true,true]⟩, ⟨[true,false,true,false],[2],[false,false,false]⟩,
  149, [
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.fR,10)]⟩

private def e75 : PadEdge :=
  ⟨⟨[true,false,false,false],[0],[false,true]⟩, ⟨[false,false,true,false],[0],[false,true]⟩,
  7537, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.fR,9)]⟩

private def e76 : PadEdge :=
  ⟨⟨[true,false,false,false],[0],[true,false]⟩, ⟨[false,false,true,false],[0],[true,false]⟩,
  12547, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6)]⟩

private def e77 : PadEdge :=
  ⟨⟨[true,false,false,false],[0],[false,false,true]⟩, ⟨[false,false,true,false],[0],[false,false,true]⟩,
  2369, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.fR,10)]⟩

private def e78 : PadEdge :=
  ⟨⟨[true,false,false,false],[0],[false,true,false]⟩, ⟨[true,false,false,false],[0],[false,true]⟩,
  16, [
  (.fR,9)]⟩

private def e79 : PadEdge :=
  ⟨⟨[true,false,false,false],[0],[false,true,false]⟩, ⟨[false,false,true,false],[0],[false,true,false]⟩,
  2063, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩

private def e80 : PadEdge :=
  ⟨⟨[true,false,false,false],[1],[]⟩, ⟨[false,false,true,false],[1],[]⟩,
  28643, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,7),(.f2,6),(.fR,7)]⟩

private def chunk4 : List PadEdge := [
  e61,e62,e63,e64,e65,e66,e67,e68,e69,e70,e71,e72,e73,e74,e75,e76,e77,e78,e79,e80]

private theorem valid_chunk4 : chunk4.all (goodPadEdgeFor (rightContextPadWord sourceBothSingularPad)) = true := by decide

private theorem shape_chunk4 : chunk4.all (goodShape 4 1) = true := by decide

private def e81 : PadEdge :=
  ⟨⟨[true,false,false,false],[1],[false]⟩, ⟨[false,false,true,false],[1],[false]⟩,
  1356, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,8),(.tR,7),(.f2,6)]⟩

private def e82 : PadEdge :=
  ⟨⟨[true,false,false,false],[1],[true,true]⟩, ⟨[false,false,true,false],[1],[false,true,true]⟩,
  2756, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩

private def e83 : PadEdge :=
  ⟨⟨[true,false,false,false],[1],[false,true,true]⟩, ⟨[true,false,true,true],[1],[true,false,true]⟩,
  4236, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.fR,10)]⟩

private def e84 : PadEdge :=
  ⟨⟨[true,false,false,false],[1],[false,true,true]⟩, ⟨[false,true,false,false],[2],[true,true,false]⟩,
  1506, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.fR,10)]⟩

private def e85 : PadEdge :=
  ⟨⟨[true,false,false,false],[1],[true,true,false]⟩, ⟨[true,false,false,false],[1],[true,true]⟩,
  2756, [
  (.fR,9)]⟩

private def e86 : PadEdge :=
  ⟨⟨[true,false,false,false],[2],[]⟩, ⟨[false,false,true,false],[2],[]⟩,
  15591, [
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,7),(.tR,6)]⟩

private def e87 : PadEdge :=
  ⟨⟨[true,false,false,false],[2],[]⟩, ⟨[true,true,true,true],[2],[]⟩,
  2112, [
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),
  (.f1,1),(.l0,0),(.tR,6)]⟩

private def e88 : PadEdge :=
  ⟨⟨[true,false,false,false],[2],[true,true]⟩, ⟨[false,false,true,false],[2],[false,false,true]⟩,
  9984, [
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩

private def e89 : PadEdge :=
  ⟨⟨[true,false,false,false],[2],[true,true,false]⟩, ⟨[true,false,false,false],[2],[true,true]⟩,
  15042, [
  (.fR,9)]⟩

private def e90 : PadEdge :=
  ⟨⟨[true,false,false,true],[0],[false,true]⟩, ⟨[false,true,false,true],[1],[false,false,false]⟩,
  267, [
  (.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,9),(.f2,8),(.t1,7),(.f2,6)]⟩

private def e91 : PadEdge :=
  ⟨⟨[true,false,false,true],[0],[false,true,false]⟩, ⟨[true,false,false,true],[0],[false,true]⟩,
  8044, [
  (.fR,9)]⟩

private def e92 : PadEdge :=
  ⟨⟨[true,false,false,true],[0],[true,true,true]⟩, ⟨[false,true,false,true],[1],[false,true,true]⟩,
  2102, [
  (.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),
  (.t1,1),(.l2,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.fR,11),(.fR,10)]⟩

private def e93 : PadEdge :=
  ⟨⟨[true,false,false,true],[1],[false,false]⟩, ⟨[true,false,false,true],[1],[false]⟩,
  3080, [
  (.fR,8)]⟩

private def e94 : PadEdge :=
  ⟨⟨[true,false,false,true],[1],[false,true]⟩, ⟨[false,true,false,true],[2],[false,false]⟩,
  2514, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,8),(.f2,7),(.t1,6)]⟩

private def e95 : PadEdge :=
  ⟨⟨[true,false,false,true],[1],[false,true,true]⟩, ⟨[true,true,false,false],[2],[false,true,true]⟩,
  298, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.fR,10)]⟩

private def e96 : PadEdge :=
  ⟨⟨[true,false,false,true],[2],[true]⟩, ⟨[false,false,true,true],[0],[true,false]⟩,
  2826, [
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6)]⟩

private def e97 : PadEdge :=
  ⟨⟨[true,false,false,true],[2],[true,true]⟩, ⟨[false,false,true,true],[0],[true,false,true]⟩,
  1983, [
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩

private def e98 : PadEdge :=
  ⟨⟨[true,false,false,true],[2],[false,true,true]⟩, ⟨[false,true,false,true],[2],[true,true]⟩,
  149, [
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,11),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6)]⟩

private def e99 : PadEdge :=
  ⟨⟨[true,false,false,true],[2],[true,true,false]⟩, ⟨[true,false,false,true],[2],[true,true]⟩,
  5125, [
  (.fR,9)]⟩

private def e100 : PadEdge :=
  ⟨⟨[true,false,false,true],[2],[true,true,true]⟩, ⟨[true,false,false,false],[1],[false,true]⟩,
  9854, [
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),
  (.t1,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.fR,10),(.fR,9)]⟩

private def chunk5 : List PadEdge := [
  e81,e82,e83,e84,e85,e86,e87,e88,e89,e90,e91,e92,e93,e94,e95,e96,e97,e98,e99,e100]

private theorem valid_chunk5 : chunk5.all (goodPadEdgeFor (rightContextPadWord sourceBothSingularPad)) = true := by decide

private theorem shape_chunk5 : chunk5.all (goodShape 4 1) = true := by decide

private def e101 : PadEdge :=
  ⟨⟨[true,false,true,false],[0],[true]⟩, ⟨[false,true,true,false],[0],[true,false]⟩,
  9890, [
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),
  (.f1,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),
  (.f1,6)]⟩

private def e102 : PadEdge :=
  ⟨⟨[true,false,true,false],[0],[true,false]⟩, ⟨[true,false,true,false],[0],[true]⟩,
  9890, [
  (.fR,8)]⟩

private def e103 : PadEdge :=
  ⟨⟨[true,false,true,false],[0],[true,true,true]⟩, ⟨[false,true,true,false],[2],[true,true]⟩,
  829, [
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,12),
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,12),
  (.fR,11),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,9),
  (.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6)]⟩

private def e104 : PadEdge :=
  ⟨⟨[true,false,true,false],[1],[false,false]⟩, ⟨[true,false,true,false],[1],[false]⟩,
  268, [
  (.fR,8)]⟩

private def e105 : PadEdge :=
  ⟨⟨[true,false,true,false],[1],[false,true]⟩, ⟨[true,false,false,true],[2],[]⟩,
  7520, [
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),
  (.f2,2),(.f1,1),(.l0,0),(.fR,9),(.fR,8),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0),(.tR,6)]⟩

private def e106 : PadEdge :=
  ⟨⟨[true,false,true,false],[1],[true,true]⟩, ⟨[false,true,true,false],[1],[false,true,false]⟩,
  2220, [
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.fR,10)]⟩

private def e107 : PadEdge :=
  ⟨⟨[true,false,true,false],[1],[false,true,true]⟩, ⟨[false,true,true,false],[0],[true,true,true]⟩,
  803, [
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩

private def e108 : PadEdge :=
  ⟨⟨[true,false,true,false],[2],[false,false,false]⟩, ⟨[true,false,true,false],[2],[false,false]⟩,
  149, [
  (.fR,9)]⟩

private def e109 : PadEdge :=
  ⟨⟨[true,false,true,false],[2],[false,true,true]⟩, ⟨[false,true,true,false],[1],[true,true,false]⟩,
  149, [
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.fR,11),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩

private def e110 : PadEdge :=
  ⟨⟨[true,false,true,true],[0],[false,true]⟩, ⟨[false,true,false,false],[1],[true,true,false]⟩,
  8847, [
  (.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩

private def e111 : PadEdge :=
  ⟨⟨[true,false,true,true],[1],[]⟩, ⟨[false,true,false,false],[2],[true]⟩,
  12174, [
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.t2,6)]⟩

private def e112 : PadEdge :=
  ⟨⟨[true,false,true,true],[1],[false]⟩, ⟨[false,true,false,false],[2],[true]⟩,
  4439, [
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,8),(.tR,7),(.t2,6)]⟩

private def e113 : PadEdge :=
  ⟨⟨[true,false,true,true],[1],[false,true]⟩, ⟨[false,true,false,false],[2],[true,false,false]⟩,
  3292, [
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6)]⟩

private def e114 : PadEdge :=
  ⟨⟨[true,false,true,true],[1],[false,false,false]⟩, ⟨[true,false,true,true],[1],[false,false]⟩,
  536, [
  (.fR,9)]⟩

private def e115 : PadEdge :=
  ⟨⟨[true,false,true,true],[2],[true]⟩, ⟨[false,true,true,true],[1],[false,true]⟩,
  2931, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),
  (.f1,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),
  (.f2,6)]⟩

private def e116 : PadEdge :=
  ⟨⟨[true,false,true,true],[2],[true]⟩, ⟨[false,false,false,true],[2],[true,false,false]⟩,
  9762, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),
  (.f1,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),
  (.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6)]⟩

private def e117 : PadEdge :=
  ⟨⟨[true,false,true,true],[2],[false,false]⟩, ⟨[true,false,true,true],[2],[]⟩,
  149, [
  (.fR,8),(.fR,7)]⟩

private def e118 : PadEdge :=
  ⟨⟨[true,false,true,true],[2],[true,true]⟩, ⟨[false,false,false,true],[2],[true,false,false]⟩,
  3593, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,10),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),
  (.t1,7),(.t2,6)]⟩

private def e119 : PadEdge :=
  ⟨⟨[true,true,false,false],[0],[false,true]⟩, ⟨[false,true,false,true],[0],[false,true,false]⟩,
  803, [
  (.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩

private def e120 : PadEdge :=
  ⟨⟨[true,true,false,false],[0],[true,false]⟩, ⟨[false,true,false,true],[0],[true,false]⟩,
  1389, [
  (.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6)]⟩

private def chunk6 : List PadEdge := [
  e101,e102,e103,e104,e105,e106,e107,e108,e109,e110,e111,e112,e113,e114,e115,e116,e117,e118,e119,e120]

private theorem valid_chunk6 : chunk6.all (goodPadEdgeFor (rightContextPadWord sourceBothSingularPad)) = true := by decide

private theorem shape_chunk6 : chunk6.all (goodShape 4 1) = true := by decide

private def e121 : PadEdge :=
  ⟨⟨[true,true,false,false],[0],[false,true,false]⟩, ⟨[false,true,false,true],[0],[false,true,false]⟩,
  8501, [
  (.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩

private def e122 : PadEdge :=
  ⟨⟨[true,true,false,false],[2],[]⟩, ⟨[false,true,false,true],[2],[]⟩,
  12480, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,7),(.tR,6)]⟩

private def e123 : PadEdge :=
  ⟨⟨[true,true,false,false],[2],[false,false]⟩, ⟨[true,true,false,false],[2],[]⟩,
  149, [
  (.fR,8),(.fR,7)]⟩

private def e124 : PadEdge :=
  ⟨⟨[true,true,false,false],[2],[true,true]⟩, ⟨[false,true,false,true],[2],[false,false,true]⟩,
  14960, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩

private def e125 : PadEdge :=
  ⟨⟨[true,true,false,false],[2],[true,true]⟩, ⟨[false,false,false,false],[0],[false,false,true]⟩,
  2369, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.fR,10)]⟩

private def e126 : PadEdge :=
  ⟨⟨[true,true,false,false],[2],[false,false,true]⟩, ⟨[false,true,false,true],[1],[true,false,true]⟩,
  4236, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.fR,10)]⟩

private def e127 : PadEdge :=
  ⟨⟨[true,true,false,false],[2],[true,true,false]⟩, ⟨[true,true,false,false],[2],[true,true]⟩,
  6631, [
  (.fR,9)]⟩

private def e128 : PadEdge :=
  ⟨⟨[true,true,false,true],[0],[false,true]⟩, ⟨[false,false,true,false],[2],[true,false,false]⟩,
  4826, [
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10),(.tR,9),
  (.f2,8),(.t1,7),(.t2,6)]⟩

private def e129 : PadEdge :=
  ⟨⟨[true,true,false,true],[0],[true,false]⟩, ⟨[false,false,false,false],[2],[true]⟩,
  1606, [
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6)]⟩

private def e130 : PadEdge :=
  ⟨⟨[true,true,false,true],[1],[]⟩, ⟨[true,true,true,true],[2],[true]⟩,
  89217, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),
  (.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),
  (.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6)]⟩

private def e131 : PadEdge :=
  ⟨⟨[true,true,false,true],[1],[false]⟩, ⟨[true,true,false,true],[1],[]⟩,
  9781, [
  (.fR,7)]⟩

private def e132 : PadEdge :=
  ⟨⟨[true,true,false,true],[1],[false,true]⟩, ⟨[true,true,true,true],[2],[true]⟩,
  8327, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),
  (.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),
  (.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,7),(.t2,6)]⟩

private def e133 : PadEdge :=
  ⟨⟨[true,true,false,true],[1],[false,false,false]⟩, ⟨[true,true,false,true],[1],[false]⟩,
  267, [
  (.fR,9),(.fR,8)]⟩

private def e134 : PadEdge :=
  ⟨⟨[true,true,false,true],[1],[false,true,true]⟩, ⟨[true,true,true,true],[2],[]⟩,
  740, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),
  (.f0,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,11),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10),
  (.fR,9),(.fR,8),(.fR,7),(.tR,6)]⟩

private def e135 : PadEdge :=
  ⟨⟨[true,true,true,false],[0],[false,true,false]⟩, ⟨[true,false,false,true],[2],[true]⟩,
  803, [
  (.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),
  (.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6)]⟩

private def e136 : PadEdge :=
  ⟨⟨[true,true,true,false],[1],[false,true,true]⟩, ⟨[false,false,true,true],[0],[true,true,true]⟩,
  889, [
  (.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),
  (.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),
  (.t0,1),(.l1,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩

private def e137 : PadEdge :=
  ⟨⟨[true,true,true,false],[2],[false]⟩, ⟨[true,true,true,false],[2],[]⟩,
  13641, [
  (.fR,7)]⟩

private def e138 : PadEdge :=
  ⟨⟨[true,true,true,false],[2],[true]⟩, ⟨[false,false,false,true],[1],[]⟩,
  27226, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),
  (.f2,1),(.l1,0),(.fR,9),(.fR,8),(.tR,7),(.f2,6),(.fR,7)]⟩

private def e139 : PadEdge :=
  ⟨⟨[true,true,true,false],[2],[false,false]⟩, ⟨[true,true,true,false],[2],[]⟩,
  654, [
  (.fR,8),(.fR,7)]⟩

private def e140 : PadEdge :=
  ⟨⟨[true,true,true,false],[2],[true,true,true]⟩, ⟨[true,false,false,false],[2],[true,true,false]⟩,
  23893, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),
  (.t0,1),(.l1,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),
  (.f1,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),
  (.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),
  (.t2,7),(.t2,6),(.fR,10)]⟩

private def chunk7 : List PadEdge := [
  e121,e122,e123,e124,e125,e126,e127,e128,e129,e130,e131,e132,e133,e134,e135,e136,e137,e138,e139,e140]

private theorem valid_chunk7 : chunk7.all (goodPadEdgeFor (rightContextPadWord sourceBothSingularPad)) = true := by decide

private theorem shape_chunk7 : chunk7.all (goodShape 4 1) = true := by decide

private def e141 : PadEdge :=
  ⟨⟨[true,true,true,true],[1],[true,false,true]⟩, ⟨[false,true,true,true],[2],[true,true,false]⟩,
  5125, [
  (.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.fR,10)]⟩

private def e142 : PadEdge :=
  ⟨⟨[true,true,true,true],[2],[]⟩, ⟨[false,true,false,false],[1],[]⟩,
  43905, [
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,7),(.f2,6),(.fR,7)]⟩

private def e143 : PadEdge :=
  ⟨⟨[true,true,true,true],[2],[true]⟩, ⟨[false,true,true,false],[2],[true,true,true]⟩,
  58388, [
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),
  (.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),
  (.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),
  (.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩

private def e144 : PadEdge :=
  ⟨⟨[true,true,true,true],[2],[true,false]⟩, ⟨[false,true,true,false],[2],[true,true,true]⟩,
  889, [
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),
  (.t2,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩

private def chunk8 : List PadEdge := [
  e141,e142,e143,e144]

private theorem valid_chunk8 : chunk8.all (goodPadEdgeFor (rightContextPadWord sourceBothSingularPad)) = true := by decide

private theorem shape_chunk8 : chunk8.all (goodShape 4 1) = true := by decide

def chunks : List (List PadEdge) := [
  chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8]

theorem valid : chunks.flatten.all (goodPadEdgeFor (rightContextPadWord sourceBothSingularPad)) = true := by
  simp only [
    chunks,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,valid_chunk1,
    valid_chunk2,valid_chunk3,valid_chunk4,valid_chunk5,valid_chunk6,valid_chunk7,valid_chunk8]

theorem shape : chunks.flatten.all (goodShape 4 1) = true := by
  simp only [
    chunks,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,shape_chunk1,
    shape_chunk2,shape_chunk3,shape_chunk4,shape_chunk5,shape_chunk6,shape_chunk7,shape_chunk8]

end SourceBothSingularPaddedRoutes
end LogicUnity.Lanes.AstraC4
