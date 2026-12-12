import LogicUnity.Lanes.AstraC4.TwoSidedTritLayout

/-! Weighted marked paths for a binary prefix between two trits. -/

namespace LogicUnity.Lanes.AstraC4.TwoSidedUpperLowerTritRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def allow (e : PadPoint) : Bool := twoSidedTritAllowed upperTrit lowerTrit e.trits

def e0 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[1,0],[true]⟩, ⟨[false,false,false,true,false],[1,1],[false]⟩,
  4596838693603675412695763030, [
  (.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),
  (.f2,3),(.t1,2),(.f2,1),(.tR,8),(.f2,7)]⟩

def pos : Rule → ℕ
  | .fR => 9
  | .tR => 8
  | .f0 => 6
  | .f1 => 3
  | .f2 => 7
  | .t0 => 2
  | .t1 => 2
  | .t2 => 4
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0

theorem uses (r : Rule) : (r, pos r) ∈ e0.path := by cases r <;> decide

theorem positive : 0 < e0.weight := by decide

private def e1 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[1,0],[false,false,true]⟩, ⟨[true,false,false,false,false],[1,0],[false,true,false]⟩,
  31743684781564538979628336612, [
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e2 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[1,0],[true,true,true]⟩, ⟨[true,false,false,false,false],[1,1],[false,false,false,true]⟩,
  25873503807149076963196467376, [
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7)]⟩

private def e3 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[1,0],[false,true,true,true]⟩, ⟨[false,false,false,true,false],[2,0],[true,false,true,false]⟩,
  762664837705048331223325368, [
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.f0,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.fR,13),(.tR,12),(.f2,11),
  (.t1,10),(.t2,9),(.f2,8),(.f1,7),(.fR,12)]⟩

private def e4 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[1,0],[true,false,true,true]⟩, ⟨[true,false,false,false,false],[1,0],[true,true,false,true]⟩,
  1865184124108068680417650916, [
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),
  (.f1,7),(.fR,12)]⟩

private def e5 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[1,1],[true,true]⟩, ⟨[true,false,true,true,true],[2,1],[false]⟩,
  5734762620165511984187231814, [
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),
  (.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),
  (.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),
  (.t0,3),(.t1,2),(.t2,1),(.fR,9),(.tR,8),(.f2,7)]⟩

private def e6 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[1,1],[false,true,true]⟩, ⟨[true,false,false,false,false],[1,1],[true,false,true,false]⟩,
  7424057384930656434197166196, [
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7)]⟩

private def e7 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[1,1],[true,true,false]⟩, ⟨[false,false,false,false,false],[1,1],[true,true]⟩,
  43568599778589173246670399753, [
  (.fR,10)]⟩

private def e8 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[1,1],[true,true,false,true]⟩, ⟨[true,false,true,true,true],[2,1],[false]⟩,
  3985677223439432015584683486, [
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),
  (.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),(.tR,11),(.f2,10),(.t1,9),
  (.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.f2,8),
  (.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.fR,9),(.tR,8),(.f2,7)]⟩

private def e9 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[2,0],[true,false,true,true]⟩, ⟨[true,false,true,false,false],[2,0],[true,true,false,true]⟩,
  17418575426678967289194305168, [
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),
  (.f1,7),(.fR,12)]⟩

private def e10 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[2,1],[true,true]⟩, ⟨[false,false,true,true,true],[1,1],[true,false,true,false]⟩,
  3712028692465328217098583098, [
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),
  (.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),
  (.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7)]⟩

private def e11 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[2,1],[false,true,true]⟩, ⟨[true,false,true,false,false],[2,1],[true,false,true,false]⟩,
  13430319728825097947664513232, [
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7)]⟩

private def e12 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[2,1],[false,false,true,true]⟩, ⟨[true,false,true,false,false],[2,1],[false,true,true,false]⟩,
  6394891087898197760954697934, [
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),
  (.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),
  (.f2,7),(.fR,12)]⟩

private def e13 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[2,1],[true,false,false,true]⟩, ⟨[true,false,true,false,false],[2,1],[true,true,false,true]⟩,
  8536823169019887243793200206, [
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7)]⟩

private def e14 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,0],[true]⟩, ⟨[true,false,false,false,true],[1,1],[false,true]⟩,
  59371872306632133973930519878, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.tR,9),(.t2,8),(.f2,7)]⟩

private def e15 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,0],[true,false]⟩, ⟨[false,false,false,false,true],[1,0],[true]⟩,
  22402735873382798656504850624, [
  (.fR,9)]⟩

private def e16 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,0],[false,false,true]⟩, ⟨[true,false,false,false,true],[1,0],[true,false,true]⟩,
  4205674725055026983060505274, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e17 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,0],[true,false,false]⟩, ⟨[false,false,false,false,true],[1,0],[true,false]⟩,
  762664837705048331223325368, [
  (.fR,10)]⟩

private def e18 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,0],[true,false,true]⟩, ⟨[true,false,false,false,true],[1,1],[false,true]⟩,
  17076575734215229432113020604, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7)]⟩

private def e19 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,0],[false,false,false,true]⟩, ⟨[true,false,false,false,true],[1,0],[true,false,false,false]⟩,
  2806719904691789856518460564, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.f2,8),
  (.f1,7)]⟩

private def e20 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,0],[false,true,true,true]⟩, ⟨[false,false,false,true,true],[2,1],[false,true,true,true]⟩,
  27343808466011955797370296082, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def chunk1 : List PadEdge := [
  e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]

private theorem valid_chunk1 : chunk1.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk1 : chunk1.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk1 : chunk1.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e21 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,0],[true,false,false,false]⟩, ⟨[false,false,false,false,true],[1,0],[true,false,false]⟩,
  3569384742396838187741785932, [
  (.fR,11)]⟩

private def e22 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,0],[true,true,true,false]⟩, ⟨[false,false,false,false,true],[1,0],[true,true,true]⟩,
  15185826055715770872326291318, [
  (.fR,11)]⟩

private def e23 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,1],[]⟩, ⟨[true,false,true,false,false],[1,1],[false]⟩,
  1555509765964091891335797498, [
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.fR,8),(.fR,7),(.tR,6),(.f2,5),
  (.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,6),(.tR,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.t2,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),
  (.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,7),
  (.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),
  (.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6),(.t2,5),
  (.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,8),(.f2,7)]⟩

private def e24 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,1],[false]⟩, ⟨[false,false,false,false,true],[1,1],[]⟩,
  19985327623095383409116261998, [
  (.fR,8)]⟩

private def e25 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,1],[false,true,true,true]⟩, ⟨[true,true,false,false,false],[2,1],[false,false,true,true]⟩,
  40717499490105867234599121800, [
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.f0,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,14),(.tR,13),
  (.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.fR,12)]⟩

private def e26 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[1,1],[true,false,true,false]⟩, ⟨[false,false,false,false,true],[1,1],[true,false,true]⟩,
  3712028692465328217098583098, [
  (.fR,11)]⟩

private def e27 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[2,0],[true]⟩, ⟨[true,false,true,false,true],[2,1],[false,true]⟩,
  34136586700445555401067212484, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),
  (.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.tR,9),(.t2,8),(.f2,7)]⟩

private def e28 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[2,0],[true,true,true]⟩, ⟨[true,false,true,false,true],[2,1],[false,true,true,true]⟩,
  29738316315180665880744543792, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e29 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[2,0],[false,false,false,true]⟩, ⟨[true,false,true,false,true],[2,0],[true,false,false,false]⟩,
  4688431131420253381603942840, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.f2,8),
  (.f1,7)]⟩

private def e30 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[2,0],[true,false,true,true]⟩, ⟨[true,false,true,false,true],[2,1],[false,false,true,true]⟩,
  14386632452149278156392114396, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),
  (.f2,7),(.fR,12)]⟩

private def e31 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[2,1],[false,true,true,true]⟩, ⟨[false,true,true,false,false],[2,1],[false,true,true,true]⟩,
  69779962665934282275574661046, [
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,14),(.f2,13),(.f1,12),
  (.f0,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.f1,3),(.t0,2),(.t1,1),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e32 : PadEdge :=
  ⟨⟨[false,false,false,false,true],[2,1],[true,false,true,false]⟩, ⟨[false,false,false,false,true],[2,1],[true,false,true]⟩,
  13430319728825097947664513232, [
  (.fR,11)]⟩

private def e33 : PadEdge :=
  ⟨⟨[false,false,false,true,false],[1,0],[true,false,true,true]⟩, ⟨[true,false,false,true,false],[1,1],[true,false,false,true]⟩,
  31696316425706008973288406872, [
  (.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.t0,7),(.fR,12)]⟩

private def e34 : PadEdge :=
  ⟨⟨[false,false,false,true,false],[1,0],[true,true,false,true]⟩, ⟨[true,false,false,true,false],[1,1],[true,true,false]⟩,
  7768461925360725202252476386, [
  (.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.fR,12),(.fR,11),(.tR,10),(.f2,9),(.f1,8),
  (.t0,7)]⟩

private def e35 : PadEdge :=
  ⟨⟨[false,false,false,true,false],[1,1],[]⟩, ⟨[false,false,true,false,true],[2,1],[false]⟩,
  387365039750902847744137990, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),
  (.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.fR,9),(.tR,8),
  (.f2,7)]⟩

private def e36 : PadEdge :=
  ⟨⟨[false,false,false,true,false],[1,1],[false,false,true,true]⟩, ⟨[false,false,true,false,true],[2,0],[false,true,false]⟩,
  19185828218291635423038451932, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),
  (.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),
  (.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),
  (.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.fR,11),(.tR,10),(.f2,9),
  (.f1,8),(.f0,7)]⟩

private def e37 : PadEdge :=
  ⟨⟨[false,false,false,true,false],[1,1],[true,false,false,true]⟩, ⟨[false,false,true,false,true],[2,0],[true,false,true,true]⟩,
  20384435156530661549783318394, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),
  (.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.fR,12),(.tR,11),(.t2,10),(.t2,9),
  (.f2,8),(.f1,7)]⟩

private def e38 : PadEdge :=
  ⟨⟨[false,false,false,true,false],[1,1],[true,true,false,true]⟩, ⟨[false,false,true,false,true],[2,1],[false,false,false,true]⟩,
  4196239536522626611635364574, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),
  (.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7)]⟩

private def e39 : PadEdge :=
  ⟨⟨[false,false,false,true,false],[2,0],[true,false,true,false]⟩, ⟨[false,false,false,true,false],[2,0],[true,false,true]⟩,
  762664837705048331223325368, [
  (.fR,11)]⟩

private def e40 : PadEdge :=
  ⟨⟨[false,false,false,true,false],[2,0],[true,false,true,true]⟩, ⟨[true,false,true,true,false],[2,1],[true,false,false,true]⟩,
  25233056050316284113110917756, [
  (.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.t0,7),(.fR,12)]⟩

private def chunk2 : List PadEdge := [
  e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40]

private theorem valid_chunk2 : chunk2.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk2 : chunk2.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk2 : chunk2.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e41 : PadEdge :=
  ⟨⟨[false,false,false,true,false],[2,0],[true,true,false,true]⟩, ⟨[true,false,true,true,false],[2,1],[true,true,false]⟩,
  25734841333422942740405661654, [
  (.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.fR,12),(.fR,11),(.tR,10),(.f2,9),(.f1,8),
  (.t0,7)]⟩

private def e42 : PadEdge :=
  ⟨⟨[false,false,false,true,false],[2,1],[]⟩, ⟨[false,true,false,false,true],[1,0],[true,false]⟩,
  3538640168435223267914703476, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),
  (.f2,1),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e43 : PadEdge :=
  ⟨⟨[false,false,false,true,false],[2,1],[true,true]⟩, ⟨[false,true,false,false,true],[1,0],[true,false,true,true]⟩,
  30950440012216842608390595334, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e44 : PadEdge :=
  ⟨⟨[false,false,false,true,false],[2,1],[true,true,false]⟩, ⟨[false,false,false,true,false],[2,1],[true,true]⟩,
  31839840494731239337866790146, [
  (.fR,10)]⟩

private def e45 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[1,0],[true,false,true,true]⟩, ⟨[true,false,false,true,true],[1,1],[true,true,true,true]⟩,
  3327651462173598758253969402, [
  (.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),
  (.t0,7),(.fR,12)]⟩

private def e46 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[1,1],[false,true]⟩, ⟨[false,false,true,true,false],[2,1],[false,true,true]⟩,
  43260185365951449159079180094, [
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),
  (.t2,3),(.f2,2),(.t1,1),(.tR,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e47 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[1,1],[true,true]⟩, ⟨[true,false,true,false,false],[1,0],[false,true,false]⟩,
  55014366239019213334478678726, [
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),
  (.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e48 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[1,1],[false,true,true]⟩, ⟨[false,false,true,true,false],[2,1],[false,true,true]⟩,
  28012725536229154323803740220, [
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),
  (.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),
  (.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.tR,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e49 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[1,1],[true,true,false]⟩, ⟨[false,false,false,true,true],[1,1],[true,true]⟩,
  116088480984603614246957532651, [
  (.fR,10)]⟩

private def e50 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[1,1],[false,false,false,true]⟩, ⟨[false,false,true,true,false],[2,0],[true,true,true,false]⟩,
  9264341157038355049863574298, [
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),
  (.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,12),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.f1,7)]⟩

private def e51 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[2,0],[true,true,true]⟩, ⟨[true,true,false,true,true],[1,0],[false,false,true,false]⟩,
  1992611824110360578399067738, [
  (.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),
  (.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),
  (.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.fR,13),(.fR,12),(.tR,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7)]⟩

private def e52 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[2,1],[false,true]⟩, ⟨[true,true,false,true,true],[1,0],[true,false,true,true]⟩,
  24862257550864248740844321124, [
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),
  (.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.t0,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e53 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[2,1],[false,true,false]⟩, ⟨[false,false,false,true,true],[2,1],[false,true]⟩,
  24817755920951474468372467816, [
  (.fR,10)]⟩

private def e54 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[2,1],[false,true,true]⟩, ⟨[true,true,false,true,true],[1,0],[true,false,true,true]⟩,
  15148428035573101639471265882, [
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e55 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[2,1],[false,true,false,false]⟩, ⟨[false,false,false,true,true],[2,1],[false,true,false]⟩,
  21337138172095630979450670116, [
  (.fR,11)]⟩

private def e56 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[2,1],[false,true,true,true]⟩, ⟨[false,true,true,true,false],[2,1],[true,true,false,true]⟩,
  21079847646329837047757210398, [
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,14),(.f2,13),(.f1,12),
  (.t0,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),
  (.fR,13),(.fR,12)]⟩

private def e57 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[2,1],[true,true,false,false]⟩, ⟨[false,false,false,true,true],[2,1],[true,true,false]⟩,
  15313553471218443181763886952, [
  (.fR,11)]⟩

private def e58 : PadEdge :=
  ⟨⟨[false,false,false,true,true],[2,1],[true,true,true,true]⟩, ⟨[true,true,false,true,true],[1,1],[false,false,false,true]⟩,
  2009543063035126338304864700, [
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),
  (.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,14),(.t2,13),(.f2,12),
  (.t1,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),
  (.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),
  (.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.fR,13),(.fR,12)]⟩

private def e59 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[1,0],[true,true,true]⟩, ⟨[false,false,true,true,true],[2,1],[false,true,true,true]⟩,
  32410739234154527343102478124, [
  (.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),
  (.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),
  (.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e60 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[1,1],[true,true]⟩, ⟨[true,false,true,false,true],[1,0],[true,false,true]⟩,
  26560000081080607115260183642, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def chunk3 : List PadEdge := [
  e41,e42,e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59,e60]

private theorem valid_chunk3 : chunk3.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk3 : chunk3.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk3 : chunk3.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e61 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[1,1],[false,true,true]⟩, ⟨[true,false,true,false,true],[1,0],[false,false,true,false]⟩,
  5165883763462831493185465964, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7)]⟩

private def e62 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[1,1],[true,false,true]⟩, ⟨[true,false,true,false,true],[1,0],[true,false]⟩,
  3712028692465328217098583098, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),
  (.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.fR,11),(.fR,10),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e63 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[1,1],[true,true,false]⟩, ⟨[false,false,true,false,false],[1,1],[true,true]⟩,
  4862809731097958508453320068, [
  (.fR,10)]⟩

private def e64 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[1,1],[true,true,false,true]⟩, ⟨[true,false,true,false,true],[1,0],[true,false,true]⟩,
  13158820005096168418384398010, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),
  (.f1,7)]⟩

private def e65 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[2,0],[false,false,true]⟩, ⟨[true,true,false,false,false],[2,1],[true,true,false]⟩,
  54648505334273268765270030090, [
  (.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e66 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[2,0],[false,false,true,false]⟩, ⟨[false,false,true,false,false],[2,0],[false,false,true]⟩,
  58960988392163848838337772952, [
  (.fR,11)]⟩

private def e67 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[2,1],[true,true]⟩, ⟨[true,true,false,false,true],[2,0],[true,false,true]⟩,
  22117826193132277529584925796, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),
  (.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.tR,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e68 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[2,1],[false,true,true]⟩, ⟨[true,true,false,false,true],[2,0],[false,false,true,false]⟩,
  4705404536819318401915290168, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7)]⟩

private def e69 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[2,1],[false,false,false,true]⟩, ⟨[true,true,true,false,false],[1,0],[false,true,false]⟩,
  4014953293800155526259980960, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.fR,11),(.tR,10),(.f2,9),(.f1,8),
  (.f0,7)]⟩

private def e70 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[2,1],[false,true,true,false]⟩, ⟨[false,false,true,false,false],[2,1],[false,true,true]⟩,
  460282270678071091115699152, [
  (.fR,11)]⟩

private def e71 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[2,1],[true,true,false,true]⟩, ⟨[true,true,false,false,true],[2,0],[true,false,true]⟩,
  4745906871204771801760707716, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),
  (.f1,7)]⟩

private def e72 : PadEdge :=
  ⟨⟨[false,false,true,false,false],[2,1],[true,true,true,true]⟩, ⟨[true,false,true,false,false],[1,1],[false,false,true,true]⟩,
  714626031006516150668611318, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),
  (.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),
  (.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,14),(.t2,13),(.t2,12),
  (.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,14),
  (.t2,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),
  (.l1,0),(.tR,15),(.f2,14),(.t1,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),
  (.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,15),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),
  (.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),
  (.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),
  (.f1,11),(.t0,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.fR,12)]⟩

private def e73 : PadEdge :=
  ⟨⟨[false,false,true,false,true],[1,0],[true]⟩, ⟨[false,true,true,true,false],[1,1],[false,true]⟩,
  44056100328203144179822450718, [
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),
  (.t1,1),(.l2,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.fR,11),
  (.fR,10),(.tR,9),(.t2,8),(.f2,7)]⟩

private def e74 : PadEdge :=
  ⟨⟨[false,false,true,false,true],[1,0],[true,false,false]⟩, ⟨[false,false,true,false,true],[1,0],[true,false]⟩,
  2806719904691789856518460564, [
  (.fR,10)]⟩

private def e75 : PadEdge :=
  ⟨⟨[false,false,true,false,true],[1,1],[false,true]⟩, ⟨[true,false,true,true,false],[1,0],[true,false]⟩,
  24503672769705407709657815374, [
  (.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),
  (.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.fR,10),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e76 : PadEdge :=
  ⟨⟨[false,false,true,false,true],[1,1],[false,false,false,true]⟩, ⟨[true,false,true,true,false],[1,0],[false,false,true,false]⟩,
  1090659965997553923944678868, [
  (.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.f0,7)]⟩

private def e77 : PadEdge :=
  ⟨⟨[false,false,true,false,true],[1,1],[false,false,true,true]⟩, ⟨[true,false,true,true,false],[1,0],[false,true,false,false]⟩,
  19185828218291635423038451932, [
  (.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),
  (.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),
  (.f0,7),(.fR,12)]⟩

private def e78 : PadEdge :=
  ⟨⟨[false,false,true,false,true],[1,1],[true,false,false,true]⟩, ⟨[true,false,true,true,false],[1,0],[true,false,true,true]⟩,
  2077910321229360495879385380, [
  (.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7)]⟩

private def e79 : PadEdge :=
  ⟨⟨[false,false,true,false,true],[2,0],[true,false,true,true]⟩, ⟨[true,false,false,false,false],[2,1],[false,true,true,true]⟩,
  39570263374822296972821770326, [
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),
  (.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,14),(.tR,13),(.t2,12),
  (.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),
  (.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.fR,14),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),
  (.f2,3),(.t1,2),(.t2,1),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.fR,13),(.fR,12)]⟩

private def e80 : PadEdge :=
  ⟨⟨[false,false,true,false,true],[2,0],[true,true,true,false]⟩, ⟨[false,false,true,false,true],[2,0],[true,true,true]⟩,
  27688923255408462682426605873, [
  (.fR,11)]⟩

private def chunk4 : List PadEdge := [
  e61,e62,e63,e64,e65,e66,e67,e68,e69,e70,e71,e72,e73,e74,e75,e76,e77,e78,e79,e80]

private theorem valid_chunk4 : chunk4.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk4 : chunk4.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk4 : chunk4.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e81 : PadEdge :=
  ⟨⟨[false,false,true,false,true],[2,1],[false,false,false,true]⟩, ⟨[true,true,false,true,false],[2,0],[false,false,true,false]⟩,
  3106682328483418328894177888, [
  (.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.f0,7)]⟩

private def e82 : PadEdge :=
  ⟨⟨[false,false,true,false,true],[2,1],[true,false,false,true]⟩, ⟨[true,true,false,true,false],[2,0],[true,false,true,true]⟩,
  20517730728865555504848890374, [
  (.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7)]⟩

private def e83 : PadEdge :=
  ⟨⟨[false,false,true,true,false],[1,0],[false,true]⟩, ⟨[true,true,true,true,true],[2,0],[true,false]⟩,
  25077229923650621848227958940, [
  (.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),
  (.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),
  (.t0,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),
  (.t2,1),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e84 : PadEdge :=
  ⟨⟨[false,false,true,true,false],[1,0],[false,true,false]⟩, ⟨[false,false,true,true,false],[1,0],[false,true]⟩,
  17842664203053644887020074624, [
  (.fR,10)]⟩

private def e85 : PadEdge :=
  ⟨⟨[false,false,true,true,false],[1,0],[false,true,true,true]⟩, ⟨[true,true,true,true,true],[2,0],[false,false,true,false]⟩,
  66589727740062913864975134344, [
  (.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.t0,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,14),(.tR,13),
  (.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),
  (.fR,13),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7)]⟩

private def e86 : PadEdge :=
  ⟨⟨[false,false,true,true,false],[1,0],[true,true,false,true]⟩, ⟨[true,false,true,true,true],[1,0],[false,true,false]⟩,
  23782671410766982893139367348, [
  (.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.fR,12),(.fR,11),(.tR,10),(.f2,9),(.f1,8),
  (.f0,7)]⟩

private def e87 : PadEdge :=
  ⟨⟨[false,false,true,true,false],[1,1],[false,true,true]⟩, ⟨[true,false,true,true,true],[1,0],[true,true,true,false]⟩,
  44833558856621699570364694516, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e88 : PadEdge :=
  ⟨⟨[false,false,true,true,false],[1,1],[false,true,true,true]⟩, ⟨[false,true,false,true,false],[2,0],[true,false,true,true]⟩,
  15956928873538270789903446166, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e89 : PadEdge :=
  ⟨⟨[false,false,true,true,false],[2,0],[true,false,true,true]⟩, ⟨[true,true,false,true,true],[2,0],[false,false,false,true]⟩,
  9264341157038355049863574298, [
  (.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.f0,7),(.fR,12)]⟩

private def e90 : PadEdge :=
  ⟨⟨[false,false,true,true,false],[2,1],[]⟩, ⟨[true,true,false,true,true],[2,1],[false]⟩,
  6569164714920623579601349814, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.f1,5),
  (.t0,4),(.t1,3),(.t2,2),(.t2,1),(.tR,8),(.f2,7)]⟩

private def e91 : PadEdge :=
  ⟨⟨[false,false,true,true,false],[2,1],[false,true,true]⟩, ⟨[true,true,false,true,true],[2,0],[true,true,true,false]⟩,
  60831471440186787662007005520, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e92 : PadEdge :=
  ⟨⟨[false,false,true,true,false],[2,1],[true,false,false,true]⟩, ⟨[true,true,false,true,true],[2,1],[false,false,false,true]⟩,
  3872274747073192241274564980, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7)]⟩

private def e93 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[1,0],[true,false]⟩, ⟨[false,false,true,true,true],[1,0],[true]⟩,
  59200936097821446387506302529, [
  (.fR,9)]⟩

private def e94 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[1,0],[true,true,true]⟩, ⟨[true,true,false,false,false],[1,0],[true,false,true,true]⟩,
  53166504240183960067862986188, [
  (.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e95 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[1,0],[false,false,true,false]⟩, ⟨[false,false,true,true,true],[1,0],[false,false,true]⟩,
  50523869798943941045242104991, [
  (.fR,11)]⟩

private def e96 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[1,0],[true,true,true,false]⟩, ⟨[false,false,true,true,true],[1,0],[true,true,true]⟩,
  128719855194340179167149533608, [
  (.fR,11)]⟩

private def e97 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[1,1],[true,true]⟩, ⟨[true,true,false,false,false],[1,1],[true,true,false]⟩,
  17629232172357548505090135284, [
  (.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),
  (.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e98 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[2,0],[true]⟩, ⟨[true,true,true,false,false],[2,0],[true,false]⟩,
  16128491262439792030036592486, [
  (.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e99 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[2,0],[true,false]⟩, ⟨[false,false,true,true,true],[2,0],[true]⟩,
  51691142257537342734270212502, [
  (.fR,9)]⟩

private def e100 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[2,0],[false,true,false]⟩, ⟨[false,false,true,true,true],[2,0],[false,true]⟩,
  26437585805761350009199516249, [
  (.fR,10)]⟩

private def chunk5 : List PadEdge := [
  e81,e82,e83,e84,e85,e86,e87,e88,e89,e90,e91,e92,e93,e94,e95,e96,e97,e98,e99,e100]

private theorem valid_chunk5 : chunk5.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk5 : chunk5.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk5 : chunk5.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e101 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[2,0],[false,false,false,true]⟩, ⟨[true,true,true,true,false],[1,1],[true,true,false,true]⟩,
  7789425990435997842466526648, [
  (.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),
  (.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),
  (.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7)]⟩

private def e102 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[2,0],[true,false,true,true]⟩, ⟨[true,true,true,false,false],[2,0],[false,true,true,true]⟩,
  42359320025182463655956297760, [
  (.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),
  (.f0,7),(.fR,12)]⟩

private def e103 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[2,1],[true,true]⟩, ⟨[true,true,true,false,false],[2,1],[true,true,false]⟩,
  40318108056873667172013900302, [
  (.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),
  (.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e104 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[2,1],[true,true,false]⟩, ⟨[false,false,true,true,true],[2,1],[true,true]⟩,
  97435658909686978816498847454, [
  (.fR,10)]⟩

private def e105 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[2,1],[false,false,false,true]⟩, ⟨[true,true,true,false,false],[2,0],[true,true,true,false]⟩,
  12539158739819834281265620974, [
  (.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.f1,7)]⟩

private def e106 : PadEdge :=
  ⟨⟨[false,false,true,true,true],[2,1],[true,true,true,true]⟩, ⟨[false,false,true,true,false],[1,0],[true,true,true,false]⟩,
  16316639387033801885390089680, [
  (.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),
  (.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,14),(.t2,13),(.f2,12),
  (.t1,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,14),
  (.f2,13),(.f1,12),(.t0,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),
  (.l1,0),(.fR,15),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,15),(.fR,14),(.tR,13),(.t2,12),
  (.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,13),(.f2,12),
  (.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.fR,13),(.fR,12)]⟩

private def e107 : PadEdge :=
  ⟨⟨[false,true,false,false,false],[1,0],[false,false,true]⟩, ⟨[true,true,false,false,true],[1,0],[false,true,false]⟩,
  3552639063297375204364949970, [
  (.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e108 : PadEdge :=
  ⟨⟨[false,true,false,false,false],[1,0],[false,false,true,false]⟩, ⟨[false,true,false,false,false],[1,0],[false,false,true]⟩,
  22032441248374236780739962525, [
  (.fR,11)]⟩

private def e109 : PadEdge :=
  ⟨⟨[false,true,false,false,false],[1,0],[true,false,true,true]⟩, ⟨[true,true,false,false,true],[1,0],[true,true,false,true]⟩,
  22629561265139227069041243280, [
  (.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),
  (.f1,7),(.fR,12)]⟩

private def e110 : PadEdge :=
  ⟨⟨[false,true,false,false,false],[1,1],[true,true]⟩, ⟨[false,false,true,false,false],[2,0],[true,false,true,true]⟩,
  32918716138009744166649576360, [
  (.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),
  (.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),
  (.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),
  (.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),
  (.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e111 : PadEdge :=
  ⟨⟨[false,true,false,false,false],[1,1],[false,true,true]⟩, ⟨[true,true,false,false,true],[1,1],[true,false,true,false]⟩,
  3712028692465328217098583098, [
  (.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7)]⟩

private def e112 : PadEdge :=
  ⟨⟨[false,true,false,false,false],[1,1],[false,false,false,true]⟩, ⟨[true,true,false,false,true],[1,1],[false,true,false,false]⟩,
  8438434140527327349649197218, [
  (.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),
  (.f2,7)]⟩

private def e113 : PadEdge :=
  ⟨⟨[false,true,false,false,false],[2,0],[true]⟩, ⟨[true,true,true,false,true],[2,1],[false]⟩,
  2643159506734497463942508348, [
  (.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),
  (.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.fR,9),(.tR,8),(.f2,7)]⟩

private def e114 : PadEdge :=
  ⟨⟨[false,true,false,false,false],[2,0],[true,false]⟩, ⟨[false,true,false,false,false],[2,0],[true]⟩,
  23639080610411036342761277764, [
  (.fR,9)]⟩

private def e115 : PadEdge :=
  ⟨⟨[false,true,false,false,false],[2,0],[true,true,true]⟩, ⟨[true,true,true,false,true],[2,1],[false,false,false,true]⟩,
  47099470017581684965040718762, [
  (.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7)]⟩

private def e116 : PadEdge :=
  ⟨⟨[false,true,false,false,false],[2,0],[true,false,true,true]⟩, ⟨[true,true,true,false,true],[2,0],[true,true,false,true]⟩,
  24470391212611235781887592388, [
  (.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),
  (.f1,7),(.fR,12)]⟩

private def e117 : PadEdge :=
  ⟨⟨[false,true,false,false,false],[2,1],[]⟩, ⟨[false,true,true,true,false],[1,1],[false]⟩,
  3110642569467861954850481062, [
  (.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),
  (.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),
  (.f2,1),(.tR,8),(.f2,7)]⟩

private def e118 : PadEdge :=
  ⟨⟨[false,true,false,false,false],[2,1],[false,true,false,false]⟩, ⟨[false,true,false,false,false],[2,1],[false,true,false]⟩,
  3662535913047498250370122996, [
  (.fR,11)]⟩

private def e119 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[1,0],[true]⟩, ⟨[true,true,false,true,false],[1,1],[false,true]⟩,
  19774590545326572763160651458, [
  (.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),
  (.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.tR,9),(.t2,8),(.f2,7)]⟩

private def e120 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[1,0],[false,true]⟩, ⟨[true,true,false,true,false],[1,1],[false]⟩,
  6281153864761141641249458946, [
  (.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),
  (.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.fR,10),(.fR,9),(.tR,8),(.f2,7)]⟩

private def chunk6 : List PadEdge := [
  e101,e102,e103,e104,e105,e106,e107,e108,e109,e110,e111,e112,e113,e114,e115,e116,e117,e118,e119,e120]

private theorem valid_chunk6 : chunk6.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk6 : chunk6.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk6 : chunk6.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e121 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[1,0],[true,true,true]⟩, ⟨[true,true,false,true,false],[1,1],[false,true,true,true]⟩,
  1560626507376955110205950326, [
  (.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e122 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[1,0],[false,true,false,true]⟩, ⟨[true,true,false,true,false],[1,1],[false]⟩,
  4134665699507181219887773308, [
  (.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.f2,9),
  (.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.fR,12),(.fR,11),(.fR,10),(.fR,9),(.tR,8),
  (.f2,7)]⟩

private def e123 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[1,0],[false,true,true,true]⟩, ⟨[false,true,true,false,true],[2,1],[true,true,false,true]⟩,
  2738043563680215141801464772, [
  (.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e124 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[1,1],[]⟩, ⟨[true,false,true,false,false],[1,1],[false]⟩,
  36472270674511680187816791010, [
  (.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.fR,8),(.fR,7),(.tR,6),(.t2,5),
  (.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,8),(.f2,7)]⟩

private def e125 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[1,1],[false,true,false]⟩, ⟨[false,true,false,false,true],[1,1],[false,true]⟩,
  4658083661765405169381495444, [
  (.fR,10)]⟩

private def e126 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[1,1],[false,true,true,true]⟩, ⟨[false,true,true,true,false],[2,0],[false,false,false,true]⟩,
  7805992640520300285001675822, [
  (.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.f0,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.fR,13),(.tR,12),(.f2,11),
  (.f1,10),(.f0,9),(.f0,8),(.f0,7),(.fR,12)]⟩

private def e127 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[2,0],[false,true,false]⟩, ⟨[false,true,false,false,true],[2,0],[false,true]⟩,
  7305176994800460906286751192, [
  (.fR,10)]⟩

private def e128 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[2,0],[true,false,true,true]⟩, ⟨[true,true,true,true,false],[2,1],[false,false,true,true]⟩,
  476071332029529279267935348, [
  (.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),
  (.f2,7),(.fR,12)]⟩

private def e129 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[2,1],[]⟩, ⟨[true,false,true,true,false],[2,0],[true,false]⟩,
  46514896763405239005684364486, [
  (.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.fR,8),(.fR,7),(.tR,6),(.t2,5),
  (.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),
  (.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.tR,9),(.f2,8),
  (.f1,7)]⟩

private def e130 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[2,1],[false]⟩, ⟨[false,true,false,false,true],[2,1],[]⟩,
  21012967983224550382767241210, [
  (.fR,8)]⟩

private def e131 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[2,1],[true,false,true]⟩, ⟨[false,true,true,true,true],[1,0],[true,false]⟩,
  13430319728825097947664513232, [
  (.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),
  (.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),
  (.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e132 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[2,1],[true,false,false,true]⟩, ⟨[true,false,true,false,true],[2,0],[false,true,false,true]⟩,
  13286850632301176103818692630, [
  (.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),
  (.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),
  (.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),
  (.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,14),
  (.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.tR,11),
  (.t2,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e133 : PadEdge :=
  ⟨⟨[false,true,false,false,true],[2,1],[true,true,true,true]⟩, ⟨[true,false,true,false,true],[2,0],[true,false,true]⟩,
  18326182450068928223694954380, [
  (.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),
  (.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,14),(.t2,13),(.f2,12),
  (.f1,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,14),
  (.f2,13),(.t1,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),
  (.l2,0),(.fR,15),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),
  (.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e134 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[1,0],[true]⟩, ⟨[false,true,true,true,true],[2,1],[false]⟩,
  25969411842914053113825095990, [
  (.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.tR,8),
  (.f2,7)]⟩

private def e135 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[1,0],[false,false,false,true]⟩, ⟨[true,true,false,true,true],[1,0],[true,true,true,false]⟩,
  10770576486017793133587501962, [
  (.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.f1,7)]⟩

private def e136 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[1,1],[]⟩, ⟨[false,true,true,true,true],[2,1],[false,true]⟩,
  41802882047434136784815030078, [
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),
  (.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.tR,9),(.t2,8),
  (.f2,7)]⟩

private def e137 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[1,1],[false]⟩, ⟨[false,true,false,true,false],[1,1],[]⟩,
  14497438201018118855896661978, [
  (.fR,8)]⟩

private def e138 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[1,1],[false,true]⟩, ⟨[false,true,true,true,true],[2,1],[false,true]⟩,
  91283498077115496656081004982, [
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),
  (.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),
  (.t0,2),(.t1,1),(.tR,9),(.t2,8),(.f2,7)]⟩

private def e139 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[1,1],[false,true,true]⟩, ⟨[false,true,true,true,true],[2,0],[true,true,true,false]⟩,
  25477615668943556834670731942, [
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),
  (.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e140 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[1,1],[true,true,false,true]⟩, ⟨[false,true,true,true,true],[2,1],[false,true,true,true]⟩,
  537086371066787319966137770, [
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),
  (.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def chunk7 : List PadEdge := [
  e121,e122,e123,e124,e125,e126,e127,e128,e129,e130,e131,e132,e133,e134,e135,e136,e137,e138,e139,e140]

private theorem valid_chunk7 : chunk7.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk7 : chunk7.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk7 : chunk7.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e141 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[2,0],[true]⟩, ⟨[true,false,true,true,false],[2,0],[true,false,true]⟩,
  3895418824060356838158170076, [
  (.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),
  (.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),
  (.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.tR,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e142 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[2,0],[true,true,true]⟩, ⟨[true,true,true,true,true],[2,1],[true,true,false,true]⟩,
  16414081490438573669786543448, [
  (.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e143 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[2,0],[true,false,true,true]⟩, ⟨[true,true,true,true,true],[2,1],[true,false,false,true]⟩,
  16014923148627855220027025626, [
  (.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.t0,7),(.fR,12)]⟩

private def e144 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[2,0],[true,true,true,false]⟩, ⟨[false,true,false,true,false],[2,0],[true,true,true]⟩,
  95480488473345537091099558563, [
  (.fR,11)]⟩

private def e145 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[2,1],[false,true]⟩, ⟨[true,false,true,true,false],[2,0],[true,false,true,true]⟩,
  48971267564324616962435016554, [
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),
  (.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),
  (.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e146 : PadEdge :=
  ⟨⟨[false,true,false,true,false],[2,1],[false,true,false]⟩, ⟨[false,true,false,true,false],[2,1],[false,true]⟩,
  3662535913047498250370122996, [
  (.fR,10)]⟩

private def e147 : PadEdge :=
  ⟨⟨[false,true,false,true,true],[1,1],[false,true,true]⟩, ⟨[true,false,false,false,false],[2,1],[true,true,false]⟩,
  45789636116855414266673993220, [
  (.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),
  (.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),
  (.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e148 : PadEdge :=
  ⟨⟨[false,true,false,true,true],[1,1],[false,true,false,false]⟩, ⟨[false,true,false,true,true],[1,1],[false,true,false]⟩,
  2329041830882702584690747722, [
  (.fR,11)]⟩

private def e149 : PadEdge :=
  ⟨⟨[false,true,false,true,true],[2,0],[false,false,true]⟩, ⟨[false,false,false,false,false],[1,0],[true,true,true,false]⟩,
  57378043135801425015566323578, [
  (.l2,0),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e150 : PadEdge :=
  ⟨⟨[false,true,false,true,true],[2,0],[false,false,true,false]⟩, ⟨[false,true,false,true,true],[2,0],[false,false,true]⟩,
  60353227405249185957941571156, [
  (.fR,11)]⟩

private def e151 : PadEdge :=
  ⟨⟨[false,true,false,true,true],[2,1],[false,true,true]⟩, ⟨[false,false,false,false,false],[1,1],[true,true,false,true]⟩,
  17144497228535600433969081496, [
  (.l2,0),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e152 : PadEdge :=
  ⟨⟨[false,true,false,true,true],[2,1],[true,true,false]⟩, ⟨[false,true,false,true,true],[2,1],[true,true]⟩,
  2822628209950931487622388286, [
  (.fR,10)]⟩

private def e153 : PadEdge :=
  ⟨⟨[false,true,false,true,true],[2,1],[false,true,false,false]⟩, ⟨[false,true,false,true,true],[2,1],[false,true,false]⟩,
  3480617748855843488921797700, [
  (.fR,11)]⟩

private def e154 : PadEdge :=
  ⟨⟨[false,true,false,true,true],[2,1],[false,true,true,true]⟩, ⟨[true,false,true,true,true],[2,0],[true,false,false,false]⟩,
  14574143570021637034256021742, [
  (.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),
  (.f1,12),(.t0,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),
  (.f2,2),(.t1,1),(.l2,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,14),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.f2,9),
  (.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7)]⟩

private def e155 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[1,0],[true,false]⟩, ⟨[false,true,true,false,false],[1,0],[true]⟩,
  71529217338167331285072301795, [
  (.fR,9)]⟩

private def e156 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[1,0],[false,true,false]⟩, ⟨[false,true,true,false,false],[1,0],[false,true]⟩,
  88012038713536860736516447724, [
  (.fR,10)]⟩

private def e157 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[1,0],[true,true,true]⟩, ⟨[true,false,false,false,true],[2,1],[true,true,false,true]⟩,
  3751316161473591138892401094, [
  (.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),
  (.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e158 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[1,0],[false,true,true,true]⟩, ⟨[true,false,false,false,true],[2,1],[false,false,true,true]⟩,
  14732308867794702693034271804, [
  (.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.fR,13),(.tR,12),(.f2,11),
  (.f1,10),(.t0,9),(.t1,8),(.f2,7),(.fR,12)]⟩

private def e159 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[1,0],[true,true,true,false]⟩, ⟨[false,true,true,false,false],[1,0],[true,true,true]⟩,
  40866243862048037659894667508, [
  (.fR,11)]⟩

private def e160 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[1,1],[false,false]⟩, ⟨[false,true,true,false,false],[1,1],[false]⟩,
  7305176994800460906286751192, [
  (.fR,9)]⟩

private def chunk8 : List PadEdge := [
  e141,e142,e143,e144,e145,e146,e147,e148,e149,e150,e151,e152,e153,e154,e155,e156,e157,e158,e159,e160]

private theorem valid_chunk8 : chunk8.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk8 : chunk8.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk8 : chunk8.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e161 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[1,1],[false,false,false]⟩, ⟨[false,true,true,false,false],[1,1],[false,false]⟩,
  7305176994800460906286751192, [
  (.fR,10)]⟩

private def e162 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[1,1],[false,true,true]⟩, ⟨[true,true,true,true,false],[1,0],[false,false,true,false]⟩,
  39999236481675133843659082228, [
  (.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7)]⟩

private def e163 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[1,1],[false,false,false,true]⟩, ⟨[false,false,true,false,true],[1,0],[true,true,true,false]⟩,
  28683117868402712302746258882, [
  (.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),
  (.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,12),(.fR,11),(.tR,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),(.f2,9),
  (.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e164 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[2,0],[true]⟩, ⟨[false,false,false,false,true],[1,0],[true,false]⟩,
  51990676945181845653209821118, [
  (.l2,0),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e165 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[2,0],[false,true]⟩, ⟨[false,false,false,false,true],[1,0],[false,true,false]⟩,
  5720218051261911440969332336, [
  (.l2,0),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e166 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[2,0],[false,true,false]⟩, ⟨[false,true,true,false,false],[2,0],[false,true]⟩,
  12234884696732239309707662747, [
  (.fR,10)]⟩

private def e167 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[2,0],[true,false,true]⟩, ⟨[false,false,false,false,true],[1,0],[true,false,false,false]⟩,
  762664837705048331223325368, [
  (.l2,0),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7)]⟩

private def e168 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[2,0],[true,true,true]⟩, ⟨[false,false,false,false,true],[1,0],[true,false,true,true]⟩,
  2447316412499157844884558754, [
  (.l2,0),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e169 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[2,0],[false,false,false,true]⟩, ⟨[false,false,false,false,true],[1,0],[false,false,false,true]⟩,
  2115881374667415173379925782, [
  (.l2,0),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.f0,7),(.fR,12)]⟩

private def e170 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[2,0],[false,true,true,true]⟩, ⟨[true,true,false,true,true],[1,0],[false,true,true,true]⟩,
  13841784972915572944887124582, [
  (.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.t1,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),
  (.f1,12),(.f0,11),(.f0,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),
  (.f2,2),(.t1,1),(.l2,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,14),(.t2,13),(.f2,12),
  (.f1,11),(.t0,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),
  (.f2,13),(.t1,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),
  (.fR,14),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.fR,12)]⟩

private def e171 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[2,1],[false,true,true]⟩, ⟨[false,false,false,false,true],[1,1],[false,false,false,true]⟩,
  7773627566559880521132580414, [
  (.l2,0),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7)]⟩

private def e172 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[2,1],[false,false,false,true]⟩, ⟨[false,false,false,false,true],[1,0],[true,true,false,true]⟩,
  10326911532620103853366581844, [
  (.l2,0),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),
  (.f1,7),(.fR,12)]⟩

private def e173 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[2,1],[false,false,true,true]⟩, ⟨[true,false,false,false,true],[1,1],[false,true,true,true]⟩,
  25189009460074307895562867048, [
  (.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e174 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[2,1],[false,true,true,true]⟩, ⟨[true,false,false,false,true],[1,1],[true,false,true,false]⟩,
  15431018535241902104150563172, [
  (.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.tR,13),(.f2,12),(.t1,11),
  (.f2,10),(.f1,9),(.f0,8),(.t0,7),(.fR,13),(.fR,12)]⟩

private def e175 : PadEdge :=
  ⟨⟨[false,true,true,false,false],[2,1],[true,false,false,true]⟩, ⟨[false,false,false,false,true],[1,1],[false,false,true,true]⟩,
  34499381689510078604802338884, [
  (.l2,0),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),
  (.f2,7),(.fR,12)]⟩

private def e176 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[1,0],[true]⟩, ⟨[false,false,true,true,false],[1,0],[true,false]⟩,
  3960914286295672298344736904, [
  (.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.fR,11),(.fR,10),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e177 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[1,0],[true,false,false]⟩, ⟨[false,true,true,false,true],[1,0],[true,false]⟩,
  18636264660174805974222352136, [
  (.fR,10)]⟩

private def e178 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[1,0],[true,false,false,false]⟩, ⟨[false,true,true,false,true],[1,0],[true,false,false]⟩,
  18636264660174805974222352136, [
  (.fR,11)]⟩

private def e179 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[1,0],[true,true,false,true]⟩, ⟨[false,false,true,true,false],[1,0],[false,true,true,true]⟩,
  67066055741146417668913774316, [
  (.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),
  (.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),
  (.f0,7),(.fR,12)]⟩

private def e180 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[1,1],[false,true,false,false]⟩, ⟨[false,true,true,false,true],[1,1],[false,true,false]⟩,
  2329041830882702584690747722, [
  (.fR,11)]⟩

private def chunk9 : List PadEdge := [
  e161,e162,e163,e164,e165,e166,e167,e168,e169,e170,e171,e172,e173,e174,e175,e176,e177,e178,e179,e180]

private theorem valid_chunk9 : chunk9.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk9 : chunk9.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk9 : chunk9.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e181 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[2,0],[false,true]⟩, ⟨[true,false,false,true,false],[1,0],[true,false]⟩,
  32451436805511838499222922030, [
  (.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7),
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e182 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[2,0],[true,false]⟩, ⟨[false,true,true,false,true],[2,0],[true]⟩,
  33464110370913668309382814246, [
  (.fR,9)]⟩

private def e183 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[2,0],[false,false,true]⟩, ⟨[true,false,false,true,false],[1,0],[false,false,true,false]⟩,
  7287667327338341015442990440, [
  (.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12),(.tR,11),(.t2,10),(.f2,9),
  (.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7)]⟩

private def e184 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[2,0],[true,false,true,true]⟩, ⟨[false,false,true,false,false],[2,1],[false,true,true,false]⟩,
  460282270678071091115699152, [
  (.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.t0,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,14),(.tR,13),
  (.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.fR,12)]⟩

private def e185 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[2,0],[true,true,false,true]⟩, ⟨[true,false,false,true,false],[1,0],[true,false,true,true]⟩,
  41888966639290203071081897556, [
  (.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),
  (.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.tR,11),(.t2,10),(.t2,9),
  (.f2,8),(.f1,7)]⟩

private def e186 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[2,1],[false]⟩, ⟨[false,true,true,false,true],[2,1],[]⟩,
  38720376233004397425283657628, [
  (.fR,8)]⟩

private def e187 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[2,1],[false,true]⟩, ⟨[false,false,false,true,false],[1,0],[false,true,false]⟩,
  18824625143429143015849955746, [
  (.l2,0),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e188 : PadEdge :=
  ⟨⟨[false,true,true,false,true],[2,1],[false,false,false,true]⟩, ⟨[false,false,false,true,false],[1,0],[false,false,false,true]⟩,
  304427694533536597691108432, [
  (.l2,0),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.f0,7),(.fR,12)]⟩

private def e189 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[1,0],[false,true]⟩, ⟨[false,false,false,false,false],[1,0],[false,true,true,true]⟩,
  12553651347407764550167178142, [
  (.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),
  (.f0,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),
  (.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.fR,14),(.fR,13),(.tR,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.f0,7),(.fR,12)]⟩

private def e190 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[1,0],[false,false,true]⟩, ⟨[false,false,false,false,false],[1,0],[false,true,true,true]⟩,
  33054312477401236658928275660, [
  (.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),
  (.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),
  (.f0,2),(.t0,1),(.l1,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),
  (.t0,2),(.t1,1),(.l2,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),
  (.f2,3),(.t1,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.fR,12)]⟩

private def e191 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[1,0],[false,true,false,true]⟩, ⟨[false,false,false,false,false],[1,0],[false,true,true,true]⟩,
  4134665699507181219887773308, [
  (.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.f2,9),
  (.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,13),(.fR,12),(.fR,11),(.tR,10),
  (.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),
  (.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),
  (.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.fR,14),(.fR,13),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.fR,12)]⟩

private def e192 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[1,1],[false]⟩, ⟨[false,true,true,true,false],[1,1],[]⟩,
  45735261703547309446698832600, [
  (.fR,8)]⟩

private def e193 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[1,1],[false,true,true]⟩, ⟨[false,false,false,false,false],[2,0],[true,true,true,false]⟩,
  17418575426678967289194305168, [
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e194 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[1,1],[false,true,true,false]⟩, ⟨[false,true,true,true,false],[1,1],[false,true,true]⟩,
  15043876142112519948795588752, [
  (.fR,11)]⟩

private def e195 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[1,1],[false,true,true,true]⟩, ⟨[true,false,true,false,false],[2,1],[false,false,false,true]⟩,
  41204524605833886470233994294, [
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.f2,7)]⟩

private def e196 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[1,1],[true,true,false,true]⟩, ⟨[false,false,false,false,false],[2,1],[false,true,true]⟩,
  3590445641006054261786723608, [
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),
  (.f2,7)]⟩

private def e197 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[1,1],[true,true,true,true]⟩, ⟨[false,true,false,true,true],[2,1],[false,false,true,true]⟩,
  3327651462173598758253969402, [
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),
  (.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),
  (.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.t2,11),
  (.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,14),(.t2,13),
  (.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,15),(.t2,14),(.f2,13),(.t1,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,15),(.f2,14),(.f1,13),(.f0,12),(.f0,11),(.t0,10),(.f1,9),(.f0,8),
  (.t0,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,16),(.tR,15),(.f2,14),(.f1,13),
  (.t0,12),(.t1,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,15),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),
  (.f0,3),(.t0,2),(.t1,1),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.fR,14),
  (.fR,13),(.fR,12)]⟩

private def e198 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[2,0],[false,true]⟩, ⟨[false,false,false,true,false],[1,1],[true,true,false]⟩,
  7805992640520300285001675822, [
  (.l2,0),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e199 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[2,1],[false,true,true]⟩, ⟨[true,false,false,true,true],[1,0],[true,false,true,true]⟩,
  30282777625124485255922958432, [
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7)]⟩

private def e200 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[2,1],[false,true,true,true]⟩, ⟨[true,false,false,true,true],[1,0],[true,false,true,true]⟩,
  44179066665338800514038695036, [
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.fR,13),(.fR,12)]⟩

private def chunk10 : List PadEdge := [
  e181,e182,e183,e184,e185,e186,e187,e188,e189,e190,e191,e192,e193,e194,e195,e196,e197,e198,e199,e200]

private theorem valid_chunk10 : chunk10.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk10 : chunk10.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk10 : chunk10.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e201 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[2,1],[true,true,false,true]⟩, ⟨[true,false,false,true,true],[1,1],[false,false,false,true]⟩,
  12005095186348669959841135852, [
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.tR,11),(.t2,10),(.f2,9),
  (.t1,8),(.f2,7)]⟩

private def e202 : PadEdge :=
  ⟨⟨[false,true,true,true,false],[2,1],[true,true,true,true]⟩, ⟨[true,true,false,true,false],[2,1],[true,false,false,true]⟩,
  13981650960644523099953448510, [
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.t2,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.t2,13),
  (.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,14),(.t2,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),
  (.f2,2),(.t1,1),(.l2,0),(.tR,15),(.t2,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),
  (.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,15),(.f2,14),(.f1,13),(.f0,12),(.t0,11),
  (.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.fR,15),(.tR,14),(.f2,13),
  (.t1,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.fR,14),(.fR,13),(.fR,12)]⟩

private def e203 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[1,0],[true,true,true]⟩, ⟨[false,false,false,false,true],[2,0],[true,false,true,true]⟩,
  68009235161765877076110209326, [
  (.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e204 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[1,0],[false,false,false,true]⟩, ⟨[true,false,true,false,true],[2,0],[false,true,false]⟩,
  386410835490838085447426350, [
  (.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12),(.fR,11),(.tR,10),
  (.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e205 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[1,0],[false,true,true,true]⟩, ⟨[true,false,true,false,true],[2,0],[true,false,true]⟩,
  4642131790207764269492509056, [
  (.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.f0,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.fR,13),(.fR,12),(.fR,11),
  (.tR,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e206 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[1,0],[true,false,true,true]⟩, ⟨[false,false,false,false,true],[2,0],[false,true,true,true]⟩,
  13841784972915572944887124582, [
  (.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),
  (.f0,7),(.fR,12)]⟩

private def e207 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[1,1],[false,true]⟩, ⟨[false,false,false,false,true],[2,1],[false,true]⟩,
  10279561692001315682621315214, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),
  (.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.fR,10),(.tR,9),(.t2,8),(.f2,7)]⟩

private def e208 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[1,1],[true,true]⟩, ⟨[false,false,false,false,true],[2,1],[true,true,false]⟩,
  26662813243658120896415446646, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),
  (.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e209 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[1,1],[false,true,true]⟩, ⟨[false,false,false,false,true],[2,1],[false,true,false,false]⟩,
  9181135572704286541681400270, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7)]⟩

private def e210 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[1,1],[false,false,false,true]⟩, ⟨[false,false,false,false,true],[2,0],[true,true,true,false]⟩,
  1098946464514302798810479604, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.f1,7)]⟩

private def e211 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[1,1],[true,false,false,true]⟩, ⟨[false,false,false,false,true],[2,1],[false,true,true,true]⟩,
  23656452157570559154856498916, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.f2,7)]⟩

private def e212 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[2,0],[true,true,true]⟩, ⟨[false,false,false,true,true],[1,1],[false,true,true,true]⟩,
  25477615668943556834670731942, [
  (.l2,0),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e213 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[2,1],[false,true]⟩, ⟨[false,false,false,true,true],[1,1],[true,true,false]⟩,
  81384215053951813767886288236, [
  (.l2,0),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e214 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[2,1],[true,true]⟩, ⟨[true,false,true,false,false],[1,0],[true,false,true]⟩,
  34999724659681034114900021356, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),
  (.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e215 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[2,1],[false,false,false,true]⟩, ⟨[false,false,false,true,true],[1,1],[true,false,false,true]⟩,
  28689787575342801264668153160, [
  (.l2,0),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.t0,7),(.fR,12)]⟩

private def e216 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[2,1],[true,true,false,true]⟩, ⟨[true,false,true,false,false],[1,0],[true,false,true]⟩,
  13595849013951941011790788864, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.fR,11),(.tR,10),(.t2,9),
  (.f2,8),(.f1,7)]⟩

private def e217 : PadEdge :=
  ⟨⟨[false,true,true,true,true],[2,1],[true,true,true,true]⟩, ⟨[true,true,true,true,false],[1,0],[true,true,true,false]⟩,
  6858834793548823708861249326, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.t2,11),
  (.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.t2,13),
  (.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,14),(.f2,13),(.f1,12),(.t0,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),
  (.f2,2),(.t1,1),(.l2,0),(.fR,15),(.tR,14),(.t2,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.t2,13),(.t2,12),(.t2,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,15),(.t2,14),(.t2,13),
  (.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,16),(.t2,15),(.f2,14),(.f1,13),(.f0,12),(.t0,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),
  (.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,16),(.f2,15),(.t1,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),
  (.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.fR,16),(.fR,15),(.fR,14),(.fR,13),
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e218 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[1,0],[true,false]⟩, ⟨[true,false,false,false,false],[1,0],[true]⟩,
  72420571945158838838067885317, [
  (.fR,9)]⟩

private def e219 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[1,0],[true,true,true]⟩, ⟨[false,false,false,true,false],[2,1],[false,false,false,true]⟩,
  27960120319156735292471341548, [
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7)]⟩

private def e220 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[1,0],[false,true,true,true]⟩, ⟨[true,false,true,true,false],[2,1],[false,true,true,false]⟩,
  17386183821252671429173318258, [
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.f0,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.fR,13),(.tR,12),(.f2,11),
  (.t1,10),(.t2,9),(.t2,8),(.f2,7),(.fR,12)]⟩

private def chunk11 : List PadEdge := [
  e201,e202,e203,e204,e205,e206,e207,e208,e209,e210,e211,e212,e213,e214,e215,e216,e217,e218,e219,e220]

private theorem valid_chunk11 : chunk11.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk11 : chunk11.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk11 : chunk11.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e221 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[1,0],[true,false,true,true]⟩, ⟨[false,false,false,true,false],[2,0],[true,true,false,true]⟩,
  50205232546034178522293254042, [
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),
  (.f1,7),(.fR,12)]⟩

private def e222 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[1,1],[false]⟩, ⟨[true,false,false,false,false],[1,1],[]⟩,
  22639291510984064082732089540, [
  (.fR,8)]⟩

private def e223 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[1,1],[true,true]⟩, ⟨[true,false,true,true,true],[2,0],[false,true,false]⟩,
  29704119745010343438562445090, [
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),
  (.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),
  (.f1,4),(.t0,3),(.t1,2),(.t2,1),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e224 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[1,1],[true,false,false,true]⟩, ⟨[false,false,false,true,false],[2,1],[true,true,false,true]⟩,
  6528959861495330583833957262, [
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7)]⟩

private def e225 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[2,0],[true]⟩, ⟨[false,false,true,false,false],[1,0],[true,false]⟩,
  15417553025273691362936185618, [
  (.l2,0),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e226 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[2,0],[true,true,true]⟩, ⟨[false,false,true,false,false],[1,0],[true,false,true,true]⟩,
  7632622070631114147680910740, [
  (.l2,0),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e227 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[2,0],[false,false,false,true]⟩, ⟨[false,false,true,false,false],[1,0],[false,false,false,true]⟩,
  5690111265852885111621750040, [
  (.l2,0),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.f0,7),(.fR,12)]⟩

private def e228 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[2,0],[false,true,false,false]⟩, ⟨[true,false,false,false,false],[2,0],[false,true,false]⟩,
  5312565170690100327887683454, [
  (.fR,11)]⟩

private def e229 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[2,0],[false,true,true,true]⟩, ⟨[false,false,true,true,true],[2,0],[true,false,true,true]⟩,
  7054039116912206832438405134, [
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),
  (.f1,12),(.f0,11),(.t0,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),
  (.f2,2),(.t1,1),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e230 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[2,1],[false]⟩, ⟨[true,false,false,false,false],[2,1],[]⟩,
  9307928269577552323688714782, [
  (.fR,8)]⟩

private def e231 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[2,1],[true,true]⟩, ⟨[false,false,true,false,false],[1,1],[false,true,true]⟩,
  30378054725373904825821826648, [
  (.l2,0),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.tR,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e232 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[2,1],[false,true,true]⟩, ⟨[false,false,true,false,false],[1,1],[false,false,false,true]⟩,
  14346403069657838176832239086, [
  (.l2,0),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7)]⟩

private def e233 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[2,1],[false,false,true,true]⟩, ⟨[false,false,true,true,true],[2,1],[false,true,true,true]⟩,
  11315990188128347084907079456, [
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,14),(.fR,13),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.fR,12),
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e234 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[2,1],[false,true,true,true]⟩, ⟨[false,false,true,true,true],[2,1],[true,true,false]⟩,
  25447176761444428910660053376, [
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),
  (.t1,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,14),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),
  (.f2,2),(.t1,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e235 : PadEdge :=
  ⟨⟨[true,false,false,false,false],[2,1],[true,false,false,true]⟩, ⟨[false,false,true,false,false],[1,1],[false,false,true,true]⟩,
  3872274747073192241274564980, [
  (.l2,0),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),
  (.f2,7),(.fR,12)]⟩

private def e236 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,0],[true,false]⟩, ⟨[true,false,false,false,true],[1,0],[true]⟩,
  43524091131238515630024737924, [
  (.fR,9)]⟩

private def e237 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,0],[false,true,false]⟩, ⟨[true,false,false,false,true],[1,0],[false,true]⟩,
  15385417834356104021514651981, [
  (.fR,10)]⟩

private def e238 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,0],[true,false,true]⟩, ⟨[false,false,false,true,true],[2,1],[false,true]⟩,
  2196131662019900644755640574, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7)]⟩

private def e239 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,0],[false,false,true,false]⟩, ⟨[true,false,false,false,true],[1,0],[false,false,true]⟩,
  23405090079488644379733061453, [
  (.fR,11)]⟩

private def e240 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,0],[true,false,true,true]⟩, ⟨[false,false,false,true,true],[2,1],[false,false,true,true]⟩,
  4816262967726916194823325264, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),
  (.f2,7),(.fR,12)]⟩

private def chunk12 : List PadEdge := [
  e221,e222,e223,e224,e225,e226,e227,e228,e229,e230,e231,e232,e233,e234,e235,e236,e237,e238,e239,e240]

private theorem valid_chunk12 : chunk12.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk12 : chunk12.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk12 : chunk12.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e241 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,1],[false,true]⟩, ⟨[true,true,false,false,false],[2,1],[false]⟩,
  14396052598666298176511670914, [
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),
  (.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.t1,3),(.t2,2),(.t2,1),(.tR,8),(.f2,7)]⟩

private def e242 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,1],[true,true]⟩, ⟨[true,true,false,false,false],[2,1],[false,true]⟩,
  22453655731104560173717164190, [
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),
  (.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.t2,2),(.t2,1),(.tR,9),(.t2,8),(.f2,7)]⟩

private def e243 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,1],[false,true,true]⟩, ⟨[true,true,false,false,false],[2,1],[false]⟩,
  18238128007090809797059631510, [
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),
  (.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12),(.fR,11),(.fR,10),(.fR,9),(.tR,8),
  (.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.tR,8),(.f2,7)]⟩

private def e244 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,1],[true,false,true]⟩, ⟨[true,true,false,false,false],[2,1],[false,true]⟩,
  22855075920172558538347729368, [
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),
  (.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),
  (.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.t2,2),(.t2,1),(.tR,9),(.t2,8),(.f2,7)]⟩

private def e245 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,1],[false,false,false,true]⟩, ⟨[false,false,false,true,true],[2,1],[true,false,true,false]⟩,
  13430319728825097947664513232, [
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.t0,7)]⟩

private def e246 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,1],[false,false,true,true]⟩, ⟨[false,false,false,true,true],[2,1],[true,true,false,false]⟩,
  15313553471218443181763886952, [
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),
  (.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),
  (.t0,7),(.fR,12)]⟩

private def e247 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,1],[false,true,true,true]⟩, ⟨[true,true,false,false,false],[2,0],[false,true,true,true]⟩,
  7054039116912206832438405134, [
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.f0,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.fR,13),(.tR,12),(.f2,11),
  (.f1,10),(.t0,9),(.f1,8),(.f0,7),(.fR,12)]⟩

private def e248 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,1],[true,false,true,false]⟩, ⟨[true,false,false,false,true],[1,1],[true,false,true]⟩,
  19143047227707230321249146270, [
  (.fR,11)]⟩

private def e249 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[1,1],[true,true,true,true]⟩, ⟨[true,true,false,false,false],[2,1],[false,false,false,true]⟩,
  3327651462173598758253969402, [
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),
  (.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.f2,9),(.t1,8),(.f2,7),(.fR,13),(.fR,12)]⟩

private def e250 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[2,0],[true]⟩, ⟨[true,false,true,false,true],[1,1],[true,true,false]⟩,
  29039057094079081555719217994, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),
  (.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e251 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[2,0],[true,false,true]⟩, ⟨[true,false,true,false,true],[1,1],[true,true,false]⟩,
  45173963642848336655151601504, [
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),
  (.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e252 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[2,1],[false,true]⟩, ⟨[false,false,true,false,true],[1,0],[false,true,false]⟩,
  14295733094285219108490230704, [
  (.l2,0),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e253 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[2,1],[false,true,false]⟩, ⟨[true,false,false,false,true],[2,1],[false,true]⟩,
  3266451159701262647521848060, [
  (.fR,10)]⟩

private def e254 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[2,1],[true,true,false]⟩, ⟨[true,false,false,false,true],[2,1],[true,true]⟩,
  24030813161241407945227702472, [
  (.fR,10)]⟩

private def e255 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[2,1],[false,false,false,true]⟩, ⟨[false,false,true,false,true],[1,0],[false,false,false,true]⟩,
  1077249365515212768585961132, [
  (.l2,0),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.f0,7),(.fR,12)]⟩

private def e256 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[2,1],[false,false,true,true]⟩, ⟨[false,true,false,false,false],[2,1],[false,true,true]⟩,
  3110642569467861954850481062, [
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.f0,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,14),(.fR,13),
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.fR,11),(.tR,10),
  (.t2,9),(.t2,8),(.f2,7)]⟩

private def e257 : PadEdge :=
  ⟨⟨[true,false,false,false,true],[2,1],[false,true,false,false]⟩, ⟨[true,false,false,false,true],[2,1],[false,true,false]⟩,
  6747068908557106136443645760, [
  (.fR,11)]⟩

private def e258 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[1,0],[true]⟩, ⟨[false,true,false,true,true],[1,1],[false]⟩,
  43780093053820287928369128520, [
  (.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,10),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),
  (.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.tR,8),(.f2,7)]⟩

private def e259 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[1,0],[false,true,false]⟩, ⟨[true,false,false,true,false],[1,0],[false,true]⟩,
  75157566037320012196206212367, [
  (.fR,10)]⟩

private def e260 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[1,0],[true,false,true]⟩, ⟨[false,true,false,true,true],[1,1],[false]⟩,
  2009543063035126338304864700, [
  (.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),
  (.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),(.fR,11),(.fR,10),(.fR,9),(.tR,8),
  (.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),
  (.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.tR,8),
  (.f2,7)]⟩

private def chunk13 : List PadEdge := [
  e241,e242,e243,e244,e245,e246,e247,e248,e249,e250,e251,e252,e253,e254,e255,e256,e257,e258,e259,e260]

private theorem valid_chunk13 : chunk13.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk13 : chunk13.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk13 : chunk13.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e261 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[1,0],[true,false,true,true]⟩, ⟨[false,false,true,false,false],[2,1],[true,false,false,true]⟩,
  35838434655284968319073816806, [
  (.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.t0,7),(.fR,12)]⟩

private def e262 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[1,1],[false,true,true]⟩, ⟨[true,true,false,false,true],[2,1],[false,true,false,false]⟩,
  1228469248900317845132368486, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),
  (.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7)]⟩

private def e263 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[1,1],[true,false,false,true]⟩, ⟨[true,true,false,false,true],[2,1],[false,true,true,true]⟩,
  33472708983022818104339284376, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),
  (.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.fR,12),(.tR,11),(.t2,10),(.t2,9),
  (.t2,8),(.f2,7)]⟩

private def e264 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[1,1],[true,true,false,true]⟩, ⟨[true,true,false,false,true],[2,1],[true,true,false,true]⟩,
  4763600119143598226069230396, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),
  (.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e265 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[2,0],[true,true,true]⟩, ⟨[true,false,true,true,false],[1,1],[false,true,true,false]⟩,
  12021545913832452403877581958, [
  (.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),
  (.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),
  (.f2,7),(.fR,12)]⟩

private def e266 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[2,0],[true,false,true,true]⟩, ⟨[true,false,true,true,false],[1,1],[false,false,true,true]⟩,
  19185828218291635423038451932, [
  (.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.fR,13),(.tR,12),(.f2,11),
  (.f1,10),(.t0,9),(.t1,8),(.f2,7),(.fR,12)]⟩

private def e267 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[2,0],[true,true,false,true]⟩, ⟨[true,false,true,true,false],[1,1],[false,true,true]⟩,
  41888966639290203071081897556, [
  (.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.fR,11),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7)]⟩

private def e268 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[2,0],[true,true,true,false]⟩, ⟨[true,false,false,true,false],[2,0],[true,true,true]⟩,
  839726433563454577204028014, [
  (.fR,11)]⟩

private def e269 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[2,1],[false,true,true]⟩, ⟨[true,false,true,true,false],[1,1],[true,true,false,true]⟩,
  9382341551540145600187015596, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7)]⟩

private def e270 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[2,1],[true,false,true]⟩, ⟨[false,true,false,false,true],[2,1],[true,true,false]⟩,
  13430319728825097947664513232, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e271 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[2,1],[true,true,false]⟩, ⟨[true,false,false,true,false],[2,1],[true,true]⟩,
  23141412678727011215751507660, [
  (.fR,10)]⟩

private def e272 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[2,1],[true,false,false,true]⟩, ⟨[true,false,true,true,false],[1,1],[true,true,true,true]⟩,
  18167968387709136335692219528, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),
  (.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.t2,11),
  (.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.tR,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.t0,7),(.fR,12)]⟩

private def e273 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[2,1],[true,false,true,false]⟩, ⟨[true,false,false,true,false],[2,1],[true,false,true]⟩,
  13430319728825097947664513232, [
  (.fR,11)]⟩

private def e274 : PadEdge :=
  ⟨⟨[true,false,false,true,false],[2,1],[true,true,true,true]⟩, ⟨[false,true,true,true,true],[1,0],[false,true,false,true]⟩,
  4134665699507181219887773308, [
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),
  (.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.t2,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.t2,13),
  (.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,14),(.t2,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),
  (.t0,2),(.t1,1),(.l2,0),(.tR,15),(.t2,14),(.t2,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),
  (.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,15),(.t2,14),(.f2,13),(.f1,12),(.f0,11),
  (.t0,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,16),(.f2,15),
  (.t1,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),
  (.t2,2),(.f2,1),(.fR,16),(.fR,15),(.fR,14),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e275 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[1,0],[false,false,true,false]⟩, ⟨[true,false,false,true,true],[1,0],[false,false,true]⟩,
  10269135305987148063149444322, [
  (.fR,11)]⟩

private def e276 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[1,0],[true,false,true,true]⟩, ⟨[false,false,true,false,true],[2,1],[true,true,true,true]⟩,
  19040808481075444374363565698, [
  (.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),
  (.t0,7),(.fR,12)]⟩

private def e277 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[1,0],[true,true,false,true]⟩, ⟨[true,true,false,true,false],[2,1],[false,true,true]⟩,
  55421035809387841395598087770, [
  (.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),
  (.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e278 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[1,1],[false,true,true]⟩, ⟨[false,true,true,false,false],[1,0],[false,false,true,false]⟩,
  1902426919697170770430592022, [
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),
  (.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),
  (.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),
  (.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7)]⟩

private def e279 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[1,1],[false,false,false,true]⟩, ⟨[true,true,false,true,false],[2,1],[true,false,true,false]⟩,
  13430319728825097947664513232, [
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),
  (.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.t0,7)]⟩

private def e280 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[2,0],[true]⟩, ⟨[false,false,true,true,false],[1,1],[false,true]⟩,
  27452807203585779713097902806, [
  (.l2,0),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,9),(.t2,8),(.f2,7)]⟩

private def chunk14 : List PadEdge := [
  e261,e262,e263,e264,e265,e266,e267,e268,e269,e270,e271,e272,e273,e274,e275,e276,e277,e278,e279,e280]

private theorem valid_chunk14 : chunk14.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk14 : chunk14.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk14 : chunk14.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e281 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[2,0],[false,false,true]⟩, ⟨[false,false,true,true,false],[1,0],[true,true,true,false]⟩,
  12567002942373175830634199564, [
  (.l2,0),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e282 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[2,0],[true,true,true]⟩, ⟨[false,false,true,true,false],[1,1],[false,true,true,true]⟩,
  1435781052551833934078940552, [
  (.l2,0),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e283 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[2,0],[false,false,true,false]⟩, ⟨[true,false,false,true,true],[2,0],[false,false,true]⟩,
  18885349455158196934312042422, [
  (.fR,11)]⟩

private def e284 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[2,1],[false]⟩, ⟨[true,false,false,true,true],[2,1],[]⟩,
  799876613778294523827338508, [
  (.fR,8)]⟩

private def e285 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[2,1],[false,true]⟩, ⟨[false,false,true,true,false],[1,1],[true,true,false]⟩,
  18266999386671991365760155868, [
  (.l2,0),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e286 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[2,1],[true,true]⟩, ⟨[true,false,true,true,true],[1,1],[true,true,false]⟩,
  48971267564324616962435016554, [
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e287 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[2,1],[false,true,true]⟩, ⟨[false,false,true,true,false],[1,1],[true,true,false,true]⟩,
  8323771548595468193388225952, [
  (.l2,0),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e288 : PadEdge :=
  ⟨⟨[true,false,false,true,true],[2,1],[false,false,false,true]⟩, ⟨[false,false,true,true,false],[1,1],[true,false,false,true]⟩,
  5311128538754897153942915504, [
  (.l2,0),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.t0,7),(.fR,12)]⟩

private def e289 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[1,0],[true]⟩, ⟨[true,true,true,true,false],[1,1],[true,true,false]⟩,
  37230576230444225903820460148, [
  (.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),
  (.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),
  (.l2,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),
  (.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e290 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[1,0],[false,true,false]⟩, ⟨[true,false,true,false,false],[1,0],[false,true]⟩,
  28215635078633498465404186055, [
  (.fR,10)]⟩

private def e291 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[1,0],[true,false,true]⟩, ⟨[true,true,true,true,false],[1,1],[true,true,false]⟩,
  61653063281777951882194101424, [
  (.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),
  (.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),
  (.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),
  (.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.tR,10),(.f2,9),
  (.f1,8),(.t0,7)]⟩

private def e292 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[1,0],[false,true,true,true]⟩, ⟨[true,true,false,true,true],[2,1],[true,false,false,true]⟩,
  4726300400430010675154927374, [
  (.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.f0,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.fR,13),(.tR,12),(.f2,11),
  (.f1,10),(.f0,9),(.f0,8),(.t0,7),(.fR,12)]⟩

private def e293 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[1,1],[]⟩, ⟨[false,false,false,false,false],[1,0],[true,false,true]⟩,
  7305176994800460906286751192, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.t2,5),
  (.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),
  (.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),
  (.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,9),
  (.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),
  (.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),
  (.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e294 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[1,1],[false,true,true]⟩, ⟨[false,false,true,true,true],[2,0],[false,false,true,false]⟩,
  59223198161146046696021011760, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7)]⟩

private def e295 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[1,1],[false,false,true,true]⟩, ⟨[true,true,true,true,false],[1,1],[true,false,false,true]⟩,
  11538570636337676372948364890, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),
  (.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),(.t2,11),
  (.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),
  (.f1,11),(.t0,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.fR,12)]⟩

private def e296 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[2,0],[false,false,true]⟩, ⟨[false,false,true,true,true],[1,0],[false,false,true,false]⟩,
  10630829570675601176745585720, [
  (.l2,0),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7)]⟩

private def e297 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[2,0],[false,true,false]⟩, ⟨[true,false,true,false,false],[2,0],[false,true]⟩,
  12617742165490561234174434646, [
  (.fR,10)]⟩

private def e298 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[2,0],[false,true,true,true]⟩, ⟨[false,true,false,true,true],[2,0],[false,false,false,true]⟩,
  6787745856003366112448719448, [
  (.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.f1,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.t1,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),
  (.f1,12),(.f0,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),
  (.t0,2),(.t1,1),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.fR,12)]⟩

private def e299 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[2,1],[false,true,true]⟩, ⟨[false,false,true,true,true],[1,1],[false,false,false,true]⟩,
  13917203479892220287991552186, [
  (.l2,0),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7)]⟩

private def e300 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[2,1],[false,false,false,true]⟩, ⟨[false,false,true,true,true],[1,0],[true,true,false,true]⟩,
  42535674669508358891117400468, [
  (.l2,0),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),
  (.f1,7),(.fR,12)]⟩

private def chunk15 : List PadEdge := [
  e281,e282,e283,e284,e285,e286,e287,e288,e289,e290,e291,e292,e293,e294,e295,e296,e297,e298,e299,e300]

private theorem valid_chunk15 : chunk15.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk15 : chunk15.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk15 : chunk15.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e301 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[2,1],[false,false,true,true]⟩, ⟨[true,true,false,false,false],[1,0],[true,false,true,true]⟩,
  13113680442176490243537453012, [
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e302 : PadEdge :=
  ⟨⟨[true,false,true,false,false],[2,1],[false,true,true,false]⟩, ⟨[true,false,true,false,false],[2,1],[false,true,true]⟩,
  6394891087898197760954697934, [
  (.fR,11)]⟩

private def e303 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[1,0],[true]⟩, ⟨[true,true,true,true,true],[1,1],[false,true,true,false]⟩,
  13109693128501807526161217130, [
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),
  (.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),
  (.t2,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.fR,12)]⟩

private def e304 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[1,0],[false,true]⟩, ⟨[true,true,true,true,true],[1,1],[false,true,true]⟩,
  41070107754850347005714421412, [
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),
  (.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),
  (.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.fR,11),(.tR,10),
  (.t2,9),(.t2,8),(.f2,7)]⟩

private def e305 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[1,0],[true,false,true]⟩, ⟨[true,true,true,true,true],[1,1],[false,true,true,false]⟩,
  26661330478031798778141290448, [
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),
  (.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),
  (.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),
  (.f1,4),(.t0,3),(.f1,2),(.t0,1),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.fR,12)]⟩

private def e306 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[1,1],[false,true]⟩, ⟨[false,true,false,false,false],[2,0],[true,false]⟩,
  21741344510109988073892776906, [
  (.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.fR,10),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e307 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[1,1],[false,false,false,true]⟩, ⟨[false,true,false,false,false],[2,0],[false,false,true,false]⟩,
  49238458009291893478914512468, [
  (.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.f0,7)]⟩

private def e308 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[1,1],[true,false,false,true]⟩, ⟨[false,true,false,false,false],[2,0],[true,false,true,true]⟩,
  3233218217525536658063530124, [
  (.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7)]⟩

private def e309 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[2,0],[false,true]⟩, ⟨[false,true,true,false,false],[2,0],[false,true,false]⟩,
  11512356822590878119937717888, [
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),
  (.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),
  (.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),
  (.t0,2),(.t1,1),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e310 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[2,0],[true,false]⟩, ⟨[true,false,true,false,true],[2,0],[true]⟩,
  114761616343318537801405365718, [
  (.fR,9)]⟩

private def e311 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[2,0],[false,true,false]⟩, ⟨[true,false,true,false,true],[2,0],[false,true]⟩,
  17526207822341366609961123669, [
  (.fR,10)]⟩

private def e312 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[2,0],[true,false,false]⟩, ⟨[true,false,true,false,true],[2,0],[true,false]⟩,
  4688431131420253381603942840, [
  (.fR,10)]⟩

private def e313 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[2,0],[false,true,false,true]⟩, ⟨[false,true,true,false,false],[2,0],[false,true,false]⟩,
  13286850632301176103818692630, [
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.fR,11),
  (.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),
  (.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e314 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[2,0],[true,false,false,false]⟩, ⟨[true,false,true,false,true],[2,0],[true,false,false]⟩,
  4688431131420253381603942840, [
  (.fR,11)]⟩

private def e315 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[2,0],[true,false,true,true]⟩, ⟨[false,false,false,false,true],[1,0],[false,false,true,false]⟩,
  34698767772306042175993334266, [
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.l2,0),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.t0,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,14),(.tR,13),
  (.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),
  (.l2,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),
  (.f2,3),(.t1,2),(.f2,1),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.fR,13),(.fR,12)]⟩

private def e316 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[2,1],[false,true]⟩, ⟨[false,true,false,false,false],[1,0],[false,true,false]⟩,
  17271497103298049629243776452, [
  (.l2,0),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e317 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[2,1],[false,true,true]⟩, ⟨[false,true,false,false,false],[1,0],[false,true,false,true]⟩,
  4134665699507181219887773308, [
  (.l2,0),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e318 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[2,1],[false,false,false,true]⟩, ⟨[false,true,false,false,false],[1,0],[false,false,false,true]⟩,
  4776037525631371424274643490, [
  (.l2,0),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.f0,7),(.fR,12)]⟩

private def e319 : PadEdge :=
  ⟨⟨[true,false,true,false,true],[2,1],[false,true,true,true]⟩, ⟨[false,true,true,false,false],[2,0],[true,true,true,false]⟩,
  52079335139338897164797677422, [
  (.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),
  (.f1,12),(.f0,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),
  (.t0,2),(.t1,1),(.fR,13),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e320 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,0],[false,true]⟩, ⟨[true,true,true,true,false],[2,0],[false,true,false]⟩,
  40477121479346697757760046732, [
  (.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),
  (.t2,3),(.t2,2),(.t2,1),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def chunk16 : List PadEdge := [
  e301,e302,e303,e304,e305,e306,e307,e308,e309,e310,e311,e312,e313,e314,e315,e316,e317,e318,e319,e320]

private theorem valid_chunk16 : chunk16.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk16 : chunk16.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk16 : chunk16.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e321 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,0],[false,false,false,true]⟩, ⟨[false,true,true,true,false],[1,1],[false,true,true]⟩,
  6380949795877259794760284822, [
  (.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),
  (.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12),(.tR,11),(.t2,10),
  (.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),
  (.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.fR,12),(.fR,11),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7)]⟩

private def e322 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,0],[false,true,false,false]⟩, ⟨[true,false,true,true,false],[1,0],[false,true,false]⟩,
  19185828218291635423038451932, [
  (.fR,11)]⟩

private def e323 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,0],[true,true,true,false]⟩, ⟨[true,false,true,true,false],[1,0],[true,true,true]⟩,
  15872680940176864565225741294, [
  (.fR,11)]⟩

private def e324 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,1],[]⟩, ⟨[false,true,false,false,true],[2,1],[false]⟩,
  33376567333563991846481664858, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.t1,1),(.tR,8),(.f2,7)]⟩

private def e325 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,1],[true,true]⟩, ⟨[false,true,false,false,true],[2,1],[false,true,true]⟩,
  36005089067741962530845700060, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),
  (.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.tR,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e326 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,1],[false,true,true]⟩, ⟨[false,true,false,false,true],[2,0],[true,true,true,false]⟩,
  476071332029529279267935348, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e327 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,1],[true,true,false]⟩, ⟨[true,false,true,true,false],[1,1],[true,true]⟩,
  73890066813466119792125179892, [
  (.fR,10)]⟩

private def e328 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,1],[false,true,true,false]⟩, ⟨[true,false,true,true,false],[1,1],[false,true,true]⟩,
  12021545913832452403877581958, [
  (.fR,11)]⟩

private def e329 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,1],[false,true,true,true]⟩, ⟨[true,true,true,true,false],[2,1],[false,true,true,true]⟩,
  3874681145149563885719000198, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e330 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,1],[true,false,true,false]⟩, ⟨[true,false,true,true,false],[1,1],[true,false,true]⟩,
  3712028692465328217098583098, [
  (.fR,11)]⟩

private def e331 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,1],[true,true,false,true]⟩, ⟨[false,true,false,false,true],[2,1],[false,true,true]⟩,
  8746273444469388955870646578, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),
  (.f2,7)]⟩

private def e332 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[1,1],[true,true,true,true]⟩, ⟨[true,false,true,false,true],[2,0],[false,false,false,true]⟩,
  18167968387709136335692219528, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),
  (.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.t2,11),
  (.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,14),(.t2,13),
  (.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,15),(.t2,14),(.f2,13),(.f1,12),(.f0,11),(.f0,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,15),(.f2,14),(.t1,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),
  (.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,16),(.fR,15),(.fR,14),(.tR,13),
  (.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.fR,12)]⟩

private def e333 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[2,0],[false,true]⟩, ⟨[false,true,false,false,false],[1,1],[true,true,false]⟩,
  45069178971002399733397356676, [
  (.l2,0),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e334 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[2,0],[true,true,true]⟩, ⟨[false,true,true,false,true],[2,0],[true,false]⟩,
  64733826502608062319942048524, [
  (.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),
  (.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,13),(.fR,12),(.fR,11),
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e335 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[2,0],[false,true,true,true]⟩, ⟨[false,false,true,false,false],[2,0],[true,false,true,true]⟩,
  21729789196263524598620453730, [
  (.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),
  (.f1,12),(.t0,11),(.t1,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),
  (.t0,2),(.t1,1),(.l2,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),
  (.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,15),(.fR,14),(.fR,13),(.fR,12),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),
  (.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e336 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[2,0],[true,true,true,false]⟩, ⟨[true,false,true,true,false],[2,0],[true,true,true]⟩,
  68077536327381353014815522731, [
  (.fR,11)]⟩

private def e337 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[2,1],[true,false,true]⟩, ⟨[true,true,false,true,false],[1,0],[false,true,false]⟩,
  13430319728825097947664513232, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),
  (.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e338 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[2,1],[false,true,true,false]⟩, ⟨[true,false,true,true,false],[2,1],[false,true,true]⟩,
  17386183821252671429173318258, [
  (.fR,11)]⟩

private def e339 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[2,1],[true,false,false,true]⟩, ⟨[true,true,false,true,false],[1,0],[false,false,false,true]⟩,
  34588035963062745773025565356, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),
  (.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.t2,11),
  (.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.tR,12),(.f2,11),(.f1,10),
  (.f0,9),(.f0,8),(.f0,7),(.fR,12)]⟩

private def e340 : PadEdge :=
  ⟨⟨[true,false,true,true,false],[2,1],[true,true,true,true]⟩, ⟨[false,false,false,true,false],[1,0],[false,false,true,false]⟩,
  20335725513104054561999819080, [
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.t2,11),
  (.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,14),(.t2,13),
  (.t2,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,14),(.t2,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),
  (.t0,2),(.t1,1),(.l2,0),(.tR,15),(.t2,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),
  (.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,15),(.f2,14),(.t1,13),(.f2,12),(.t1,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.fR,15),(.fR,14),(.fR,13),(.fR,12)]⟩

private def chunk17 : List PadEdge := [
  e321,e322,e323,e324,e325,e326,e327,e328,e329,e330,e331,e332,e333,e334,e335,e336,e337,e338,e339,e340]

private theorem valid_chunk17 : chunk17.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk17 : chunk17.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk17 : chunk17.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e341 : PadEdge :=
  ⟨⟨[true,false,true,true,true],[1,0],[false,false,true]⟩, ⟨[true,true,true,true,true],[2,0],[true,false,true,true]⟩,
  48248735677800167525435768880, [
  (.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e342 : PadEdge :=
  ⟨⟨[true,false,true,true,true],[1,0],[false,true,false]⟩, ⟨[true,false,true,true,true],[1,0],[false,true]⟩,
  31965843785255384625449228377, [
  (.fR,10)]⟩

private def e343 : PadEdge :=
  ⟨⟨[true,false,true,true,true],[1,0],[true,true,true]⟩, ⟨[false,true,false,true,false],[2,0],[true,false,true,true]⟩,
  20367494589588514938068292984, [
  (.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e344 : PadEdge :=
  ⟨⟨[true,false,true,true,true],[1,1],[true,true]⟩, ⟨[false,true,false,true,false],[2,1],[true,true,false]⟩,
  45308731651277118712064893558, [
  (.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),
  (.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e345 : PadEdge :=
  ⟨⟨[true,false,true,true,true],[1,1],[false,true,true]⟩, ⟨[false,true,false,true,false],[2,1],[false,true,false,false]⟩,
  3662535913047498250370122996, [
  (.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7)]⟩

private def e346 : PadEdge :=
  ⟨⟨[true,false,true,true,true],[2,0],[true]⟩, ⟨[false,true,false,false,true],[1,1],[false,true]⟩,
  44278263315031980472818466832, [
  (.l2,0),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.tR,9),(.t2,8),(.f2,7)]⟩

private def e347 : PadEdge :=
  ⟨⟨[true,false,true,true,true],[2,0],[true,false,false]⟩, ⟨[true,false,true,true,true],[2,0],[true,false]⟩,
  14574143570021637034256021742, [
  (.fR,10)]⟩

private def e348 : PadEdge :=
  ⟨⟨[true,false,true,true,true],[2,0],[true,false,false,false]⟩, ⟨[true,false,true,true,true],[2,0],[true,false,false]⟩,
  14574143570021637034256021742, [
  (.fR,11)]⟩

private def e349 : PadEdge :=
  ⟨⟨[true,false,true,true,true],[2,0],[true,true,true,false]⟩, ⟨[true,false,true,true,true],[2,0],[true,true,true]⟩,
  20948517662561218990276936686, [
  (.fR,11)]⟩

private def e350 : PadEdge :=
  ⟨⟨[true,false,true,true,true],[2,1],[true,true,false,true]⟩, ⟨[false,true,true,true,false],[2,1],[false,false,false,true]⟩,
  14071192320784037164758850846, [
  (.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),
  (.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7)]⟩

private def e351 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[1,0],[false,true]⟩, ⟨[false,true,false,true,true],[2,0],[true,false]⟩,
  22319162226143996992579479082, [
  (.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),
  (.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.fR,10),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e352 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[1,0],[true,true,true]⟩, ⟨[false,true,false,true,true],[2,1],[false,false,false,true]⟩,
  12754368988136450783280066290, [
  (.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7)]⟩

private def e353 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[1,0],[false,false,false,true]⟩, ⟨[false,true,false,true,true],[2,0],[false,false,true,false]⟩,
  10852559626975094621343819880, [
  (.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.f0,7)]⟩

private def e354 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[1,0],[false,true,true,true]⟩, ⟨[true,false,false,false,false],[1,1],[false,true,true]⟩,
  2935518414425940625002768780, [
  (.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,14),(.f2,13),(.f1,12),
  (.f0,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),
  (.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),
  (.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e355 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[1,0],[true,false,true,true]⟩, ⟨[false,true,false,true,true],[2,0],[true,true,false,true]⟩,
  17418575426678967289194305168, [
  (.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),
  (.f1,7),(.fR,12)]⟩

private def e356 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[1,0],[true,true,true,false]⟩, ⟨[true,true,false,false,false],[1,0],[true,true,true]⟩,
  52962793566103447276827534222, [
  (.fR,11)]⟩

private def e357 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[1,1],[true,true]⟩, ⟨[false,false,false,true,true],[2,0],[false,true,false]⟩,
  1992611824110360578399067738, [
  (.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),
  (.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e358 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[1,1],[false,false,false,true]⟩, ⟨[false,true,false,true,true],[2,1],[false,true,false,false]⟩,
  15636620348247187926691067546, [
  (.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),
  (.f2,7)]⟩

private def e359 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[1,1],[true,false,true,false]⟩, ⟨[true,true,false,false,false],[1,1],[true,false,true]⟩,
  3712028692465328217098583098, [
  (.fR,11)]⟩

private def e360 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[2,0],[true,true,true]⟩, ⟨[false,true,false,true,false],[1,0],[true,false,true,true]⟩,
  7054039116912206832438405134, [
  (.l2,0),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def chunk18 : List PadEdge := [
  e341,e342,e343,e344,e345,e346,e347,e348,e349,e350,e351,e352,e353,e354,e355,e356,e357,e358,e359,e360]

private theorem valid_chunk18 : chunk18.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk18 : chunk18.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk18 : chunk18.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e361 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[2,1],[]⟩, ⟨[false,true,false,true,false],[1,1],[false]⟩,
  19415733152933399171204768072, [
  (.l2,0),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.tR,8),(.f2,7)]⟩

private def e362 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[2,1],[true,true]⟩, ⟨[false,true,false,true,false],[1,1],[false,true,true]⟩,
  124641472869514058475532547948, [
  (.l2,0),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.tR,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e363 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[2,1],[true,true,false]⟩, ⟨[true,true,false,false,false],[2,1],[true,true]⟩,
  156818569319244161102810181018, [
  (.fR,10)]⟩

private def e364 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[2,1],[false,false,false,true]⟩, ⟨[false,true,false,true,false],[1,0],[true,true,false,true]⟩,
  29685949212019639414974192818, [
  (.l2,0),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),
  (.f1,7),(.fR,12)]⟩

private def e365 : PadEdge :=
  ⟨⟨[true,true,false,false,false],[2,1],[true,true,false,true]⟩, ⟨[false,true,false,true,false],[1,1],[false,true,true,false]⟩,
  15043876142112519948795588752, [
  (.l2,0),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),
  (.f2,7),(.fR,12)]⟩

private def e366 : PadEdge :=
  ⟨⟨[true,true,false,false,true],[1,0],[true,false,false]⟩, ⟨[true,true,false,false,true],[1,0],[true,false]⟩,
  2806719904691789856518460564, [
  (.fR,10)]⟩

private def e367 : PadEdge :=
  ⟨⟨[true,true,false,false,true],[1,0],[false,true,true,true]⟩, ⟨[false,false,false,false,true],[1,0],[true,false,true,true]⟩,
  2742214210364611569965922934, [
  (.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.tR,13),(.f2,12),(.t1,11),(.t2,10),
  (.t2,9),(.f2,8),(.f1,7),(.fR,13),(.fR,12)]⟩

private def e368 : PadEdge :=
  ⟨⟨[true,true,false,false,true],[1,0],[true,false,true,true]⟩, ⟨[false,true,true,false,false],[2,1],[false,false,true,true]⟩,
  23439986118071990703440270316, [
  (.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),
  (.f2,7),(.fR,12)]⟩

private def e369 : PadEdge :=
  ⟨⟨[true,true,false,false,true],[1,1],[false,true,false,false]⟩, ⟨[true,true,false,false,true],[1,1],[false,true,false]⟩,
  6109392309644624764958449496, [
  (.fR,11)]⟩

private def e370 : PadEdge :=
  ⟨⟨[true,true,false,false,true],[1,1],[false,true,true,true]⟩, ⟨[true,true,false,false,false],[2,1],[false,true,true,true]⟩,
  12150462832992655566747780316, [
  (.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,14),(.f2,13),(.f1,12),
  (.f0,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),
  (.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.t1,3),(.t2,2),(.t2,1),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e371 : PadEdge :=
  ⟨⟨[true,true,false,false,true],[2,0],[false,false,false,true]⟩, ⟨[true,true,true,false,false],[1,0],[true,false]⟩,
  5673544615768582669086600866, [
  (.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),
  (.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.f2,11),
  (.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.fR,12),(.fR,11),(.fR,10),
  (.tR,9),(.f2,8),(.f1,7)]⟩

private def e372 : PadEdge :=
  ⟨⟨[true,true,false,false,true],[2,0],[false,false,true,false]⟩, ⟨[true,true,false,false,true],[2,0],[false,false,true]⟩,
  7287667327338341015442990440, [
  (.fR,11)]⟩

private def e373 : PadEdge :=
  ⟨⟨[true,true,false,false,true],[2,0],[false,true,true,true]⟩, ⟨[true,true,true,false,false],[1,0],[true,false,true,true]⟩,
  35571574169179097543507578312, [
  (.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.fR,13),(.fR,12)]⟩

private def e374 : PadEdge :=
  ⟨⟨[true,true,false,false,true],[2,0],[true,true,true,false]⟩, ⟨[true,true,false,false,true],[2,0],[true,true,true]⟩,
  73277690387183459487830873297, [
  (.fR,11)]⟩

private def e375 : PadEdge :=
  ⟨⟨[true,true,false,false,true],[2,1],[false,true,false]⟩, ⟨[true,true,false,false,true],[2,1],[false,true]⟩,
  7143153661903341739291920696, [
  (.fR,10)]⟩

private def e376 : PadEdge :=
  ⟨⟨[true,true,false,false,true],[2,1],[false,false,true,true]⟩, ⟨[true,true,true,false,false],[1,1],[false,true,true]⟩,
  34152213180376633847653199804, [
  (.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.fR,13),(.fR,12),(.fR,11),
  (.tR,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e377 : PadEdge :=
  ⟨⟨[true,true,false,false,true],[2,1],[false,true,true,true]⟩, ⟨[true,false,false,false,false],[2,0],[false,true,false,false]⟩,
  5312565170690100327887683454, [
  (.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),
  (.f1,12),(.f0,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),
  (.t1,2),(.t2,1),(.fR,13),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.fR,12)]⟩

private def e378 : PadEdge :=
  ⟨⟨[false,false,false,false,false],[1,0],[false,true]⟩, ⟨[true,false,false,false,false],[1,0],[true,false]⟩,
  61942667780770977583891926320, [
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.fR,10),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e379 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[1,0],[false,false,false,true]⟩, ⟨[false,true,true,false,true],[2,0],[true,true,true,false]⟩,
  17354526540210391356921460654, [
  (.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.f1,7)]⟩

private def e380 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[1,0],[false,true,true,true]⟩, ⟨[true,true,false,false,true],[2,0],[true,false,true,true]⟩,
  9675981183791312479333255498, [
  (.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,14),(.f2,13),(.f1,12),
  (.t0,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),
  (.l1,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),
  (.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,15),(.tR,14),(.f2,13),(.f1,12),(.f0,11),
  (.t0,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,14),(.tR,13),
  (.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.fR,13),
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def chunk19 : List PadEdge := [
  e361,e362,e363,e364,e365,e366,e367,e368,e369,e370,e371,e372,e373,e374,e375,e376,e377,e378,e379,e380]

private theorem valid_chunk19 : chunk19.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk19 : chunk19.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk19 : chunk19.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e381 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[1,0],[true,false,true,true]⟩, ⟨[false,true,true,false,true],[2,1],[true,false,false,true]⟩,
  16391009274282464471739599406, [
  (.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.t0,7),(.fR,12)]⟩

private def e382 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[1,1],[true,true]⟩, ⟨[false,false,false,true,false],[1,1],[false,true,true,true]⟩,
  11838848465773053817633768486, [
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),
  (.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),
  (.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e383 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[1,1],[false,true,true]⟩, ⟨[false,false,false,true,false],[1,1],[false,false,false,true]⟩,
  12538265480370312439057817184, [
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),
  (.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7)]⟩

private def e384 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[1,1],[true,false,true]⟩, ⟨[false,false,false,true,false],[1,1],[false,true,true]⟩,
  3712028692465328217098583098, [
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),
  (.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e385 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[1,1],[true,true,false,true]⟩, ⟨[false,false,false,true,false],[1,1],[false,true,true,true]⟩,
  3661893978363156260713665270, [
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),
  (.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.f2,7)]⟩

private def e386 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[2,0],[true,false]⟩, ⟨[true,true,false,true,false],[2,0],[true]⟩,
  88945501743767925992159919562, [
  (.fR,9)]⟩

private def e387 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[2,0],[true,false,true,true]⟩, ⟨[true,true,true,false,true],[1,0],[false,true,true,true]⟩,
  23624413057348973833743068262, [
  (.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.f0,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.fR,13),(.tR,12),(.f2,11),
  (.f1,10),(.t0,9),(.f1,8),(.f0,7),(.fR,12)]⟩

private def e388 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[2,1],[false]⟩, ⟨[true,true,false,true,false],[2,1],[]⟩,
  23326252336179555649882587642, [
  (.fR,8)]⟩

private def e389 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[2,1],[false,true,true]⟩, ⟨[true,true,true,false,true],[1,1],[false,false,false,true]⟩,
  74213020736927418210870819498, [
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7)]⟩

private def e390 : PadEdge :=
  ⟨⟨[true,true,false,true,false],[2,1],[false,false,true,true]⟩, ⟨[true,true,true,false,true],[1,0],[true,true,true,false]⟩,
  8619985761930044232345230014, [
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.fR,13),(.fR,12),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e391 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[1,0],[true,false]⟩, ⟨[true,true,false,true,true],[1,0],[true]⟩,
  15145407492516570067383685011, [
  (.fR,9)]⟩

private def e392 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[1,0],[false,false,true]⟩, ⟨[false,true,true,true,false],[2,1],[false,true,true]⟩,
  26130882266080329584730524370, [
  (.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e393 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[1,0],[false,false,true,false]⟩, ⟨[true,true,false,true,true],[1,0],[false,false,true]⟩,
  9926214202147241528161847926, [
  (.fR,11)]⟩

private def e394 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[1,0],[true,false,true,true]⟩, ⟨[false,true,true,true,false],[2,1],[true,true,true,true]⟩,
  39166668204262275032509652216, [
  (.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),
  (.t0,7),(.fR,12)]⟩

private def e395 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[1,0],[true,true,false,true]⟩, ⟨[false,false,false,true,true],[1,0],[false,false,true,false]⟩,
  1318108399138472419949104702, [
  (.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.f0,7)]⟩

private def e396 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[1,1],[false]⟩, ⟨[true,true,false,true,true],[1,1],[]⟩,
  23095970192563245363966743060, [
  (.fR,8)]⟩

private def e397 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[1,1],[false,true,false]⟩, ⟨[true,true,false,true,true],[1,1],[false,true]⟩,
  3780350478761922180267701774, [
  (.fR,10)]⟩

private def e398 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[1,1],[false,true,true]⟩, ⟨[false,false,false,true,true],[1,0],[true,false,true]⟩,
  2009543063035126338304864700, [
  (.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),
  (.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e399 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[1,1],[false,true,true,false]⟩, ⟨[true,true,false,true,true],[1,1],[false,true,true]⟩,
  15043876142112519948795588752, [
  (.fR,11)]⟩

private def e400 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[2,0],[false,true]⟩, ⟨[false,true,true,false,false],[1,1],[false,false,false]⟩,
  7305176994800460906286751192, [
  (.l2,0),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.tR,10),(.f2,9),(.t1,8),(.f2,7)]⟩

private def chunk20 : List PadEdge := [
  e381,e382,e383,e384,e385,e386,e387,e388,e389,e390,e391,e392,e393,e394,e395,e396,e397,e398,e399,e400]

private theorem valid_chunk20 : chunk20.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk20 : chunk20.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk20 : chunk20.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e401 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[2,0],[false,false,true]⟩, ⟨[false,true,true,false,false],[1,0],[true,true,true,false]⟩,
  16581198109571123061496080876, [
  (.l2,0),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e402 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[2,0],[true,true,true]⟩, ⟨[false,true,true,false,false],[1,1],[false,true,true,true]⟩,
  46209437492853558744087747750, [
  (.l2,0),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e403 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[2,1],[false]⟩, ⟨[true,true,false,true,true],[2,1],[]⟩,
  18132887451481770519488434954, [
  (.fR,8)]⟩

private def e404 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[2,1],[false,true,false]⟩, ⟨[true,true,false,true,true],[2,1],[false,true]⟩,
  9721935935244164032531515336, [
  (.fR,10)]⟩

private def e405 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[2,1],[false,false,false,true]⟩, ⟨[false,true,true,false,false],[1,1],[true,false,false,true]⟩,
  11840088400250227737776872766, [
  (.l2,0),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.t0,7),(.fR,12)]⟩

private def e406 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[2,1],[false,true,false,false]⟩, ⟨[true,true,false,true,true],[2,1],[false,true,false]⟩,
  13384471848291662282901638332, [
  (.fR,11)]⟩

private def e407 : PadEdge :=
  ⟨⟨[true,true,false,true,true],[2,1],[true,false,false,true]⟩, ⟨[false,true,true,false,false],[1,1],[true,true,true,true]⟩,
  3327651462173598758253969402, [
  (.l2,0),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),
  (.t0,7),(.fR,12)]⟩

private def e408 : PadEdge :=
  ⟨⟨[true,true,true,false,false],[1,0],[true]⟩, ⟨[true,false,true,false,false],[1,1],[false,true,true]⟩,
  32372869462543927764429739424, [
  (.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),
  (.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,10),
  (.t2,9),(.t2,8),(.f2,7)]⟩

private def e409 : PadEdge :=
  ⟨⟨[true,true,true,false,false],[1,0],[false,false,true]⟩, ⟨[false,true,true,true,true],[2,1],[true,true,false]⟩,
  5935532757945939993419232122, [
  (.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e410 : PadEdge :=
  ⟨⟨[true,true,true,false,false],[1,0],[true,true,true]⟩, ⟨[true,false,true,false,false],[1,1],[false,false,true,true]⟩,
  6951669858257967981005188592, [
  (.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),
  (.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.t1,8),(.f2,7),(.fR,12)]⟩

private def e411 : PadEdge :=
  ⟨⟨[true,true,true,false,false],[1,1],[true,true]⟩, ⟨[true,false,false,false,false],[2,0],[true,false,true]⟩,
  17547565740806238992582642624, [
  (.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),
  (.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.tR,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e412 : PadEdge :=
  ⟨⟨[true,true,true,false,false],[1,1],[false,true,true]⟩, ⟨[true,false,false,false,false],[2,0],[false,false,true,false]⟩,
  12934194567173558134206925454, [
  (.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7)]⟩

private def e413 : PadEdge :=
  ⟨⟨[true,true,true,false,false],[1,1],[false,true,true,true]⟩, ⟨[false,false,true,false,false],[1,0],[false,false,true,false]⟩,
  3670452872396836720863631726, [
  (.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),
  (.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.tR,13),(.f2,12),(.t1,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.fR,13),(.fR,12)]⟩

private def e414 : PadEdge :=
  ⟨⟨[true,true,true,false,false],[2,0],[true]⟩, ⟨[false,true,true,false,true],[1,0],[true,false]⟩,
  42589135752788401637049356532, [
  (.l2,0),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e415 : PadEdge :=
  ⟨⟨[true,true,true,false,false],[2,0],[true,false]⟩, ⟨[true,true,true,false,false],[2,0],[true]⟩,
  3951361699859830620374844366, [
  (.fR,9)]⟩

private def e416 : PadEdge :=
  ⟨⟨[true,true,true,false,false],[2,0],[true,false,true]⟩, ⟨[false,true,true,false,true],[1,0],[true,false,false,false]⟩,
  21442984564866595830740812700, [
  (.l2,0),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7)]⟩

private def e417 : PadEdge :=
  ⟨⟨[true,true,true,false,false],[2,0],[true,true,true]⟩, ⟨[false,true,true,false,true],[1,0],[true,false,true,true]⟩,
  6994849709787092499468341988, [
  (.l2,0),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e418 : PadEdge :=
  ⟨⟨[true,true,true,false,false],[2,0],[false,false,true,false]⟩, ⟨[true,true,true,false,false],[2,0],[false,false,true]⟩,
  6318346512785021103677842858, [
  (.fR,11)]⟩

private def e419 : PadEdge :=
  ⟨⟨[true,true,true,false,false],[2,1],[false,true,true,true]⟩, ⟨[true,true,true,true,true],[1,0],[false,false,true,false]⟩,
  40318108056873667172013900302, [
  (.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),
  (.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),
  (.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.tR,13),(.f2,12),(.t1,11),
  (.f2,10),(.f1,9),(.f0,8),(.f0,7),(.fR,13),(.fR,12)]⟩

private def e420 : PadEdge :=
  ⟨⟨[true,true,true,false,true],[1,0],[true,false,false,false]⟩, ⟨[true,true,true,false,true],[1,0],[true,false,false]⟩,
  2806719904691789856518460564, [
  (.fR,11)]⟩

private def chunk21 : List PadEdge := [
  e401,e402,e403,e404,e405,e406,e407,e408,e409,e410,e411,e412,e413,e414,e415,e416,e417,e418,e419,e420]

private theorem valid_chunk21 : chunk21.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk21 : chunk21.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk21 : chunk21.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e421 : PadEdge :=
  ⟨⟨[true,true,true,false,true],[1,0],[true,false,true,true]⟩, ⟨[true,false,true,false,true],[1,0],[true,true,false,true]⟩,
  32244398819279018066088298276, [
  (.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),
  (.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,14),(.tR,13),(.t2,12),
  (.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),
  (.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.fR,13),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.fR,12)]⟩

private def e422 : PadEdge :=
  ⟨⟨[true,true,true,false,true],[1,0],[true,true,true,false]⟩, ⟨[true,true,true,false,true],[1,0],[true,true,true]⟩,
  2247481391838048803105400302, [
  (.fR,11)]⟩

private def e423 : PadEdge :=
  ⟨⟨[true,true,true,false,true],[1,1],[false]⟩, ⟨[true,true,true,false,true],[1,1],[]⟩,
  2708338301196785493590988162, [
  (.fR,8)]⟩

private def e424 : PadEdge :=
  ⟨⟨[true,true,true,false,true],[1,1],[false,true]⟩, ⟨[true,false,false,false,true],[2,0],[true,false]⟩,
  68524075617924977268448941338, [
  (.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),
  (.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.fR,10),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e425 : PadEdge :=
  ⟨⟨[true,true,true,false,true],[1,1],[false,true,false]⟩, ⟨[true,true,true,false,true],[1,1],[false,true]⟩,
  3780350478761922180267701774, [
  (.fR,10)]⟩

private def e426 : PadEdge :=
  ⟨⟨[true,true,true,false,true],[1,1],[true,true,false]⟩, ⟨[true,true,true,false,true],[1,1],[true,true]⟩,
  88480022370600234694234591637, [
  (.fR,10)]⟩

private def e427 : PadEdge :=
  ⟨⟨[true,true,true,false,true],[1,1],[false,false,false,true]⟩, ⟨[true,false,false,false,true],[2,0],[false,false,true,false]⟩,
  5688945119002440942421878160, [
  (.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.f0,7)]⟩

private def e428 : PadEdge :=
  ⟨⟨[true,true,true,false,true],[2,0],[true,false,true,true]⟩, ⟨[true,false,false,true,true],[2,1],[true,true,true,true]⟩,
  24470391212611235781887592388, [
  (.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.t0,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,14),(.tR,13),
  (.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.fR,12)]⟩

private def e429 : PadEdge :=
  ⟨⟨[true,true,true,false,true],[2,1],[false,true]⟩, ⟨[false,true,true,true,false],[1,0],[false,true,false]⟩,
  49742629524316182428983227110, [
  (.l2,0),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.tR,10),(.f2,9),(.f1,8),(.f0,7)]⟩

private def e430 : PadEdge :=
  ⟨⟨[true,true,true,true,false],[1,0],[false,true]⟩, ⟨[false,false,true,false,true],[1,1],[false,true,true]⟩,
  46858071275223957552520331554, [
  (.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),
  (.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),
  (.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.tR,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e431 : PadEdge :=
  ⟨⟨[true,true,true,true,false],[1,0],[false,false,true,false]⟩, ⟨[true,true,true,true,false],[1,0],[false,false,true]⟩,
  52253727831834854055600831839, [
  (.fR,11)]⟩

private def e432 : PadEdge :=
  ⟨⟨[true,true,true,true,false],[1,1],[true,true]⟩, ⟨[true,false,false,true,false],[2,1],[false,true,true]⟩,
  45115295367581561103431521664, [
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),
  (.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.tR,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e433 : PadEdge :=
  ⟨⟨[true,true,true,true,false],[1,1],[false,true,true]⟩, ⟨[true,false,false,true,false],[2,0],[true,true,true,false]⟩,
  73096340771414290897997931446, [
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e434 : PadEdge :=
  ⟨⟨[true,true,true,true,false],[1,1],[true,true,false]⟩, ⟨[true,true,true,true,false],[1,1],[true,true]⟩,
  85095532727126132180303237765, [
  (.fR,10)]⟩

private def e435 : PadEdge :=
  ⟨⟨[true,true,true,true,false],[2,0],[false,true]⟩, ⟨[false,true,true,true,false],[1,1],[true,true,false]⟩,
  11993504442144240850035775870, [
  (.l2,0),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e436 : PadEdge :=
  ⟨⟨[true,true,true,true,false],[2,0],[false,true,false]⟩, ⟨[true,true,true,true,false],[2,0],[false,true]⟩,
  45736267242706051765522043311, [
  (.fR,10)]⟩

private def e437 : PadEdge :=
  ⟨⟨[true,true,true,true,false],[2,0],[true,false,true,true]⟩, ⟨[false,false,false,false,false],[2,1],[true,false,false,true]⟩,
  28483617037202456907724270862, [
  (.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),
  (.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.f0,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.fR,13),(.tR,12),(.f2,11),
  (.f1,10),(.f0,9),(.f0,8),(.t0,7),(.fR,12)]⟩

private def e438 : PadEdge :=
  ⟨⟨[true,true,true,true,false],[2,1],[true,false,true,false]⟩, ⟨[true,true,true,true,false],[2,1],[true,false,true]⟩,
  13430319728825097947664513232, [
  (.fR,11)]⟩

private def e439 : PadEdge :=
  ⟨⟨[true,true,true,true,false],[2,1],[true,true,false,true]⟩, ⟨[true,false,true,true,true],[2,1],[false,true,true,true]⟩,
  4350752477179093164986935546, [
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),(.t2,11),
  (.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),
  (.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,13),(.tR,12),
  (.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,13),
  (.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,15),(.tR,14),(.t2,13),(.t2,12),(.f2,11),
  (.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,15),(.t2,14),
  (.f2,13),(.t1,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,15),(.f2,14),(.f1,13),(.t0,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),
  (.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,16),(.tR,15),(.t2,14),(.t2,13),(.f2,12),(.t1,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,15),(.t2,14),(.f2,13),
  (.f1,12),(.t0,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,16),(.f2,15),(.t1,14),(.t2,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),
  (.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,16),(.fR,15),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),
  (.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.fR,14),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.fR,13),(.fR,12)]⟩

private def e440 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[1,0],[false,false,true]⟩, ⟨[false,false,true,true,false],[1,0],[true,false,true,true]⟩,
  15539016717631450923059660168, [
  (.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def chunk22 : List PadEdge := [
  e421,e422,e423,e424,e425,e426,e427,e428,e429,e430,e431,e432,e433,e434,e435,e436,e437,e438,e439,e440]

private theorem valid_chunk22 : chunk22.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk22 : chunk22.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk22 : chunk22.all (fun e => allow e.src && allow e.dst) = true := by decide

private def e441 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[1,0],[true,true,true]⟩, ⟨[true,false,false,true,true],[2,0],[true,false,true,true]⟩,
  3049302142978691650333786404, [
  (.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e442 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[1,0],[true,false,true,true]⟩, ⟨[true,false,false,true,true],[2,0],[false,true,true,true]⟩,
  21729789196263524598620453730, [
  (.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),
  (.f0,7),(.fR,12)]⟩

private def e443 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[1,1],[]⟩, ⟨[false,false,false,false,false],[1,0],[true,false,true]⟩,
  7761855676379642187521404712, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),
  (.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),
  (.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.tR,10),(.t2,9),(.f2,8),(.f1,7)]⟩

private def e444 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[1,1],[true,true]⟩, ⟨[true,false,false,true,true],[2,1],[true,true,false]⟩,
  37499704317787287319425805884, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),
  (.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.tR,10),(.f2,9),(.f1,8),(.t0,7)]⟩

private def e445 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[1,1],[false,true,false]⟩, ⟨[true,true,true,true,true],[1,1],[false,true]⟩,
  877733183003482989113793670, [
  (.fR,10)]⟩

private def e446 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[1,1],[false,true,true]⟩, ⟨[true,false,false,true,true],[2,1],[false,true,false,false]⟩,
  18903071507948450574212915606, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7)]⟩

private def e447 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[1,1],[false,false,false,true]⟩, ⟨[true,false,false,true,true],[2,0],[true,true,true,false]⟩,
  16676499859268573228856802788, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),
  (.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.f1,7)]⟩

private def e448 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[1,1],[false,true,false,false]⟩, ⟨[true,true,true,true,true],[1,1],[false,true,false]⟩,
  2329041830882702584690747722, [
  (.fR,11)]⟩

private def e449 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[1,1],[false,true,true,false]⟩, ⟨[true,true,true,true,true],[1,1],[false,true,true]⟩,
  24727147464421086355506918826, [
  (.fR,11)]⟩

private def e450 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[2,0],[true]⟩, ⟨[false,true,true,true,true],[1,1],[false,true]⟩,
  48881663396187359672318999864, [
  (.l2,0),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.tR,9),(.t2,8),(.f2,7)]⟩

private def e451 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[2,0],[false,false,true]⟩, ⟨[false,true,true,true,true],[1,0],[true,true,true,false]⟩,
  53245923668921749603537539854, [
  (.l2,0),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7)]⟩

private def e452 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[2,0],[true,false,true]⟩, ⟨[false,true,true,true,true],[1,1],[false,true,false,false]⟩,
  4658083661765405169381495444, [
  (.l2,0),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7)]⟩

private def e453 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[2,0],[true,true,true]⟩, ⟨[false,true,true,true,true],[1,1],[false,true,true,true]⟩,
  17061368951513165188553384082, [
  (.l2,0),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7)]⟩

private def e454 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[2,0],[false,false,false,true]⟩, ⟨[false,true,true,true,true],[1,0],[true,true,false,true]⟩,
  16068653663126023604847442920, [
  (.l2,0),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),
  (.f1,7),(.fR,12)]⟩

private def e455 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[2,0],[false,false,true,false]⟩, ⟨[true,true,true,true,true],[2,0],[false,false,true]⟩,
  60533590996260090618980530294, [
  (.fR,11)]⟩

private def e456 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[2,1],[]⟩, ⟨[true,false,true,true,false],[2,0],[true,false]⟩,
  32151211518083773845682307814, [
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.l2,0),(.t2,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),
  (.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.tR,9),(.f2,8),(.f1,7)]⟩

private def e457 : PadEdge :=
  ⟨⟨[true,true,true,true,true],[2,1],[false,false,false,true]⟩, ⟨[false,true,true,true,true],[1,1],[true,false,false,true]⟩,
  277793120982655044131261260, [
  (.l2,0),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.t0,7),(.fR,12)]⟩

private def chunk23 : List PadEdge := [
  e441,e442,e443,e444,e445,e446,e447,e448,e449,e450,e451,e452,e453,e454,e455,e456,e457]

private theorem valid_chunk23 : chunk23.all (goodPadEdgeFor twoSidedTritPadWord) = true := by decide

private theorem shape_chunk23 : chunk23.all (goodShape 5 2) = true := by decide

private theorem admitted_chunk23 : chunk23.all (fun e => allow e.src && allow e.dst) = true := by decide

def chunks : List (List PadEdge) := [[e0],
  chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12,chunk13,chunk14,
  chunk15,chunk16,chunk17,chunk18,chunk19,chunk20,chunk21,chunk22,chunk23]

def rest : List PadEdge := ([chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23] : List (List PadEdge)).flatten

theorem flatten_chunks : chunks.flatten = e0 :: rest := rfl

private theorem valid0 : (goodPadEdgeFor twoSidedTritPadWord) e0 = true := by decide

theorem valid : (e0 :: rest).all (goodPadEdgeFor twoSidedTritPadWord) = true := by
  simp only [
    rest,List.flatten_cons,List.flatten_nil,List.all_cons,List.all_append,List.all_nil,Bool.and_self,valid0,
    valid_chunk1,valid_chunk2,valid_chunk3,valid_chunk4,valid_chunk5,valid_chunk6,valid_chunk7,valid_chunk8,
    valid_chunk9,valid_chunk10,valid_chunk11,valid_chunk12,valid_chunk13,valid_chunk14,valid_chunk15,
    valid_chunk16,valid_chunk17,valid_chunk18,valid_chunk19,valid_chunk20,valid_chunk21,valid_chunk22,
    valid_chunk23]

private theorem shape0 : (goodShape 5 2) e0 = true := by decide

theorem shape : (e0 :: rest).all (goodShape 5 2) = true := by
  simp only [
    rest,List.flatten_cons,List.flatten_nil,List.all_cons,List.all_append,List.all_nil,Bool.and_self,shape0,
    shape_chunk1,shape_chunk2,shape_chunk3,shape_chunk4,shape_chunk5,shape_chunk6,shape_chunk7,shape_chunk8,
    shape_chunk9,shape_chunk10,shape_chunk11,shape_chunk12,shape_chunk13,shape_chunk14,shape_chunk15,
    shape_chunk16,shape_chunk17,shape_chunk18,shape_chunk19,shape_chunk20,shape_chunk21,shape_chunk22,
    shape_chunk23]

private theorem admitted0 : (fun e => allow e.src && allow e.dst) e0 = true := by decide

theorem admitted : (e0 :: rest).all (fun e => allow e.src && allow e.dst) = true := by
  simp only [
    rest,List.flatten_cons,List.flatten_nil,List.all_cons,List.all_append,List.all_nil,Bool.and_self,
    admitted0,admitted_chunk1,admitted_chunk2,admitted_chunk3,admitted_chunk4,admitted_chunk5,admitted_chunk6,
    admitted_chunk7,admitted_chunk8,admitted_chunk9,admitted_chunk10,admitted_chunk11,admitted_chunk12,
    admitted_chunk13,admitted_chunk14,admitted_chunk15,admitted_chunk16,admitted_chunk17,admitted_chunk18,
    admitted_chunk19,admitted_chunk20,admitted_chunk21,admitted_chunk22,admitted_chunk23]

end LogicUnity.Lanes.AstraC4.TwoSidedUpperLowerTritRoutes
