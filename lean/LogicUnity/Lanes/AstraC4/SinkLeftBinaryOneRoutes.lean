import LogicUnity.Lanes.AstraC3.PaddedMoment

/-! Weighted derivations with fixed left binary one, six variable
prefix bits, and tails of length at most three. Route zero uses every rule. -/

namespace LogicUnity.Lanes.AstraC4.SinkLeftBinaryOneRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def render (e : PadPoint) : List Sym :=
  [.lmark] ++ [.t] ++ binWord e.prefixBits ++ binWord e.tailBits ++ [.rmark]

def e0 : PadEdge :=
  ⟨⟨[false, false, false, false, false, true], [], [true, true]⟩, ⟨[true, true, false, true, false, true], [], [true, false, false]⟩,
   1140513996356456, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2),
    (.t1, 1), (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4),
    (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e1 : PadEdge :=
  ⟨⟨[false, false, false, false, false, false], [], [false, true, false]⟩, ⟨[false, false, false, false, false, false], [], [false, true]⟩,
   96505593594527, [
    (.fR, 10)]⟩
private def e2 : PadEdge :=
  ⟨⟨[false, false, false, false, false, true], [], []⟩, ⟨[false, true, true, false, true, false], [], []⟩,
   873825138914826, [
    (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 8), (.tR, 7),
    (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e3 : PadEdge :=
  ⟨⟨[false, false, false, false, false, true], [], [false]⟩, ⟨[false, true, true, false, true, false], [], []⟩,
   1199602170378382, [
    (.fR, 8), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 8),
    (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e4 : PadEdge :=
  ⟨⟨[false, false, false, false, true, false], [], []⟩, ⟨[true, true, false, false, true, false], [], []⟩,
   360404812541012, [
    (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 7), (.tR, 6),
    (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3),
    (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 7), (.fR, 6), (.tR, 5),
    (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 7),
    (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e5 : PadEdge :=
  ⟨⟨[false, false, false, false, true, false], [], [false, true]⟩, ⟨[false, true, true, false, true, false], [], [true, true]⟩,
   551494501685252, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.l0, 0)]⟩
private def e6 : PadEdge :=
  ⟨⟨[false, false, false, false, true, false], [], [false, true, true]⟩, ⟨[false, true, true, false, true, false], [], [true, true, false]⟩,
   860147638734384, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11)]⟩
private def e7 : PadEdge :=
  ⟨⟨[false, false, false, false, true, false], [], [false, true, true]⟩, ⟨[true, true, false, true, true, false], [], [false, true]⟩,
   969391788571818, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5),
    (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6),
    (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 10)]⟩
private def e8 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], []⟩, ⟨[false, true, true, true, false, false], [], [false]⟩,
   662250090324948, [
    (.tR, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 8), (.f2, 7),
    (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e9 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], []⟩, ⟨[false, true, true, true, false, false], [], []⟩,
   141860006222186, [
    (.tR, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 8), (.f2, 7),
    (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 8)]⟩
private def e10 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], [true]⟩, ⟨[true, true, true, false, false, false], [], [false, false]⟩,
   1465272925721276, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 9),
    (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 9),
    (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 10),
    (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e11 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], [false, true]⟩, ⟨[true, true, false, false, true, false], [], []⟩,
   312313331235536, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.fR, 8), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 6), (.f2, 5), (.t1, 4),
    (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6),
    (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4),
    (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e12 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], [true, true]⟩, ⟨[false, true, true, true, false, false], [], [false, true, true]⟩,
   2860234059602, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.l0, 0)]⟩
private def e13 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], [true, true]⟩, ⟨[true, true, true, false, false, false], [], [false, false, false]⟩,
   442042208796984, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2),
    (.t1, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4),
    (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 11)]⟩
private def e14 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], [true, false, true]⟩, ⟨[true, true, true, false, false, false], [], []⟩,
   1026858843878336, [
    (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3),
    (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4),
    (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 9), (.fR, 8)]⟩
private def e15 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], [true, true, false]⟩, ⟨[false, true, true, true, false, false], [], [false, true, true]⟩,
   1120799799306006, [
    (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.l0, 0)]⟩
private def e16 : PadEdge :=
  ⟨⟨[false, false, false, true, false, false], [], [true]⟩, ⟨[false, true, true, true, false, true], [], [true]⟩,
   674871497235444, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e17 : PadEdge :=
  ⟨⟨[false, false, false, true, false, false], [], [false, true]⟩, ⟨[false, true, true, true, false, true], [], [false, false]⟩,
   2096540685589519, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.l0, 0)]⟩
private def e18 : PadEdge :=
  ⟨⟨[false, false, false, true, false, false], [], [false, true, false]⟩, ⟨[false, true, true, true, false, true], [], []⟩,
   125997566545391, [
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.fR, 9), (.fR, 8)]⟩
private def e19 : PadEdge :=
  ⟨⟨[false, false, false, true, false, true], [], [true]⟩, ⟨[true, true, true, false, true, true], [], []⟩,
   15478084453761248, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 9),
    (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 9),
    (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 9),
    (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e20 : PadEdge :=
  ⟨⟨[false, false, false, true, false, true], [], [false, false]⟩, ⟨[false, false, false, true, false, true], [], [false]⟩,
   331813126640122, [
    (.fR, 9)]⟩
private def e21 : PadEdge :=
  ⟨⟨[false, false, false, true, false, true], [], [false, true, true]⟩, ⟨[true, true, true, false, true, false], [], [false, false, false]⟩,
   477935604860822, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5),
    (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7),
    (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e22 : PadEdge :=
  ⟨⟨[false, false, false, true, true, false], [], [false, true, false]⟩, ⟨[false, false, false, true, true, false], [], [false, true]⟩,
   1470522376187834, [
    (.fR, 10)]⟩
private def e23 : PadEdge :=
  ⟨⟨[false, false, false, true, true, false], [], [false, true, true]⟩, ⟨[false, true, true, true, true, true], [], [false, true]⟩,
   40734613619098, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10)]⟩
private def e24 : PadEdge :=
  ⟨⟨[false, false, false, true, true, true], [], [false]⟩, ⟨[true, true, true, true, false, true], [], []⟩,
   2753246263751706, [
    (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 8), (.f2, 7),
    (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 9), (.tR, 8), (.f2, 7),
    (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 8)]⟩
private def e25 : PadEdge :=
  ⟨⟨[false, false, false, true, true, true], [], [true]⟩, ⟨[true, false, false, false, false, false], [], [true, true]⟩,
   215439341208756, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 9),
    (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e26 : PadEdge :=
  ⟨⟨[false, false, false, true, true, true], [], [true]⟩, ⟨[true, true, true, true, false, true], [], [false]⟩,
   1780869601607182, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 9),
    (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 9),
    (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 10),
    (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 10), (.fR, 9)]⟩
private def e27 : PadEdge :=
  ⟨⟨[false, false, false, true, true, true], [], [false, false, true]⟩, ⟨[true, false, false, false, false, false], [], [false, false, true]⟩,
   197252581384838, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e28 : PadEdge :=
  ⟨⟨[false, false, true, false, false, false], [], [false, true]⟩, ⟨[true, false, false, false, false, true], [], [true, false]⟩,
   469068798170458, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e29 : PadEdge :=
  ⟨⟨[false, false, true, false, false, false], [], [false, true]⟩, ⟨[true, true, true, true, true, false], [], [false]⟩,
   1147101571147666, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.fR, 9)]⟩
private def e30 : PadEdge :=
  ⟨⟨[false, false, true, false, false, false], [], [false, true, false]⟩, ⟨[false, false, true, false, false, false], [], [false, true]⟩,
   47208493313919, [
    (.fR, 10)]⟩
private def e31 : PadEdge :=
  ⟨⟨[false, false, true, false, false, true], [], []⟩, ⟨[true, false, false, false, true, true], [], []⟩,
   178823905649818, [
    (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 8), (.tR, 7),
    (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e32 : PadEdge :=
  ⟨⟨[false, false, true, false, false, true], [], [true]⟩, ⟨[true, false, false, false, true, true], [], [false, false]⟩,
   818352968786020, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 9),
    (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e33 : PadEdge :=
  ⟨⟨[false, false, true, false, false, true], [], [false, true]⟩, ⟨[true, false, false, false, true, true], [], []⟩,
   806616948899762, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.fR, 9), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e34 : PadEdge :=
  ⟨⟨[false, false, true, false, false, true], [], [true, true]⟩, ⟨[true, false, false, false, true, true], [], [false, false, true]⟩,
   76600105436892, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e35 : PadEdge :=
  ⟨⟨[false, false, true, false, false, true], [], [false, false, true]⟩, ⟨[true, false, false, false, true, false], [], [false, true, true]⟩,
   93935151346640, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e36 : PadEdge :=
  ⟨⟨[false, false, true, false, false, true], [], [false, true, false]⟩, ⟨[false, false, true, false, false, true], [], [false, true]⟩,
   601083076379027, [
    (.fR, 10)]⟩
private def e37 : PadEdge :=
  ⟨⟨[false, false, true, false, false, true], [], [true, true, false]⟩, ⟨[false, false, true, false, false, true], [], [true, true]⟩,
   478381248354110, [
    (.fR, 10)]⟩
private def e38 : PadEdge :=
  ⟨⟨[false, false, true, false, true, false], [], [true, true]⟩, ⟨[true, false, false, true, false, false], [], [false, true, false]⟩,
   125997566545391, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e39 : PadEdge :=
  ⟨⟨[false, false, true, false, true, false], [], [true, true]⟩, ⟨[true, false, false, true, false, false], [], [false, true]⟩,
   1265266178604459, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.fR, 10)]⟩
private def e40 : PadEdge :=
  ⟨⟨[false, false, true, false, true, false], [], [false, false, true]⟩, ⟨[false, false, false, false, false, false], [], [false, true, false]⟩,
   222503160139918, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4),
    (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4),
    (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5),
    (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e41 : PadEdge :=
  ⟨⟨[false, false, true, false, true, false], [], [true, true, false]⟩, ⟨[false, false, false, false, false, true], [], [false]⟩,
   499152979746268, [
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3),
    (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4),
    (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 10), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5),
    (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e42 : PadEdge :=
  ⟨⟨[false, false, true, false, true, true], [], [false, true, true]⟩, ⟨[true, false, false, true, false, false], [], [true, true, true]⟩,
   1484795191936132, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3),
    (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11)]⟩
private def e43 : PadEdge :=
  ⟨⟨[false, false, true, true, false, false], [], [true]⟩, ⟨[true, false, false, true, true, false], [], [true]⟩,
   738236104563605, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e44 : PadEdge :=
  ⟨⟨[false, false, true, true, false, false], [], [false, true]⟩, ⟨[true, false, false, true, true, false], [], [false, false]⟩,
   146122478220700, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e45 : PadEdge :=
  ⟨⟨[false, false, true, true, false, false], [], [false, true]⟩, ⟨[true, false, false, true, true, false], [], [false]⟩,
   130249429957688, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.fR, 9)]⟩
private def e46 : PadEdge :=
  ⟨⟨[false, false, true, true, false, false], [], [true, false]⟩, ⟨[true, false, false, true, true, false], [], [true]⟩,
   5626974604005, [
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e47 : PadEdge :=
  ⟨⟨[false, false, true, true, false, false], [], [true, true]⟩, ⟨[true, false, false, true, true, false], [], [true, false, false]⟩,
   421253829185740, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e48 : PadEdge :=
  ⟨⟨[false, false, true, true, false, true], [], [false, true, true]⟩, ⟨[true, false, false, true, true, true], [], [false, false, true]⟩,
   681535703521950, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3),
    (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11)]⟩
private def e49 : PadEdge :=
  ⟨⟨[false, false, true, true, true, false], [], []⟩, ⟨[true, false, true, false, false, true], [], []⟩,
   2814032386958700, [
    (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 7), (.t2, 6),
    (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e50 : PadEdge :=
  ⟨⟨[false, false, true, true, true, false], [], []⟩, ⟨[false, false, false, true, false, true], [], [true]⟩,
   17540242086820502, [
    (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 7), (.t2, 6),
    (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4),
    (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.l0, 0)]⟩
private def e51 : PadEdge :=
  ⟨⟨[false, false, true, true, true, false], [], [false]⟩, ⟨[true, false, true, false, false, true], [], []⟩,
   596879186544474, [
    (.fR, 8), (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 7),
    (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e52 : PadEdge :=
  ⟨⟨[false, false, true, true, true, false], [], [false, true]⟩, ⟨[true, false, true, false, false, false], [], [false, true]⟩,
   351674142832564, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e53 : PadEdge :=
  ⟨⟨[false, false, true, true, true, false], [], [true, false]⟩, ⟨[false, false, true, true, true, false], [], [true]⟩,
   119278370384848, [
    (.fR, 9)]⟩
private def e54 : PadEdge :=
  ⟨⟨[false, false, true, true, true, false], [], [false, false, true]⟩, ⟨[true, false, true, false, false, false], [], [false, false, false]⟩,
   146122478220700, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3),
    (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e55 : PadEdge :=
  ⟨⟨[false, false, true, true, true, false], [], [false, true, true]⟩, ⟨[true, false, true, false, false, false], [], [false, true, false]⟩,
   529050836681402, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3),
    (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11)]⟩
private def e56 : PadEdge :=
  ⟨⟨[false, false, true, true, true, true], [], [true]⟩, ⟨[true, false, true, false, false, true], [], [true, true]⟩,
   1406008813721860, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 9),
    (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e57 : PadEdge :=
  ⟨⟨[false, false, true, true, true, true], [], [true]⟩, ⟨[false, false, false, true, false, true], [], [false, true, true]⟩,
   1188328155691670, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 9),
    (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 9),
    (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 10),
    (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.fR, 11)]⟩
private def e58 : PadEdge :=
  ⟨⟨[false, false, true, true, true, true], [], [false, false]⟩, ⟨[false, false, true, true, true, true], [], [false]⟩,
   331813126640122, [
    (.fR, 9)]⟩
private def e59 : PadEdge :=
  ⟨⟨[false, false, true, true, true, true], [], [false, false, true]⟩, ⟨[true, false, true, false, false, true], [], [false, false, true]⟩,
   232636237921434, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3),
    (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e60 : PadEdge :=
  ⟨⟨[false, true, false, false, false, false], [], [true]⟩, ⟨[true, false, true, false, true, true], [], [false]⟩,
   1245034600460122, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 9),
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e61 : PadEdge :=
  ⟨⟨[false, true, false, false, false, false], [], [false, false, true]⟩, ⟨[true, false, true, false, true, false], [], [false, true]⟩,
   159289763171840, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3),
    (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 10)]⟩
private def e62 : PadEdge :=
  ⟨⟨[false, true, false, false, false, true], [], [true, true, false]⟩, ⟨[false, true, false, false, false, true], [], [true, true]⟩,
   203154455167840, [
    (.fR, 10)]⟩
private def e63 : PadEdge :=
  ⟨⟨[false, true, false, false, true, false], [], [false, true]⟩, ⟨[true, false, true, true, false, false], [], [true, true]⟩,
   205352097277192, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e64 : PadEdge :=
  ⟨⟨[false, true, false, false, true, false], [], [false, true, false]⟩, ⟨[false, true, false, false, true, false], [], [false, true]⟩,
   31580579917553, [
    (.fR, 10)]⟩
private def e65 : PadEdge :=
  ⟨⟨[false, true, false, false, true, false], [], [true, true, false]⟩, ⟨[false, true, false, false, true, false], [], [true, true]⟩,
   146568121713988, [
    (.fR, 10)]⟩
private def e66 : PadEdge :=
  ⟨⟨[false, true, false, false, true, true], [], [true]⟩, ⟨[true, false, true, true, true, false], [], [false, true]⟩,
   173925464590116, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 9),
    (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e67 : PadEdge :=
  ⟨⟨[false, true, false, false, true, true], [], [true]⟩, ⟨[true, false, false, false, true, true], [], []⟩,
   1208852578905696, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 9),
    (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 9),
    (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 10),
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2),
    (.t0, 1), (.l1, 0), (.fR, 10), (.fR, 9), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e68 : PadEdge :=
  ⟨⟨[false, true, false, false, true, true], [], [true, false]⟩, ⟨[false, true, false, false, true, true], [], [true]⟩,
   73806558362736, [
    (.fR, 9)]⟩
private def e69 : PadEdge :=
  ⟨⟨[false, true, false, false, true, true], [], [true, true, false]⟩, ⟨[false, true, false, false, true, true], [], [true, true]⟩,
   498854073259910, [
    (.fR, 10)]⟩
private def e70 : PadEdge :=
  ⟨⟨[false, true, false, true, false, false], [], [false]⟩, ⟨[false, true, false, true, false, false], [], []⟩,
   445312816046502, [
    (.fR, 8)]⟩
private def e71 : PadEdge :=
  ⟨⟨[false, true, false, true, false, false], [], [true]⟩, ⟨[true, false, true, true, true, true], [], [true]⟩,
   3433471530369824, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e72 : PadEdge :=
  ⟨⟨[false, true, false, true, false, false], [], [true]⟩, ⟨[false, false, true, false, true, false], [], [false, true, true]⟩,
   2526985998063544, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 9), (.t2, 8),
    (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 10), (.t2, 9),
    (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e73 : PadEdge :=
  ⟨⟨[false, true, false, true, false, false], [], [true]⟩, ⟨[true, false, false, false, true, true], [], [true, true, false]⟩,
   5558504490678766, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 9), (.t2, 8),
    (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 10), (.t2, 9),
    (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 10),
    (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.fR, 11)]⟩
private def e74 : PadEdge :=
  ⟨⟨[false, true, false, true, false, false], [], [false, true]⟩, ⟨[true, false, true, true, true, true], [], [false, false]⟩,
   642815806778606, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e75 : PadEdge :=
  ⟨⟨[false, true, false, true, false, false], [], [false, true]⟩, ⟨[true, false, true, true, true, true], [], [false]⟩,
   1034718413154236, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.fR, 9)]⟩
private def e76 : PadEdge :=
  ⟨⟨[false, true, false, true, false, false], [], [false, false, true]⟩, ⟨[true, false, true, true, true, false], [], [true, true]⟩,
   136471235720382, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3),
    (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 10)]⟩
private def e77 : PadEdge :=
  ⟨⟨[false, true, false, true, false, true], [], [false]⟩, ⟨[false, true, false, true, false, true], [], []⟩,
   151566370497972, [
    (.fR, 8)]⟩
private def e78 : PadEdge :=
  ⟨⟨[false, true, false, true, false, true], [], [true]⟩, ⟨[true, true, false, false, false, false], [], [true, false]⟩,
   347838509838573, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 9),
    (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e79 : PadEdge :=
  ⟨⟨[false, true, false, true, false, true], [], [true]⟩, ⟨[true, true, false, false, false, false], [], [true]⟩,
   2056774564976024, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 9),
    (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 9)]⟩
private def e80 : PadEdge :=
  ⟨⟨[false, true, false, true, false, true], [], [true, false]⟩, ⟨[true, true, false, false, false, false], [], [true, false]⟩,
   73415319347167, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e81 : PadEdge :=
  ⟨⟨[false, true, false, true, false, true], [], [false, true, true]⟩, ⟨[true, true, false, false, false, false], [], [false, false, true]⟩,
   564974658453550, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3),
    (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 11)]⟩
private def e82 : PadEdge :=
  ⟨⟨[false, true, false, true, false, true], [], [false, true, true]⟩, ⟨[false, false, true, false, true, false], [], [true, true, false]⟩,
   977534228100378, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3),
    (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5),
    (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7),
    (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9),
    (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e83 : PadEdge :=
  ⟨⟨[false, true, false, true, false, true], [], [true, true, false]⟩, ⟨[false, true, false, true, false, true], [], [true, true]⟩,
   128658671472282, [
    (.fR, 10)]⟩
private def e84 : PadEdge :=
  ⟨⟨[false, true, false, true, false, true], [], [true, true, true]⟩, ⟨[false, false, true, false, true, true], [], [false, false, true]⟩,
   40378648708048, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3),
    (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5),
    (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 12), (.f2, 11), (.f1, 10), (.f0, 9), (.t0, 8),
    (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 13), (.tR, 12),
    (.f2, 11), (.t1, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.fR, 12), (.fR, 11)]⟩
private def e85 : PadEdge :=
  ⟨⟨[false, true, false, true, true, false], [], [true]⟩, ⟨[false, false, true, true, true, false], [], []⟩,
   1441473312519354, [
    (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 9),
    (.fR, 8), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 7),
    (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 7), (.tR, 6), (.t2, 5),
    (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3),
    (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e86 : PadEdge :=
  ⟨⟨[false, true, false, true, true, true], [], []⟩, ⟨[false, false, true, true, true, false], [], []⟩,
   1001260729201822, [
    (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 8), (.t2, 7),
    (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 8), (.f2, 7), (.t1, 6),
    (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 9), (.fR, 8), (.fR, 7), (.tR, 6),
    (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e87 : PadEdge :=
  ⟨⟨[false, true, false, true, true, true], [], [false, true]⟩, ⟨[true, false, true, false, false, true], [], []⟩,
   402873797910920, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.fR, 9), (.fR, 8), (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 7), (.tR, 6),
    (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4),
    (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e88 : PadEdge :=
  ⟨⟨[false, true, false, true, true, true], [], [true, false]⟩, ⟨[false, true, false, true, true, true], [], [true]⟩,
   213929300798732, [
    (.fR, 9)]⟩
private def e89 : PadEdge :=
  ⟨⟨[false, true, false, true, true, true], [], [false, true, false]⟩, ⟨[false, true, false, true, true, true], [], [false, true]⟩,
   47208493313919, [
    (.fR, 10)]⟩
private def e90 : PadEdge :=
  ⟨⟨[false, true, false, true, true, true], [], [false, true, true]⟩, ⟨[true, true, false, false, true, false], [], [false, true, true]⟩,
   332278311261626, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3),
    (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 11)]⟩
private def e91 : PadEdge :=
  ⟨⟨[false, true, true, false, false, false], [], [true]⟩, ⟨[true, true, false, true, false, false], [], [false]⟩,
   42655295536628, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 9),
    (.tR, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e92 : PadEdge :=
  ⟨⟨[false, true, true, false, false, false], [], [true, true]⟩, ⟨[true, true, false, true, false, false], [], [false, false, false]⟩,
   719104092925630, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e93 : PadEdge :=
  ⟨⟨[false, true, true, false, false, false], [], [false, false, true]⟩, ⟨[true, true, false, false, true, true], [], [false, true, false]⟩,
   47208493313919, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3),
    (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e94 : PadEdge :=
  ⟨⟨[false, true, true, false, false, false], [], [false, false, true]⟩, ⟨[true, true, false, false, true, true], [], [false, true]⟩,
   10455661012791, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3),
    (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 10)]⟩
private def e95 : PadEdge :=
  ⟨⟨[false, true, true, false, false, false], [], [false, true, true]⟩, ⟨[true, true, false, false, true, true], [], [true, false, false]⟩,
   810194374994232, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3),
    (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 11)]⟩
private def e96 : PadEdge :=
  ⟨⟨[false, true, true, false, false, false], [], [false, true, true]⟩, ⟨[true, true, false, false, true, true], [], [true, false]⟩,
   1552909045883626, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3),
    (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.fR, 10)]⟩
private def e97 : PadEdge :=
  ⟨⟨[false, true, true, false, false, false], [], [true, true, false]⟩, ⟨[false, true, true, false, false, false], [], [true, true]⟩,
   271488271741720, [
    (.fR, 10)]⟩
private def e98 : PadEdge :=
  ⟨⟨[false, true, true, false, false, true], [], []⟩, ⟨[true, true, false, true, false, true], [], []⟩,
   28703708325230, [
    (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 8), (.tR, 7),
    (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e99 : PadEdge :=
  ⟨⟨[false, true, true, false, false, true], [], [true, true]⟩, ⟨[true, true, false, true, false, true], [], [false, false, true]⟩,
   309027488820056, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e100 : PadEdge :=
  ⟨⟨[false, true, true, false, true, false], [], [true]⟩, ⟨[true, true, false, false, true, false], [], []⟩,
   1139131800774451, [
    (.tR, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 9),
    (.fR, 8), (.fR, 7), (.fR, 6), (.tR, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 5),
    (.tR, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5),
    (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3),
    (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e101 : PadEdge :=
  ⟨⟨[false, true, true, false, true, false], [], [false, true]⟩, ⟨[true, true, false, true, false, true], [], [true, true]⟩,
   1080292843052998, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e102 : PadEdge :=
  ⟨⟨[false, true, true, false, true, false], [], [true, false]⟩, ⟨[true, true, false, false, true, false], [], []⟩,
   1234192016378855, [
    (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.fR, 9), (.fR, 8), (.fR, 7), (.fR, 6), (.tR, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 5), (.tR, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6),
    (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4),
    (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e103 : PadEdge :=
  ⟨⟨[false, true, true, false, true, false], [], [true, true, false]⟩, ⟨[false, true, true, false, true, false], [], [true, true]⟩,
   549542214422610, [
    (.fR, 10)]⟩
private def e104 : PadEdge :=
  ⟨⟨[false, true, true, false, true, true], [], []⟩, ⟨[true, true, false, true, true, true], [], [false]⟩,
   964620496745086, [
    (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 8), (.f2, 7),
    (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e105 : PadEdge :=
  ⟨⟨[false, true, true, false, true, true], [], [true, true]⟩, ⟨[true, true, false, true, true, true], [], [false, true, true]⟩,
   86926506837744, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e106 : PadEdge :=
  ⟨⟨[false, true, true, true, false, false], [], []⟩, ⟨[true, true, false, false, true, false], [], []⟩,
   2051503403532308, [
    (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 6), (.t2, 5),
    (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2),
    (.t2, 1), (.l2, 0), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4),
    (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.l0, 0)]⟩
private def e107 : PadEdge :=
  ⟨⟨[false, true, true, true, false, false], [], [true]⟩, ⟨[true, true, true, false, false, false], [], [true]⟩,
   3774101246412, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e108 : PadEdge :=
  ⟨⟨[false, true, true, true, false, false], [], [true, false]⟩, ⟨[true, true, true, false, false, false], [], [true]⟩,
   1104050935801566, [
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e109 : PadEdge :=
  ⟨⟨[false, true, true, true, false, false], [], [true, true]⟩, ⟨[true, true, true, false, false, false], [], [true, false, false]⟩,
   123322122586992, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e110 : PadEdge :=
  ⟨⟨[false, true, true, true, false, false], [], [false, false, true]⟩, ⟨[true, true, false, true, true, true], [], [true, true, false]⟩,
   343929310075454, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3),
    (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e111 : PadEdge :=
  ⟨⟨[false, true, true, true, false, false], [], [true, true, false]⟩, ⟨[true, true, true, false, false, false], [], [true, false, false]⟩,
   39117152570054, [
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2),
    (.f1, 1), (.l0, 0)]⟩
private def e112 : PadEdge :=
  ⟨⟨[false, true, true, true, false, true], [], []⟩, ⟨[true, true, false, false, true, false], [], []⟩,
   2141314380380690, [
    (.tR, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 8), (.fR, 7),
    (.tR, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 6), (.f2, 5), (.t1, 4),
    (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6),
    (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4),
    (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e113 : PadEdge :=
  ⟨⟨[false, true, true, true, false, true], [], [false]⟩, ⟨[false, true, true, true, false, true], [], []⟩,
   765820094412588, [
    (.fR, 8)]⟩
private def e114 : PadEdge :=
  ⟨⟨[false, true, true, true, false, true], [], [false, false]⟩, ⟨[false, true, true, true, false, true], [], []⟩,
   2096540685589519, [
    (.fR, 9), (.fR, 8)]⟩
private def e115 : PadEdge :=
  ⟨⟨[false, true, true, true, false, true], [], [false, true]⟩, ⟨[true, true, false, false, true, false], [], []⟩,
   668836579229950, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.fR, 9), (.fR, 8), (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 7), (.fR, 6),
    (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e116 : PadEdge :=
  ⟨⟨[false, true, true, true, false, true], [], [false, true, true]⟩, ⟨[true, true, true, false, false, true], [], [false, false, true]⟩,
   76956070347942, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.f1, 3),
    (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 11)]⟩
private def e117 : PadEdge :=
  ⟨⟨[false, true, true, true, true, false], [], [false, true]⟩, ⟨[true, true, true, false, true, false], [], [false, true]⟩,
   2048891704930170, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e118 : PadEdge :=
  ⟨⟨[false, true, true, true, true, false], [], [false, true]⟩, ⟨[false, true, false, false, true, true], [], [false, true, true]⟩,
   320400544951426, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e119 : PadEdge :=
  ⟨⟨[false, true, true, true, true, false], [], [true, false]⟩, ⟨[false, true, true, true, true, false], [], [true]⟩,
   1975389829603038, [
    (.fR, 9)]⟩
private def e120 : PadEdge :=
  ⟨⟨[false, true, true, true, true, false], [], [true, true]⟩, ⟨[true, true, true, false, true, false], [], [true, true]⟩,
   99907343326286, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.fR, 10)]⟩
private def e121 : PadEdge :=
  ⟨⟨[false, true, true, true, true, false], [], [true, true]⟩, ⟨[false, true, false, false, true, true], [], [true, true, false]⟩,
   1619653872565916, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2),
    (.t2, 1), (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5),
    (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e122 : PadEdge :=
  ⟨⟨[false, true, true, true, true, false], [], [true, true, false]⟩, ⟨[true, true, true, false, true, false], [], [true, true, false]⟩,
   1120799799306006, [
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2),
    (.f1, 1), (.l0, 0)]⟩
private def e123 : PadEdge :=
  ⟨⟨[false, true, true, true, true, true], [], [true]⟩, ⟨[true, true, true, false, true, true], [], [true, true]⟩,
   259303727680516, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 9),
    (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e124 : PadEdge :=
  ⟨⟨[false, true, true, true, true, true], [], [false, false, true]⟩, ⟨[true, true, true, false, true, true], [], [false, false, true]⟩,
   9568258332196, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3),
    (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e125 : PadEdge :=
  ⟨⟨[true, false, false, false, false, false], [], [false, false]⟩, ⟨[true, false, false, false, false, false], [], [false]⟩,
   146122478220700, [
    (.fR, 9)]⟩
private def e126 : PadEdge :=
  ⟨⟨[true, false, false, false, false, false], [], [false, true]⟩, ⟨[true, true, true, true, false, false], [], [true]⟩,
   894667675032893, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.fR, 9)]⟩
private def e127 : PadEdge :=
  ⟨⟨[true, false, false, false, false, false], [], [true, false]⟩, ⟨[true, false, false, false, false, false], [], [true]⟩,
   421253829185740, [
    (.fR, 9)]⟩
private def e128 : PadEdge :=
  ⟨⟨[true, false, false, false, false, false], [], [false, true, false]⟩, ⟨[true, true, true, true, false, false], [], [true, false]⟩,
   125997566545391, [
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2),
    (.f1, 1), (.l0, 0)]⟩
private def e129 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], []⟩, ⟨[false, true, false, true, true, true], [], [true]⟩,
   907576329081860, [
    (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 8), (.tR, 7),
    (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 7), (.tR, 6), (.t2, 5),
    (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0)]⟩
private def e130 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], [false]⟩, ⟨[false, true, false, true, true, true], [], [true]⟩,
   146122478220700, [
    (.fR, 8), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 8),
    (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 7), (.tR, 6),
    (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4),
    (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e131 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], [true, true]⟩, ⟨[true, true, true, true, true, false], [], [false, false, true]⟩,
   344285274986504, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e132 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], [false, false, true]⟩, ⟨[true, true, true, true, false, true], [], [false, true, true]⟩,
   717757160250794, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3),
    (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e133 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], [false, false, true]⟩, ⟨[false, true, false, true, false, true], [], [true, true, true]⟩,
   40378648708048, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3),
    (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4),
    (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.t0, 6),
    (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.tR, 11), (.f2, 10), (.f1, 9),
    (.t0, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11)]⟩
private def e134 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], [false, true, true]⟩, ⟨[true, true, true, true, false, true], [], [true, false, true]⟩,
   594609196684206, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3),
    (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 11)]⟩
private def e135 : PadEdge :=
  ⟨⟨[true, false, false, false, true, false], [], [false]⟩, ⟨[true, false, false, false, true, false], [], []⟩,
   258569499550274, [
    (.fR, 8)]⟩
private def e136 : PadEdge :=
  ⟨⟨[true, false, false, false, true, false], [], [false, true]⟩, ⟨[true, true, true, true, true, false], [], [true, true]⟩,
   1304994441437712, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e137 : PadEdge :=
  ⟨⟨[true, false, false, false, true, false], [], [false, false, false]⟩, ⟨[true, false, false, false, true, false], [], [false]⟩,
   783481528174974, [
    (.fR, 10), (.fR, 9)]⟩
private def e138 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true]⟩, ⟨[false, false, false, false, false, false], [], [false, true]⟩,
   2309635097041444, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 9),
    (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 10),
    (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.fR, 10)]⟩
private def e139 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [false, false]⟩, ⟨[true, false, false, false, true, true], [], [false]⟩,
   175537162007414, [
    (.fR, 9)]⟩
private def e140 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true, false]⟩, ⟨[false, false, false, false, false, false], [], [false, true]⟩,
   297625658962424, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10)]⟩
private def e141 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true, true]⟩, ⟨[false, true, true, false, false, false], [], [true, false]⟩,
   946847396232956, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5),
    (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 12), (.fR, 11), (.fR, 10), (.tR, 9), (.f2, 8),
    (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e142 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true, true, false]⟩, ⟨[true, false, false, false, true, true], [], [true, true]⟩,
   3277787739496700, [
    (.fR, 10)]⟩
private def e143 : PadEdge :=
  ⟨⟨[true, false, false, true, false, false], [], [false, true]⟩, ⟨[false, false, false, false, false, true], [], []⟩,
   750182979852128, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.fR, 10), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.fR, 8)]⟩
private def e144 : PadEdge :=
  ⟨⟨[true, false, false, true, false, false], [], [true, true, true]⟩, ⟨[false, true, true, false, false, true], [], [false, true, true]⟩,
   1484795191936132, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3),
    (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 12), (.f2, 11), (.f1, 10), (.t0, 9), (.t1, 8), (.f2, 7), (.f1, 6),
    (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 12), (.tR, 11), (.t2, 10), (.f2, 9),
    (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 12),
    (.f2, 11), (.t1, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.fR, 12), (.fR, 11)]⟩
private def e145 : PadEdge :=
  ⟨⟨[true, false, false, true, false, true], [], [true, true, false]⟩, ⟨[true, false, false, true, false, true], [], [true, true]⟩,
   310605424311774, [
    (.fR, 10)]⟩
private def e146 : PadEdge :=
  ⟨⟨[true, false, false, true, true, false], [], [true, false, false]⟩, ⟨[true, false, false, true, true, false], [], [true, false]⟩,
   421253829185740, [
    (.fR, 10)]⟩
private def e147 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], []⟩, ⟨[false, false, false, false, true, true], [], [true]⟩,
   1562790277003268, [
    (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 8), (.t2, 7),
    (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7),
    (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 9)]⟩
private def e148 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [false]⟩, ⟨[false, false, false, false, true, true], [], [true]⟩,
   1369944423280768, [
    (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 9), (.f2, 8),
    (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 9)]⟩
private def e149 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [true]⟩, ⟨[false, true, true, true, false, false], [], [false, true]⟩,
   60878212912381, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 9),
    (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 10),
    (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3),
    (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e150 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [false, false]⟩, ⟨[true, false, false, true, true, true], [], [false]⟩,
   642815806778606, [
    (.fR, 9)]⟩
private def e151 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [false, true]⟩, ⟨[false, false, false, false, true, true], [], [true, false]⟩,
   124905344988853, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0)]⟩
private def e152 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [false, true]⟩, ⟨[false, false, false, false, true, true], [], [true]⟩,
   346957434029843, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 9)]⟩
private def e153 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [true, false]⟩, ⟨[false, false, false, false, true, true], [], [true, false, true]⟩,
   296348484196887, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0)]⟩
private def e154 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [true, true]⟩, ⟨[true, true, false, true, true, true], [], [true, true, false]⟩,
   1188535382059826, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5),
    (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 12), (.f2, 11), (.f1, 10), (.t0, 9), (.t1, 8),
    (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 12), (.tR, 11),
    (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 12), (.f2, 11), (.t1, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4),
    (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 12), (.fR, 11)]⟩
private def e155 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [true, true]⟩, ⟨[true, true, false, true, true, true], [], [true, true]⟩,
   588059540089188, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5),
    (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 12), (.f2, 11), (.f1, 10), (.t0, 9), (.t1, 8),
    (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 12), (.tR, 11),
    (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 12), (.f2, 11), (.t1, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4),
    (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 12), (.fR, 11), (.fR, 10)]⟩
private def e156 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [false, false, true]⟩, ⟨[false, false, false, false, true, true], [], [false, false, true]⟩,
   276897462970758, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3),
    (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.t0, 6), (.f1, 5),
    (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11)]⟩
private def e157 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [true, false, true]⟩, ⟨[false, false, false, false, true, true], [], [true, false, true]⟩,
   730510359681449, [
    (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3),
    (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e158 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [true, false, true]⟩, ⟨[false, true, true, true, false, false], [], [false, true]⟩,
   3729134578944863, [
    (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3),
    (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5),
    (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7),
    (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e159 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [true, true, false]⟩, ⟨[true, false, false, true, true, true], [], [true, true]⟩,
   849311527564286, [
    (.fR, 10)]⟩
private def e160 : PadEdge :=
  ⟨⟨[true, false, true, false, false, false], [], [true, false]⟩, ⟨[true, false, true, false, false, false], [], [true]⟩,
   42187994380713, [
    (.fR, 9)]⟩
private def e161 : PadEdge :=
  ⟨⟨[true, false, true, false, false, false], [], [false, false, false]⟩, ⟨[true, false, true, false, false, false], [], [false, false]⟩,
   146122478220700, [
    (.fR, 10)]⟩
private def e162 : PadEdge :=
  ⟨⟨[true, false, true, false, false, false], [], [false, true, false]⟩, ⟨[true, false, true, false, false, false], [], [false, true]⟩,
   434633850053564, [
    (.fR, 10)]⟩
private def e163 : PadEdge :=
  ⟨⟨[true, false, true, false, false, true], [], []⟩, ⟨[false, true, true, true, true, false], [], [true, false]⟩,
   3491690730539356, [
    (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 8), (.tR, 7),
    (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6),
    (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5),
    (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5),
    (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e164 : PadEdge :=
  ⟨⟨[true, false, true, false, false, true], [], [true, true]⟩, ⟨[false, true, true, true, true, false], [], [false, false, true]⟩,
   490806604320280, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5),
    (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7),
    (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11)]⟩
private def e165 : PadEdge :=
  ⟨⟨[true, false, true, false, true, false], [], [false]⟩, ⟨[true, false, true, false, true, false], [], []⟩,
   350527228479314, [
    (.fR, 8)]⟩
private def e166 : PadEdge :=
  ⟨⟨[true, false, true, false, true, false], [], [true, true]⟩, ⟨[false, true, true, true, true, true], [], [false, true]⟩,
   1501614473964124, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4),
    (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5),
    (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e167 : PadEdge :=
  ⟨⟨[true, false, true, false, true, false], [], [true, true, false]⟩, ⟨[false, false, false, true, true, false], [], [false, true, false]⟩,
   1470522376187834, [
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.f1, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e168 : PadEdge :=
  ⟨⟨[true, false, true, false, true, true], [], []⟩, ⟨[false, false, false, true, true, true], [], [false]⟩,
   817709735088288, [
    (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 8), (.f2, 7),
    (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 9), (.tR, 8), (.f2, 7),
    (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e169 : PadEdge :=
  ⟨⟨[true, false, true, false, true, true], [], []⟩, ⟨[false, false, false, true, true, true], [], []⟩,
   411153369249614, [
    (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 8), (.f2, 7),
    (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 9), (.tR, 8), (.f2, 7),
    (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 8)]⟩
private def e170 : PadEdge :=
  ⟨⟨[true, false, true, false, true, true], [], [false]⟩, ⟨[false, false, false, true, true, true], [], []⟩,
   894507371980808, [
    (.fR, 8), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 8),
    (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 9), (.tR, 8),
    (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 8)]⟩
private def e171 : PadEdge :=
  ⟨⟨[true, false, true, false, true, true], [], [true]⟩, ⟨[false, false, false, true, true, true], [], [false, false]⟩,
   331813126640122, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 9),
    (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 10),
    (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.fR, 10)]⟩
private def e172 : PadEdge :=
  ⟨⟨[true, false, true, false, true, true], [], [true]⟩, ⟨[false, false, false, true, true, true], [], [false]⟩,
   1557786781789164, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 9),
    (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 10),
    (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.fR, 10), (.fR, 9)]⟩
private def e173 : PadEdge :=
  ⟨⟨[true, false, true, false, true, true], [], [false, false]⟩, ⟨[false, false, false, true, true, true], [], [false]⟩,
   642815806778606, [
    (.fR, 9), (.fR, 8), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 9),
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e174 : PadEdge :=
  ⟨⟨[true, false, true, true, false, false], [], [false, false, true]⟩, ⟨[false, false, false, true, true, true], [], [false, true, true]⟩,
   1094803186056710, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3),
    (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5),
    (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e175 : PadEdge :=
  ⟨⟨[true, false, true, true, false, false], [], [false, false, true]⟩, ⟨[true, false, false, false, false, false], [], [false, true, true]⟩,
   332278311261626, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3),
    (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5),
    (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6),
    (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8),
    (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11)]⟩
private def e176 : PadEdge :=
  ⟨⟨[true, false, true, true, false, false], [], [false, true, false]⟩, ⟨[true, false, true, true, false, false], [], [false, true]⟩,
   47208493313919, [
    (.fR, 10)]⟩
private def e177 : PadEdge :=
  ⟨⟨[true, false, true, true, false, true], [], [true]⟩, ⟨[false, false, true, false, false, false], [], [true, true]⟩,
   380663214720776, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 9),
    (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 10),
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e178 : PadEdge :=
  ⟨⟨[true, false, true, true, false, true], [], [true, true]⟩, ⟨[false, false, true, false, false, false], [], [true, true]⟩,
   578553681801446, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10)]⟩
private def e179 : PadEdge :=
  ⟨⟨[true, false, true, true, false, true], [], [true, true]⟩, ⟨[true, false, false, false, true, false], [], [false, false, false]⟩,
   783481528174974, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5),
    (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.t1, 6),
    (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e180 : PadEdge :=
  ⟨⟨[true, false, true, true, false, true], [], [false, true, false]⟩, ⟨[true, false, true, true, false, true], [], [false, true]⟩,
   47208493313919, [
    (.fR, 10)]⟩
private def e181 : PadEdge :=
  ⟨⟨[true, false, true, true, false, true], [], [true, true, false]⟩, ⟨[true, false, true, true, false, true], [], [true, true]⟩,
   21207702328348, [
    (.fR, 10)]⟩
private def e182 : PadEdge :=
  ⟨⟨[true, false, true, true, false, true], [], [true, true, false]⟩, ⟨[false, false, true, false, false, false], [], [true, true, false]⟩,
   310605424311774, [
    (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11)]⟩
private def e183 : PadEdge :=
  ⟨⟨[true, false, true, true, true, false], [], [false, false]⟩, ⟨[true, false, true, true, true, false], [], [false]⟩,
   146122478220700, [
    (.fR, 9)]⟩
private def e184 : PadEdge :=
  ⟨⟨[true, false, true, true, true, false], [], [false, true, true]⟩, ⟨[false, false, true, false, false, true], [], [false, true, false]⟩,
   553874583065108, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3),
    (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6),
    (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e185 : PadEdge :=
  ⟨⟨[true, false, true, true, true, true], [], [false]⟩, ⟨[true, false, true, true, true, true], [], []⟩,
   95809303202606, [
    (.fR, 8)]⟩
private def e186 : PadEdge :=
  ⟨⟨[true, false, true, true, true, true], [], [false]⟩, ⟨[false, false, true, false, true, false], [], [false, true]⟩,
   1188601592259970, [
    (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 9), (.t2, 8),
    (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e187 : PadEdge :=
  ⟨⟨[true, true, false, false, false, false], [], [true]⟩, ⟨[false, false, true, false, true, true], [], [true]⟩,
   2351910380046166, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 9),
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e188 : PadEdge :=
  ⟨⟨[true, true, false, false, false, false], [], [true]⟩, ⟨[true, false, false, true, false, true], [], [false, true]⟩,
   942501489461048, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 9),
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 9), (.t2, 8),
    (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e189 : PadEdge :=
  ⟨⟨[true, true, false, false, false, false], [], [false, false]⟩, ⟨[true, true, false, false, false, false], [], []⟩,
   18757723697084, [
    (.fR, 9), (.fR, 8)]⟩
private def e190 : PadEdge :=
  ⟨⟨[true, true, false, false, false, false], [], [true, true]⟩, ⟨[false, false, true, false, true, true], [], [true]⟩,
   387816562051528, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.fR, 11), (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3),
    (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e191 : PadEdge :=
  ⟨⟨[true, true, false, false, false, true], [], [true, false]⟩, ⟨[true, true, false, false, false, true], [], [true]⟩,
   1772413308699529, [
    (.fR, 9)]⟩
private def e192 : PadEdge :=
  ⟨⟨[true, true, false, false, false, true], [], [true, true]⟩, ⟨[false, false, true, true, false, false], [], [false, false, true]⟩,
   575173497334724, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11)]⟩
private def e193 : PadEdge :=
  ⟨⟨[true, true, false, false, false, true], [], [false, false, true]⟩, ⟨[false, false, false, false, false, true], [], [false, true, true]⟩,
   233474038113682, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3),
    (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5),
    (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.t1, 7),
    (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 12), (.tR, 11), (.t2, 10),
    (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2),
    (.t1, 1), (.l2, 0), (.fR, 12), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5),
    (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8),
    (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e194 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], []⟩, ⟨[false, false, true, true, true, false], [], []⟩,
   13163989527251182, [
    (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 7), (.tR, 6),
    (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e195 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], [false]⟩, ⟨[false, false, true, true, true, false], [], []⟩,
   700449190632114, [
    (.fR, 8), (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 7),
    (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 7), (.f2, 6), (.f1, 5),
    (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e196 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], [true]⟩, ⟨[false, false, true, true, true, false], [], []⟩,
   3798409798686154, [
    (.tR, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 9),
    (.fR, 8), (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 7),
    (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e197 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], [false, false]⟩, ⟨[true, false, true, false, false, true], [], []⟩,
   477935604860822, [
    (.fR, 9), (.fR, 8), (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 7), (.f2, 6),
    (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4),
    (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2),
    (.f1, 1), (.l0, 0)]⟩
private def e198 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], [true, true]⟩, ⟨[false, false, true, true, false, true], [], [false]⟩,
   276180008613298, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 10), (.fR, 9)]⟩
private def e199 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], [true, true]⟩, ⟨[false, false, true, true, false, true], [], []⟩,
   410012148058816, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 10), (.fR, 9), (.fR, 8)]⟩
private def e200 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], [false, false, true]⟩, ⟨[false, false, true, true, false, false], [], [true]⟩,
   86524328680138, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5),
    (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 9)]⟩
private def e201 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], [false, true, false]⟩, ⟨[true, true, false, false, true, false], [], [false, true]⟩,
   15627913396366, [
    (.fR, 10)]⟩
private def e202 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], [true, true, false]⟩, ⟨[false, false, true, true, false, true], [], [false, false]⟩,
   331813126640122, [
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 10)]⟩
private def e203 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], [true, true, true]⟩, ⟨[false, false, true, true, false, true], [], [false]⟩,
   92456055378694, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 12), (.f2, 11), (.t1, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6),
    (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 12), (.fR, 11), (.fR, 10), (.fR, 9)]⟩
private def e204 : PadEdge :=
  ⟨⟨[true, true, false, false, true, true], [], [true, false]⟩, ⟨[false, false, true, true, false, true], [], [true, true]⟩,
   239283496538030, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10)]⟩
private def e205 : PadEdge :=
  ⟨⟨[true, true, false, false, true, true], [], [true, true]⟩, ⟨[true, false, false, true, true, true], [], [true, false, true]⟩,
   2218045340014300, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5),
    (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 12), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8),
    (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e206 : PadEdge :=
  ⟨⟨[true, true, false, false, true, true], [], [false, false, true]⟩, ⟨[false, false, true, true, false, true], [], [false, true, false]⟩,
   94416986627838, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5),
    (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11)]⟩
private def e207 : PadEdge :=
  ⟨⟨[true, true, false, false, true, true], [], [true, false, false]⟩, ⟨[false, false, true, true, false, true], [], [true, true, false]⟩,
   810194374994232, [
    (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2),
    (.f0, 1), (.l0, 0)]⟩
private def e208 : PadEdge :=
  ⟨⟨[true, true, false, false, true, true], [], [true, true, false]⟩, ⟨[true, false, false, true, true, true], [], [true, false, true]⟩,
   2241599598612012, [
    (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.f2, 6),
    (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 12), (.fR, 11), (.tR, 10), (.t2, 9),
    (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e209 : PadEdge :=
  ⟨⟨[true, true, false, true, false, false], [], [true]⟩, ⟨[false, false, true, true, true, false], [], [true, true]⟩,
   1797652477571162, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 9),
    (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0)]⟩
private def e210 : PadEdge :=
  ⟨⟨[true, true, false, true, false, false], [], [false, false, false]⟩, ⟨[true, true, false, true, false, false], [], [false, false]⟩,
   496693328557906, [
    (.fR, 10)]⟩
private def e211 : PadEdge :=
  ⟨⟨[true, true, false, true, false, false], [], [false, false, false]⟩, ⟨[true, true, false, true, false, false], [], [false]⟩,
   222410764367724, [
    (.fR, 10), (.fR, 9)]⟩
private def e212 : PadEdge :=
  ⟨⟨[true, true, false, true, false, true], [], [false, true, true]⟩, ⟨[true, false, true, false, false, true], [], [false, false, true]⟩,
   250809084023430, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.t0, 6),
    (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8),
    (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 11), (.tR, 10),
    (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e213 : PadEdge :=
  ⟨⟨[true, true, false, true, false, true], [], [true, false, false]⟩, ⟨[true, true, false, true, false, true], [], [true, false]⟩,
   1140513996356456, [
    (.fR, 10)]⟩
private def e214 : PadEdge :=
  ⟨⟨[true, true, false, true, true, false], [], [false]⟩, ⟨[true, true, false, true, true, false], [], []⟩,
   300529902294852, [
    (.fR, 8)]⟩
private def e215 : PadEdge :=
  ⟨⟨[true, true, false, true, true, false], [], [true]⟩, ⟨[false, true, false, false, false, true], [], []⟩,
   386877869577770, [
    (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 9),
    (.fR, 8), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 8),
    (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e216 : PadEdge :=
  ⟨⟨[true, true, false, true, true, false], [], [true, false]⟩, ⟨[true, true, false, true, true, false], [], [true]⟩,
   421253829185740, [
    (.fR, 9)]⟩
private def e217 : PadEdge :=
  ⟨⟨[true, true, false, true, true, false], [], [true, true]⟩, ⟨[false, true, false, false, false, false], [], [false, true, true]⟩,
   1111782267055408, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e218 : PadEdge :=
  ⟨⟨[true, true, false, true, true, false], [], [true, true]⟩, ⟨[true, false, true, false, true, false], [], [true, false]⟩,
   167093339369566, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4),
    (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.f0, 6),
    (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.fR, 10)]⟩
private def e219 : PadEdge :=
  ⟨⟨[true, true, false, true, true, false], [], [false, false, true]⟩, ⟨[false, true, false, false, false, false], [], [false]⟩,
   379941912266028, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 11), (.fR, 10), (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.f2, 5),
    (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e220 : PadEdge :=
  ⟨⟨[true, true, false, true, true, false], [], [false, true, false]⟩, ⟨[true, true, false, true, true, false], [], [false, true]⟩,
   31580579917553, [
    (.fR, 10)]⟩
private def e221 : PadEdge :=
  ⟨⟨[true, true, false, true, true, true], [], [false]⟩, ⟨[true, true, false, true, true, true], [], []⟩,
   332277467810112, [
    (.fR, 8)]⟩
private def e222 : PadEdge :=
  ⟨⟨[true, true, false, true, true, true], [], [false, true]⟩, ⟨[false, true, false, false, false, true], [], [false]⟩,
   320507278366086, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.fR, 9)]⟩
private def e223 : PadEdge :=
  ⟨⟨[true, true, false, true, true, true], [], [true, false]⟩, ⟨[true, true, false, true, true, true], [], [true]⟩,
   340704774707368, [
    (.fR, 9)]⟩
private def e224 : PadEdge :=
  ⟨⟨[true, true, false, true, true, true], [], [true, false]⟩, ⟨[false, true, false, false, false, true], [], [false, false, true]⟩,
   216116117306302, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.l0, 0)]⟩
private def e225 : PadEdge :=
  ⟨⟨[true, true, false, true, true, true], [], [true, true, false]⟩, ⟨[true, false, true, false, true, true], [], [false, true, true]⟩,
   722270317141048, [
    (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4),
    (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6),
    (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 12), (.f2, 11), (.t1, 10), (.t2, 9),
    (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 12),
    (.fR, 11)]⟩
private def e226 : PadEdge :=
  ⟨⟨[true, true, true, false, false, false], [], []⟩, ⟨[true, true, false, false, true, false], [], []⟩,
   993778580769144, [
    (.fR, 7), (.fR, 6), (.fR, 5), (.tR, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 5), (.t2, 4),
    (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 7), (.f2, 6),
    (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e227 : PadEdge :=
  ⟨⟨[true, true, true, false, false, false], [], [false, false]⟩, ⟨[true, true, false, false, true, false], [], []⟩,
   1888557410821176, [
    (.fR, 9), (.fR, 8), (.fR, 7), (.fR, 6), (.fR, 5), (.tR, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e228 : PadEdge :=
  ⟨⟨[true, true, true, false, false, false], [], [false, true]⟩, ⟨[false, true, false, false, false, true], [], [true, true]⟩,
   305021404710778, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0)]⟩
private def e229 : PadEdge :=
  ⟨⟨[true, true, true, false, false, false], [], [false, true]⟩, ⟨[true, false, true, true, false, false], [], [false, false, true]⟩,
   1023281056959392, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2),
    (.t0, 1), (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3),
    (.f2, 2), (.f1, 1), (.l0, 0)]⟩
private def e230 : PadEdge :=
  ⟨⟨[true, true, true, false, false, false], [], [false, false, false]⟩, ⟨[true, true, true, false, false, false], [], [false, false]⟩,
   442042208796984, [
    (.fR, 10)]⟩
private def e231 : PadEdge :=
  ⟨⟨[true, true, true, false, false, false], [], [false, false, true]⟩, ⟨[false, true, false, false, false, true], [], [true, false]⟩,
   236245833519782, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5),
    (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 10)]⟩
private def e232 : PadEdge :=
  ⟨⟨[true, true, true, false, false, false], [], [false, true, true]⟩, ⟨[false, true, false, false, false, true], [], [true, true]⟩,
   204617190804784, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.fR, 11), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6),
    (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e233 : PadEdge :=
  ⟨⟨[true, true, true, false, false, false], [], [true, false, false]⟩, ⟨[true, true, true, false, false, false], [], [true, false]⟩,
   162439275157046, [
    (.fR, 10)]⟩
private def e234 : PadEdge :=
  ⟨⟨[true, true, true, false, true, false], [], []⟩, ⟨[true, true, false, false, true, false], [], []⟩,
   1711192082540360, [
    (.fR, 7), (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 7), (.fR, 6),
    (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e235 : PadEdge :=
  ⟨⟨[true, true, true, false, true, false], [], [false, false, false]⟩, ⟨[true, true, true, false, true, false], [], [false, false]⟩,
   477935604860822, [
    (.fR, 10)]⟩
private def e236 : PadEdge :=
  ⟨⟨[true, true, true, false, true, true], [], []⟩, ⟨[false, true, false, true, false, false], [], [true]⟩,
   14622946202780126, [
    (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 8), (.f2, 7),
    (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 9), (.tR, 8), (.t2, 7),
    (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e237 : PadEdge :=
  ⟨⟨[true, true, true, false, true, true], [], [false, true, true]⟩, ⟨[true, false, true, true, true, false], [], [true, true, false]⟩,
   681535703521950, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6),
    (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8),
    (.f0, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 12), (.f2, 11),
    (.t1, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.fR, 12), (.fR, 11)]⟩
private def e238 : PadEdge :=
  ⟨⟨[true, true, true, true, false, false], [], [false]⟩, ⟨[true, true, true, true, false, false], [], []⟩,
   1008067724669526, [
    (.fR, 8)]⟩
private def e239 : PadEdge :=
  ⟨⟨[true, true, true, true, false, false], [], [false, false]⟩, ⟨[true, true, true, true, false, false], [], []⟩,
   404424869787818, [
    (.fR, 9), (.fR, 8)]⟩
private def e240 : PadEdge :=
  ⟨⟨[true, true, true, true, false, false], [], [false, false]⟩, ⟨[true, true, false, false, true, false], [], [true]⟩,
   92268458770088, [
    (.fR, 9), (.fR, 8), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.tR, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 7), (.t2, 6), (.t2, 5),
    (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.l0, 0)]⟩
private def e241 : PadEdge :=
  ⟨⟨[true, true, true, true, false, false], [], [true, false]⟩, ⟨[true, true, true, true, false, false], [], [true]⟩,
   83418333149109, [
    (.fR, 9)]⟩
private def e242 : PadEdge :=
  ⟨⟨[true, true, true, true, false, true], [], []⟩, ⟨[true, true, false, false, true, false], [], [true]⟩,
   5176602406836264, [
    (.tR, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 8), (.fR, 7),
    (.tR, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 7), (.t2, 6), (.t2, 5),
    (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.l0, 0)]⟩
private def e243 : PadEdge :=
  ⟨⟨[true, true, true, true, false, true], [], [false]⟩, ⟨[true, true, true, true, false, true], [], []⟩,
   1037867936842008, [
    (.fR, 8)]⟩
private def e244 : PadEdge :=
  ⟨⟨[true, true, true, true, false, true], [], [true]⟩, ⟨[false, true, false, true, true, false], [], [false, true]⟩,
   398421637929354, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 9),
    (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 10),
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e245 : PadEdge :=
  ⟨⟨[true, true, true, true, false, true], [], [true]⟩, ⟨[true, true, false, false, false, true], [], [false, true]⟩,
   507391542743480, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 9),
    (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 10),
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0)]⟩
private def e246 : PadEdge :=
  ⟨⟨[true, true, true, true, false, true], [], [false, true]⟩, ⟨[true, true, false, false, true, false], [], [true]⟩,
   622731073767762, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.fR, 10), (.fR, 9), (.fR, 8), (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 7),
    (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 8), (.t2, 7), (.f2, 6),
    (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e247 : PadEdge :=
  ⟨⟨[true, true, true, true, false, true], [], [true, true]⟩, ⟨[false, true, false, true, true, false], [], [false, true, false]⟩,
   78789073231472, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11)]⟩
private def e248 : PadEdge :=
  ⟨⟨[true, true, true, true, false, true], [], [true, false, true]⟩, ⟨[false, true, false, true, true, false], [], [false, true]⟩,
   594609196684206, [
    (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4),
    (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e249 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [true]⟩, ⟨[false, true, false, true, true, true], [], [true]⟩,
   823083779557390, [
    (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 9),
    (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0)]⟩
private def e250 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [true]⟩, ⟨[true, true, false, false, true, false], [], [true, true]⟩,
   1892334340142412, [
    (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 9),
    (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 8), (.t2, 7),
    (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7),
    (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e251 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [false, true]⟩, ⟨[false, true, false, true, true, false], [], [true, true, false]⟩,
   478381248354110, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0)]⟩
private def e252 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [false, true]⟩, ⟨[false, true, false, true, true, false], [], [true, true]⟩,
   98542522083460, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.fR, 10)]⟩
private def e253 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [false, true]⟩, ⟨[true, true, false, false, false, true], [], [true, true, false]⟩,
   642418550951896, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4),
    (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0)]⟩
private def e254 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [true, false]⟩, ⟨[true, true, true, true, true, false], [], [true]⟩,
   329923853542181, [
    (.fR, 9)]⟩
private def e255 : PadEdge :=
  ⟨⟨[true, true, true, true, true, true], [], [false]⟩, ⟨[true, true, true, true, true, true], [], []⟩,
   778465507155674, [
    (.fR, 8)]⟩
private def e256 : PadEdge :=
  ⟨⟨[true, true, true, true, true, true], [], [false, true]⟩, ⟨[true, true, false, false, true, false], [], [true, true, true]⟩,
   92456055378694, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.l0, 0)]⟩
private def e257 : PadEdge :=
  ⟨⟨[true, true, true, true, true, true], [], [false, false, true]⟩, ⟨[false, true, false, true, true, true], [], [false, true, true]⟩,
   274208651732780, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.t1, 7), (.t2, 6), (.t2, 5),
    (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11)]⟩

private def chunk0 : List PadEdge :=
  [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20]
private def chunk1 : List PadEdge :=
  [e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40]
private def chunk2 : List PadEdge :=
  [e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60]
private def chunk3 : List PadEdge :=
  [e61, e62, e63, e64, e65, e66, e67, e68, e69, e70, e71, e72, e73, e74, e75, e76, e77, e78, e79, e80]
private def chunk4 : List PadEdge :=
  [e81, e82, e83, e84, e85, e86, e87, e88, e89, e90, e91, e92, e93, e94, e95, e96, e97, e98, e99, e100]
private def chunk5 : List PadEdge :=
  [e101, e102, e103, e104, e105, e106, e107, e108, e109, e110, e111, e112, e113, e114, e115, e116, e117, e118, e119, e120]
private def chunk6 : List PadEdge :=
  [e121, e122, e123, e124, e125, e126, e127, e128, e129, e130, e131, e132, e133, e134, e135, e136, e137, e138, e139, e140]
private def chunk7 : List PadEdge :=
  [e141, e142, e143, e144, e145, e146, e147, e148, e149, e150, e151, e152, e153, e154, e155, e156, e157, e158, e159, e160]
private def chunk8 : List PadEdge :=
  [e161, e162, e163, e164, e165, e166, e167, e168, e169, e170, e171, e172, e173, e174, e175, e176, e177, e178, e179, e180]
private def chunk9 : List PadEdge :=
  [e181, e182, e183, e184, e185, e186, e187, e188, e189, e190, e191, e192, e193, e194, e195, e196, e197, e198, e199, e200]
private def chunk10 : List PadEdge :=
  [e201, e202, e203, e204, e205, e206, e207, e208, e209, e210, e211, e212, e213, e214, e215, e216, e217, e218, e219, e220]
private def chunk11 : List PadEdge :=
  [e221, e222, e223, e224, e225, e226, e227, e228, e229, e230, e231, e232, e233, e234, e235, e236, e237, e238, e239, e240]
private def chunk12 : List PadEdge :=
  [e241, e242, e243, e244, e245, e246, e247, e248, e249, e250, e251, e252, e253, e254, e255, e256, e257]

def chunks : List (List PadEdge) :=
  [[e0], chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12]
def rest : List PadEdge :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++
  chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12

theorem flatten_chunks : chunks.flatten = e0 :: rest := rfl

private theorem valid_chunk0 : chunk0.all (goodPadEdgeFor render) = true := by decide +kernel
private theorem valid_chunk1 : chunk1.all (goodPadEdgeFor render) = true := by decide +kernel
private theorem valid_chunk2 : chunk2.all (goodPadEdgeFor render) = true := by decide +kernel
private theorem valid_chunk3 : chunk3.all (goodPadEdgeFor render) = true := by decide +kernel
private theorem valid_chunk4 : chunk4.all (goodPadEdgeFor render) = true := by decide +kernel
private theorem valid_chunk5 : chunk5.all (goodPadEdgeFor render) = true := by decide +kernel
private theorem valid_chunk6 : chunk6.all (goodPadEdgeFor render) = true := by decide +kernel
private theorem valid_chunk7 : chunk7.all (goodPadEdgeFor render) = true := by decide +kernel
private theorem valid_chunk8 : chunk8.all (goodPadEdgeFor render) = true := by decide +kernel
private theorem valid_chunk9 : chunk9.all (goodPadEdgeFor render) = true := by decide +kernel
private theorem valid_chunk10 : chunk10.all (goodPadEdgeFor render) = true := by decide +kernel
private theorem valid_chunk11 : chunk11.all (goodPadEdgeFor render) = true := by decide +kernel
private theorem valid_chunk12 : chunk12.all (goodPadEdgeFor render) = true := by decide +kernel

theorem valid : (e0 :: rest).all (goodPadEdgeFor render) = true := by
  have h : (goodPadEdgeFor render) e0 = true := by decide +kernel
  simp only [rest, List.all_cons, List.all_append, h,
    valid_chunk0, valid_chunk1, valid_chunk2, valid_chunk3, valid_chunk4, valid_chunk5, valid_chunk6, valid_chunk7,
    valid_chunk8, valid_chunk9, valid_chunk10, valid_chunk11, valid_chunk12,
    Bool.and_self]

private theorem shape_chunk0 : chunk0.all (goodShape 6 0) = true := by decide +kernel
private theorem shape_chunk1 : chunk1.all (goodShape 6 0) = true := by decide +kernel
private theorem shape_chunk2 : chunk2.all (goodShape 6 0) = true := by decide +kernel
private theorem shape_chunk3 : chunk3.all (goodShape 6 0) = true := by decide +kernel
private theorem shape_chunk4 : chunk4.all (goodShape 6 0) = true := by decide +kernel
private theorem shape_chunk5 : chunk5.all (goodShape 6 0) = true := by decide +kernel
private theorem shape_chunk6 : chunk6.all (goodShape 6 0) = true := by decide +kernel
private theorem shape_chunk7 : chunk7.all (goodShape 6 0) = true := by decide +kernel
private theorem shape_chunk8 : chunk8.all (goodShape 6 0) = true := by decide +kernel
private theorem shape_chunk9 : chunk9.all (goodShape 6 0) = true := by decide +kernel
private theorem shape_chunk10 : chunk10.all (goodShape 6 0) = true := by decide +kernel
private theorem shape_chunk11 : chunk11.all (goodShape 6 0) = true := by decide +kernel
private theorem shape_chunk12 : chunk12.all (goodShape 6 0) = true := by decide +kernel

theorem shape : (e0 :: rest).all (goodShape 6 0) = true := by
  have h : (goodShape 6 0) e0 = true := by decide +kernel
  simp only [rest, List.all_cons, List.all_append, h,
    shape_chunk0, shape_chunk1, shape_chunk2, shape_chunk3, shape_chunk4, shape_chunk5, shape_chunk6, shape_chunk7,
    shape_chunk8, shape_chunk9, shape_chunk10, shape_chunk11, shape_chunk12,
    Bool.and_self]

def pos : Rule → ℕ
  | .tR => 9
  | .t2 => 8
  | .f2 => 6
  | .f1 => 5
  | .f0 => 4
  | .t0 => 1
  | .l1 => 0
  | .t1 => 7
  | .l0 => 0
  | .l2 => 0
  | .fR => 11

theorem uses (r : Rule) : (r, pos r) ∈ e0.path := by cases r <;> decide

theorem positive : 0 < e0.weight := by decide +kernel

end LogicUnity.Lanes.AstraC4.SinkLeftBinaryOneRoutes
