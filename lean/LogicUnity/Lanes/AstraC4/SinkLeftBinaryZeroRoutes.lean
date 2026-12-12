import LogicUnity.Lanes.AstraC3.PaddedMoment

/-! Weighted derivations with fixed left binary zero, six variable
prefix bits, and tails of length at most three. Route zero uses every rule. -/

namespace LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def render (e : PadPoint) : List Sym :=
  [.lmark] ++ [.f] ++ binWord e.prefixBits ++ binWord e.tailBits ++ [.rmark]

def e0 : PadEdge :=
  ⟨⟨[false, false, false, false, false, false], [], [true]⟩, ⟨[true, false, false, true, false, false], [], []⟩,
   107708163388009976, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 8),
    (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 8), (.tR, 7),
    (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 7), (.tR, 6), (.f2, 5),
    (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e1 : PadEdge :=
  ⟨⟨[false, false, false, false, false, false], [], [false, true]⟩, ⟨[false, true, false, false, false, false], [], [true, false]⟩,
   18514284481556498, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0)]⟩
private def e2 : PadEdge :=
  ⟨⟨[false, false, false, false, false, false], [], [false, true]⟩, ⟨[false, true, false, false, false, false], [], [true]⟩,
   31044966030433152, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.fR, 9)]⟩
private def e3 : PadEdge :=
  ⟨⟨[false, false, false, false, false, false], [], [true, false]⟩, ⟨[false, false, false, false, false, false], [], [true]⟩,
   26802109235971479, [
    (.fR, 9)]⟩
private def e4 : PadEdge :=
  ⟨⟨[false, false, false, false, false, false], [], [false, true, false]⟩, ⟨[false, true, false, false, false, false], [], [true]⟩,
   9422109049302060, [
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.fR, 9)]⟩
private def e5 : PadEdge :=
  ⟨⟨[false, false, false, false, false, true], [], []⟩, ⟨[true, true, true, true, false, false], [], []⟩,
   5461585822020894, [
    (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 7), (.tR, 6),
    (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4),
    (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 6), (.f2, 5),
    (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e6 : PadEdge :=
  ⟨⟨[false, false, false, false, false, true], [], [true]⟩, ⟨[false, true, false, false, true, false], [], [false, false]⟩,
   7074157850887094, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 8),
    (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0)]⟩
private def e7 : PadEdge :=
  ⟨⟨[false, false, false, false, false, true], [], [true]⟩, ⟨[true, true, true, true, false, false], [], []⟩,
   20558849751508010, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 8),
    (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 9), (.fR, 8),
    (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 6), (.tR, 5),
    (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2),
    (.f1, 1), (.l0, 0), (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e8 : PadEdge :=
  ⟨⟨[false, false, false, false, false, true], [], [false, false, true]⟩, ⟨[false, true, false, false, false, true], [], [false, true, true]⟩,
   893807574820408, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2),
    (.t0, 1), (.l1, 0)]⟩
private def e9 : PadEdge :=
  ⟨⟨[false, false, false, false, false, true], [], [false, false, true]⟩, ⟨[true, false, false, false, true, true], [], [true, false, true]⟩,
   17835830020937004, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2),
    (.t0, 1), (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.t0, 4),
    (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 11)]⟩
private def e10 : PadEdge :=
  ⟨⟨[false, false, false, false, true, false], [], [false, true]⟩, ⟨[false, true, false, false, true, false], [], [true, true]⟩,
   28419046437839672, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0)]⟩
private def e11 : PadEdge :=
  ⟨⟨[false, false, false, false, true, false], [], [false, true]⟩, ⟨[true, false, false, true, false, true], [], [false, true, false]⟩,
   357228851340540, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e12 : PadEdge :=
  ⟨⟨[false, false, false, false, true, false], [], [true, false]⟩, ⟨[false, false, false, false, true, false], [], [true]⟩,
   12084600283804321, [
    (.fR, 9)]⟩
private def e13 : PadEdge :=
  ⟨⟨[false, false, false, false, true, false], [], [true, true]⟩, ⟨[false, true, false, false, true, true], [], [false, true]⟩,
   17780193658040170, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.fR, 10)]⟩
private def e14 : PadEdge :=
  ⟨⟨[false, false, false, false, true, false], [], [false, false, true]⟩, ⟨[false, true, false, false, true, false], [], [true]⟩,
   11853838013867544, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2),
    (.t0, 1), (.l1, 0), (.fR, 10), (.fR, 9)]⟩
private def e15 : PadEdge :=
  ⟨⟨[false, false, false, false, true, false], [], [true, true, false]⟩, ⟨[false, true, false, false, true, true], [], [false, true, false]⟩,
   21981621313651586, [
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1),
    (.l1, 0)]⟩
private def e16 : PadEdge :=
  ⟨⟨[false, false, false, false, true, false], [], [true, true, false]⟩, ⟨[false, true, false, false, true, true], [], [false, true]⟩,
   998276213595484, [
    (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.fR, 10)]⟩
private def e17 : PadEdge :=
  ⟨⟨[false, false, false, false, true, false], [], [true, true, true]⟩, ⟨[true, false, false, true, true, false], [], []⟩,
   13521243221380070, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2),
    (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4),
    (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.fR, 9), (.fR, 8), (.tR, 7), (.f2, 6),
    (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 8)]⟩
private def e18 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], [true]⟩, ⟨[true, false, false, true, true, true], [], []⟩,
   585150836506783994, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 9), (.f2, 8),
    (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 9), (.tR, 8),
    (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 9), (.fR, 8)]⟩
private def e19 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], [false, false]⟩, ⟨[false, false, false, false, true, true], [], []⟩,
   15527334024357543, [
    (.fR, 9), (.fR, 8)]⟩
private def e20 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], [false, true, false]⟩, ⟨[false, false, false, false, true, true], [], [false, true]⟩,
   13355664922781650, [
    (.fR, 10)]⟩
private def e21 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], [false, true, true]⟩, ⟨[false, true, false, false, true, true], [], [true, true, true]⟩,
   870922086888962, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2),
    (.t0, 1), (.l1, 0), (.fR, 11)]⟩
private def e22 : PadEdge :=
  ⟨⟨[false, false, false, false, true, true], [], [true, true, false]⟩, ⟨[false, false, false, false, true, true], [], [true, true]⟩,
   12283778452520514, [
    (.fR, 10)]⟩
private def e23 : PadEdge :=
  ⟨⟨[false, false, false, true, false, false], [], [true]⟩, ⟨[true, false, true, false, false, false], [], [true, false]⟩,
   51728736702947326, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 8),
    (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 8), (.t2, 7),
    (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6),
    (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e24 : PadEdge :=
  ⟨⟨[false, false, false, true, false, false], [], [false, true]⟩, ⟨[false, true, false, true, false, true], [], []⟩,
   2498576774851524, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.fR, 9), (.fR, 8)]⟩
private def e25 : PadEdge :=
  ⟨⟨[false, false, false, true, false, false], [], [true, false]⟩, ⟨[false, false, false, true, false, false], [], [true]⟩,
   58923142571890209, [
    (.fR, 9)]⟩
private def e26 : PadEdge :=
  ⟨⟨[false, false, false, true, false, false], [], [true, false]⟩, ⟨[false, true, false, true, false, true], [], [true]⟩,
   384927290696956, [
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0)]⟩
private def e27 : PadEdge :=
  ⟨⟨[false, false, false, true, false, false], [], [true, true]⟩, ⟨[true, false, true, false, false, false], [], [true, false]⟩,
   28961360500936960, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e28 : PadEdge :=
  ⟨⟨[false, false, false, true, false, false], [], [false, false, true]⟩, ⟨[true, false, false, true, true, true], [], [true, false]⟩,
   31462504472169816, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2),
    (.t0, 1), (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3),
    (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 10)]⟩
private def e29 : PadEdge :=
  ⟨⟨[false, false, false, true, false, false], [], [true, true, true]⟩, ⟨[true, true, true, true, false, true], [], [true, false]⟩,
   19846403788625624, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2),
    (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4),
    (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6),
    (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8),
    (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.fR, 10),
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e30 : PadEdge :=
  ⟨⟨[false, false, false, true, false, true], [], [true]⟩, ⟨[true, false, true, false, true, false], [], []⟩,
   35961497084377600, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 8),
    (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 9), (.tR, 8),
    (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 8), (.fR, 7),
    (.tR, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e31 : PadEdge :=
  ⟨⟨[false, false, false, true, false, true], [], [false, true, true]⟩, ⟨[false, true, false, true, true, false], [], [false, false, true]⟩,
   11956106024138092, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2),
    (.t0, 1), (.l1, 0), (.fR, 11)]⟩
private def e32 : PadEdge :=
  ⟨⟨[false, false, false, true, true, false], [], [true, false]⟩, ⟨[false, false, false, true, true, false], [], [true]⟩,
   17078364146730773, [
    (.fR, 9)]⟩
private def e33 : PadEdge :=
  ⟨⟨[false, false, false, true, true, false], [], [false, false, true]⟩, ⟨[false, true, false, true, true, true], [], [false]⟩,
   1783014668124336, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2),
    (.t0, 1), (.l1, 0), (.fR, 10), (.fR, 9)]⟩
private def e34 : PadEdge :=
  ⟨⟨[false, false, false, true, true, true], [], []⟩, ⟨[false, true, true, false, false, false], [], [true]⟩,
   25166220576097002, [
    (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 7), (.t2, 6),
    (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e35 : PadEdge :=
  ⟨⟨[false, false, false, true, true, true], [], [false]⟩, ⟨[false, false, false, true, true, true], [], []⟩,
   4909490720138370, [
    (.fR, 8)]⟩
private def e36 : PadEdge :=
  ⟨⟨[false, false, false, true, true, true], [], [true]⟩, ⟨[false, true, true, false, false, false], [], [true, true]⟩,
   7979808818496610, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e37 : PadEdge :=
  ⟨⟨[false, false, false, true, true, true], [], [true, false]⟩, ⟨[false, true, true, false, false, false], [], [true, true]⟩,
   31154627165645256, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e38 : PadEdge :=
  ⟨⟨[false, false, false, true, true, true], [], [true, true]⟩, ⟨[false, true, true, false, false, false], [], [true, true, true]⟩,
   5087695798385998, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e39 : PadEdge :=
  ⟨⟨[false, false, false, true, true, true], [], [false, true, true]⟩, ⟨[true, false, true, false, true, true], [], [true, false, false]⟩,
   7345998203963640, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2),
    (.t0, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4),
    (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.t0, 5),
    (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 11)]⟩
private def e40 : PadEdge :=
  ⟨⟨[false, false, true, false, false, false], [], [false, false, true]⟩, ⟨[false, true, true, false, false, true], [], [false, true, false]⟩,
   4416779763495950, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2),
    (.t0, 1), (.l1, 0)]⟩
private def e41 : PadEdge :=
  ⟨⟨[false, false, true, false, false, false], [], [false, false, true]⟩, ⟨[true, false, true, true, false, true], [], []⟩,
   3833053639999390, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2),
    (.t0, 1), (.l1, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3),
    (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 9), (.fR, 8), (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.f1, 3),
    (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e42 : PadEdge :=
  ⟨⟨[false, false, true, false, false, false], [], [true, true, true]⟩, ⟨[true, false, true, true, false, true], [], [false, true, true]⟩,
   12650321134491108, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.t0, 4),
    (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6),
    (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 11)]⟩
private def e43 : PadEdge :=
  ⟨⟨[false, false, true, false, false, true], [], []⟩, ⟨[true, false, true, true, true, true], [], [false]⟩,
   37441659373453406, [
    (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 7), (.tR, 6),
    (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4),
    (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2),
    (.t1, 1), (.l2, 0)]⟩
private def e44 : PadEdge :=
  ⟨⟨[false, false, true, false, false, true], [], []⟩, ⟨[false, false, false, false, true, true], [], [true]⟩,
   605700040133061438, [
    (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 7), (.tR, 6),
    (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4),
    (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2),
    (.t1, 1), (.l2, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0)]⟩
private def e45 : PadEdge :=
  ⟨⟨[false, false, true, false, false, true], [], [false, false, true]⟩, ⟨[true, false, true, true, false, true], [], [true, true, false]⟩,
   14393228225338916, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.t0, 1), (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3),
    (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4),
    (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 11)]⟩
private def e46 : PadEdge :=
  ⟨⟨[false, false, true, false, true, false], [], [true, false]⟩, ⟨[false, false, true, false, true, false], [], [true]⟩,
   17310716370689445, [
    (.fR, 9)]⟩
private def e47 : PadEdge :=
  ⟨⟨[false, false, true, false, true, false], [], [true, true]⟩, ⟨[false, true, true, true, false, false], [], [false, true, false]⟩,
   16125705503437420, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e48 : PadEdge :=
  ⟨⟨[false, false, true, false, true, false], [], [false, true, false]⟩, ⟨[true, false, true, true, true, true], [], [false, true, true]⟩,
   77791608257867694, [
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1),
    (.l2, 0)]⟩
private def e49 : PadEdge :=
  ⟨⟨[false, false, true, false, true, false], [], [false, true, true]⟩, ⟨[true, false, true, true, true, true], [], [false, true, true]⟩,
   8285280120249448, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.t0, 1), (.l1, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4),
    (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4),
    (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e50 : PadEdge :=
  ⟨⟨[false, false, true, false, true, true], [], []⟩, ⟨[false, true, true, true, false, true], [], [false]⟩,
   4909490720138370, [
    (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 7), (.f2, 6),
    (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e51 : PadEdge :=
  ⟨⟨[false, false, true, false, true, true], [], []⟩, ⟨[false, true, true, true, false, true], [], []⟩,
   32042986256563288, [
    (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 7), (.f2, 6),
    (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 8)]⟩
private def e52 : PadEdge :=
  ⟨⟨[false, false, true, false, true, true], [], [true]⟩, ⟨[false, true, true, true, false, true], [], [false, true]⟩,
   29984391009089396, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e53 : PadEdge :=
  ⟨⟨[false, false, true, false, true, true], [], [true, true, true]⟩, ⟨[false, false, false, true, false, false], [], [true, true, true]⟩,
   7196082654134516, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2),
    (.t0, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4),
    (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6),
    (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 12), (.f2, 11), (.t1, 10), (.f2, 9),
    (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 13),
    (.fR, 12), (.fR, 11)]⟩
private def e54 : PadEdge :=
  ⟨⟨[false, false, true, true, false, false], [], [false, true]⟩, ⟨[false, true, true, true, true, false], [], []⟩,
   7441413381967540, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.fR, 9), (.fR, 8)]⟩
private def e55 : PadEdge :=
  ⟨⟨[false, false, true, true, false, false], [], [false, true, false]⟩, ⟨[false, true, true, true, true, false], [], [false]⟩,
   156464384207882, [
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.fR, 9)]⟩
private def e56 : PadEdge :=
  ⟨⟨[false, false, true, true, false, false], [], [true, false, false]⟩, ⟨[false, false, true, true, false, false], [], [true, false]⟩,
   18734584060719659, [
    (.fR, 10)]⟩
private def e57 : PadEdge :=
  ⟨⟨[false, false, true, true, false, false], [], [true, false, false]⟩, ⟨[false, false, true, true, false, false], [], [true]⟩,
   15613475085438193, [
    (.fR, 10), (.fR, 9)]⟩
private def e58 : PadEdge :=
  ⟨⟨[false, false, true, true, false, true], [], [true]⟩, ⟨[true, true, false, false, true, true], [], [true, true]⟩,
   177702959982360688, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 8),
    (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 9), (.tR, 8),
    (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 8), (.t2, 7),
    (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0)]⟩
private def e59 : PadEdge :=
  ⟨⟨[false, false, true, true, false, true], [], [true, false]⟩, ⟨[true, true, false, false, true, true], [], [true, true]⟩,
   6325160567245554, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0)]⟩
private def e60 : PadEdge :=
  ⟨⟨[false, false, true, true, false, true], [], [true, true]⟩, ⟨[true, true, false, false, true, true], [], [true, true]⟩,
   2834051543344528, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2),
    (.t2, 1), (.l2, 0)]⟩
private def e61 : PadEdge :=
  ⟨⟨[false, false, true, true, false, true], [], [true, true]⟩, ⟨[false, false, false, true, true, false], [], [true, true, true]⟩,
   15629630077128588, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2),
    (.t2, 1), (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0)]⟩
private def e62 : PadEdge :=
  ⟨⟨[false, false, true, true, false, true], [], [false, false, true]⟩, ⟨[false, true, true, true, true, false], [], [true, true, true]⟩,
   1237464768859556, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2),
    (.t0, 1), (.l1, 0)]⟩
private def e63 : PadEdge :=
  ⟨⟨[false, false, true, true, false, true], [], [false, true, true]⟩, ⟨[false, true, true, true, true, true], [], [false, false, true]⟩,
   2866488356646964, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2),
    (.t0, 1), (.l1, 0), (.fR, 11)]⟩
private def e64 : PadEdge :=
  ⟨⟨[false, false, true, true, true, false], [], [false]⟩, ⟨[false, false, true, true, true, false], [], []⟩,
   156464384207882, [
    (.fR, 8)]⟩
private def e65 : PadEdge :=
  ⟨⟨[false, false, true, true, true, false], [], [true]⟩, ⟨[true, false, false, false, false, true], [], []⟩,
   8242139117267064, [
    (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 8),
    (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e66 : PadEdge :=
  ⟨⟨[false, false, true, true, true, false], [], [false, true, true]⟩, ⟨[true, false, false, false, false, false], [], [false, true]⟩,
   763190616277980, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2),
    (.t1, 1), (.l2, 0), (.fR, 11), (.fR, 10)]⟩
private def e67 : PadEdge :=
  ⟨⟨[false, false, true, true, true, true], [], []⟩, ⟨[true, false, false, false, false, true], [], [true]⟩,
   68174846213785255, [
    (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 7), (.t2, 6),
    (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e68 : PadEdge :=
  ⟨⟨[false, false, true, true, true, true], [], [true]⟩, ⟨[true, false, false, false, false, true], [], [true, true]⟩,
   42831155304674454, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e69 : PadEdge :=
  ⟨⟨[false, false, true, true, true, true], [], [false, false]⟩, ⟨[false, false, true, true, true, true], [], [false]⟩,
   156464384207882, [
    (.fR, 9)]⟩
private def e70 : PadEdge :=
  ⟨⟨[false, false, true, true, true, true], [], [false, true]⟩, ⟨[true, false, false, false, false, true], [], [true]⟩,
   79005945328381966, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.fR, 9), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e71 : PadEdge :=
  ⟨⟨[false, false, true, true, true, true], [], [true, false]⟩, ⟨[false, false, true, true, true, true], [], [true]⟩,
   20356379928471232, [
    (.fR, 9)]⟩
private def e72 : PadEdge :=
  ⟨⟨[false, false, true, true, true, true], [], [false, true, false]⟩, ⟨[true, false, false, false, false, true], [], [true]⟩,
   4416779763495950, [
    (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.fR, 9), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.l2, 0)]⟩
private def e73 : PadEdge :=
  ⟨⟨[false, true, false, false, false, false], [], [false, true, false]⟩, ⟨[false, true, false, false, false, false], [], [false, true]⟩,
   33576329367572172, [
    (.fR, 10)]⟩
private def e74 : PadEdge :=
  ⟨⟨[false, true, false, false, false, true], [], []⟩, ⟨[true, false, false, false, false, true], [], []⟩,
   21887086606197580, [
    (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 7), (.tR, 6),
    (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 7), (.fR, 6), (.tR, 5), (.f2, 4),
    (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 5), (.tR, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e75 : PadEdge :=
  ⟨⟨[false, true, false, false, false, true], [], [false]⟩, ⟨[false, true, false, false, false, true], [], []⟩,
   4909490720138370, [
    (.fR, 8)]⟩
private def e76 : PadEdge :=
  ⟨⟨[false, true, false, false, false, true], [], [false, true]⟩, ⟨[true, false, false, true, false, false], [], []⟩,
   36062436416213786, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.fR, 9), (.fR, 8), (.fR, 7), (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e77 : PadEdge :=
  ⟨⟨[false, true, false, false, false, true], [], [true, true]⟩, ⟨[true, false, false, true, false, false], [], [false, false, true]⟩,
   8544067768226348, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e78 : PadEdge :=
  ⟨⟨[false, true, false, false, false, true], [], [false, true, false]⟩, ⟨[true, false, false, false, false, true], [], []⟩,
   31046501511613106, [
    (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.fR, 9), (.fR, 8), (.fR, 7), (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.fR, 7), (.fR, 6), (.tR, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 5),
    (.tR, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5),
    (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e79 : PadEdge :=
  ⟨⟨[false, true, false, false, true, false], [], []⟩, ⟨[true, false, false, false, false, true], [], []⟩,
   23256044086375420, [
    (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 6), (.tR, 5),
    (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2),
    (.f1, 1), (.l0, 0), (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 7),
    (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4),
    (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.l2, 0)]⟩
private def e80 : PadEdge :=
  ⟨⟨[false, true, false, false, true, false], [], [false, false]⟩, ⟨[true, false, false, false, false, true], [], []⟩,
   7074157850887094, [
    (.fR, 9), (.fR, 8), (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 6), (.t2, 5), (.f2, 4),
    (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6),
    (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e81 : PadEdge :=
  ⟨⟨[false, true, false, false, true, false], [], [false, false, true]⟩, ⟨[true, false, false, true, false, false], [], [true, false]⟩,
   11956106024138092, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2),
    (.t1, 1), (.l2, 0), (.fR, 10)]⟩
private def e82 : PadEdge :=
  ⟨⟨[false, true, false, false, true, false], [], [false, true, false]⟩, ⟨[false, true, false, false, true, false], [], [false, true]⟩,
   13199200538573768, [
    (.fR, 10)]⟩
private def e83 : PadEdge :=
  ⟨⟨[false, true, false, false, true, true], [], [true]⟩, ⟨[true, false, false, true, true, false], [], [false, true]⟩,
   16323954670012480, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e84 : PadEdge :=
  ⟨⟨[false, true, false, false, true, true], [], [true]⟩, ⟨[false, false, true, true, false, false], [], [true, false, false]⟩,
   10075520391114968, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 9), (.f2, 8),
    (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 9), (.tR, 8),
    (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 9), (.f2, 8),
    (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e85 : PadEdge :=
  ⟨⟨[false, true, false, false, true, true], [], [true, true]⟩, ⟨[true, false, false, true, true, false], [], [false, true, true]⟩,
   6652308044619300, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e86 : PadEdge :=
  ⟨⟨[false, true, false, false, true, true], [], [true, true]⟩, ⟨[false, false, true, true, false, false], [], [true, false, false]⟩,
   24272538755042884, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2),
    (.t2, 1), (.l2, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4),
    (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e87 : PadEdge :=
  ⟨⟨[false, true, false, false, true, true], [], [false, true, true]⟩, ⟨[true, false, false, true, false, true], [], [true, true, true]⟩,
   4216773711497036, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2),
    (.t1, 1), (.l2, 0), (.fR, 11)]⟩
private def e88 : PadEdge :=
  ⟨⟨[false, true, false, true, false, false], [], [true]⟩, ⟨[true, false, false, true, true, true], [], [true]⟩,
   22382530621091668, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 8),
    (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e89 : PadEdge :=
  ⟨⟨[false, true, false, true, false, false], [], [false, true]⟩, ⟨[true, false, false, true, true, true], [], []⟩,
   3825129123719342, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.fR, 9), (.fR, 8)]⟩
private def e90 : PadEdge :=
  ⟨⟨[false, true, false, true, false, false], [], [false, true, false]⟩, ⟨[true, false, false, true, true, true], [], [false, false]⟩,
   5287701850384912, [
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1),
    (.l2, 0)]⟩
private def e91 : PadEdge :=
  ⟨⟨[false, true, false, true, false, true], [], [false, true, true]⟩, ⟨[true, true, true, true, false, true], [], [false, true, false]⟩,
   1632972075630148, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.t1, 1), (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4),
    (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5),
    (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e92 : PadEdge :=
  ⟨⟨[false, true, false, true, false, true], [], [true, true, false]⟩, ⟨[false, true, false, true, false, true], [], [true, true]⟩,
   16746651540506724, [
    (.fR, 10)]⟩
private def e93 : PadEdge :=
  ⟨⟨[false, true, false, true, false, true], [], [true, true, true]⟩, ⟨[true, false, false, false, false, false], [], [false, true]⟩,
   7196082654134516, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.t1, 1), (.l2, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4),
    (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.t0, 7), (.f1, 6),
    (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 12), (.tR, 11), (.f2, 10), (.t1, 9),
    (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 12),
    (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 11), (.fR, 10)]⟩
private def e94 : PadEdge :=
  ⟨⟨[false, true, false, true, true, false], [], []⟩, ⟨[false, false, false, false, false, false], [], []⟩,
   2952713322197818, [
    (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 6), (.f2, 5),
    (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 7), (.tR, 6), (.f2, 5), (.t1, 4), (.f2, 3),
    (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e95 : PadEdge :=
  ⟨⟨[false, true, false, true, true, false], [], [false, true]⟩, ⟨[true, false, true, false, false, true], [], [false, true]⟩,
   11649367472121754, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e96 : PadEdge :=
  ⟨⟨[false, true, false, true, true, false], [], [true, true]⟩, ⟨[false, false, true, true, true, true], [], [false, true, true]⟩,
   8647874314377302, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.fR, 11)]⟩
private def e97 : PadEdge :=
  ⟨⟨[false, true, false, true, true, false], [], [false, true, true]⟩, ⟨[true, false, true, false, false, true], [], [false, true, false]⟩,
   870922086888962, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.t1, 1), (.l2, 0), (.fR, 11)]⟩
private def e98 : PadEdge :=
  ⟨⟨[false, true, false, true, true, true], [], [true]⟩, ⟨[true, false, true, false, true, false], [], [true, true]⟩,
   40776409690801946, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e99 : PadEdge :=
  ⟨⟨[false, true, false, true, true, true], [], [true, false]⟩, ⟨[false, false, false, false, false, false], [], [false, false, true]⟩,
   37446796719997516, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 9),
    (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e100 : PadEdge :=
  ⟨⟨[false, true, false, true, true, true], [], [false, false, false]⟩, ⟨[false, true, false, true, true, true], [], [false]⟩,
   3126476052014034, [
    (.fR, 10), (.fR, 9)]⟩
private def e101 : PadEdge :=
  ⟨⟨[false, true, false, true, true, true], [], [false, false, false]⟩, ⟨[false, true, false, true, true, true], [], []⟩,
   2768038246004702, [
    (.fR, 10), (.fR, 9), (.fR, 8)]⟩
private def e102 : PadEdge :=
  ⟨⟨[false, true, false, true, true, true], [], [true, true, false]⟩, ⟨[false, true, false, false, false, false], [], [false, true, false]⟩,
   22850388842169710, [
    (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.f0, 6),
    (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 12), (.fR, 11)]⟩
private def e103 : PadEdge :=
  ⟨⟨[false, true, true, false, false, false], [], [false, true]⟩, ⟨[true, false, true, false, true, true], [], [true]⟩,
   38158714304984276, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.fR, 9)]⟩
private def e104 : PadEdge :=
  ⟨⟨[false, true, true, false, false, false], [], [false, true]⟩, ⟨[false, false, false, false, false, false], [], [true, true]⟩,
   1074153255990330, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e105 : PadEdge :=
  ⟨⟨[false, true, true, false, false, false], [], [false, true, false]⟩, ⟨[false, false, false, false, false, false], [], [true, true]⟩,
   9704481613880862, [
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0)]⟩
private def e106 : PadEdge :=
  ⟨⟨[false, true, true, false, false, false], [], [false, true, true]⟩, ⟨[true, false, true, false, true, true], [], [true, false, false]⟩,
   13010381724507592, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2),
    (.t1, 1), (.l2, 0), (.fR, 11)]⟩
private def e107 : PadEdge :=
  ⟨⟨[false, true, true, false, false, true], [], [true, true]⟩, ⟨[true, false, true, true, false, true], [], [false, false, true]⟩,
   11410556124873312, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e108 : PadEdge :=
  ⟨⟨[false, true, true, false, true, false], [], [true, true]⟩, ⟨[true, false, true, true, true, false], [], [false, true, false]⟩,
   13787750060883928, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e109 : PadEdge :=
  ⟨⟨[false, true, true, false, true, false], [], [true, true]⟩, ⟨[false, false, false, false, true, false], [], [true, true, false]⟩,
   22979897527247070, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0)]⟩
private def e110 : PadEdge :=
  ⟨⟨[false, true, true, false, true, false], [], [false, false, true]⟩, ⟨[false, false, false, false, true, false], [], [false, true]⟩,
   2866488356646964, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2),
    (.t1, 1), (.l2, 0), (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3),
    (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e111 : PadEdge :=
  ⟨⟨[false, true, true, false, true, true], [], [true]⟩, ⟨[true, false, true, true, true, true], [], [false, true]⟩,
   13941145117052439, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e112 : PadEdge :=
  ⟨⟨[false, true, true, false, true, true], [], [true]⟩, ⟨[false, false, false, false, true, true], [], [true, false]⟩,
   39434854674983724, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 9), (.f2, 8),
    (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 10)]⟩
private def e113 : PadEdge :=
  ⟨⟨[false, true, true, false, true, true], [], [true, false]⟩, ⟨[true, false, true, true, true, true], [], [false, true]⟩,
   12293647544817567, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e114 : PadEdge :=
  ⟨⟨[false, true, true, true, false, false], [], [true]⟩, ⟨[false, false, false, true, false, false], [], [true, false]⟩,
   95334991357507026, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 8),
    (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 8), (.f2, 7),
    (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e115 : PadEdge :=
  ⟨⟨[false, true, true, true, false, false], [], [false, true, false]⟩, ⟨[false, true, true, true, false, false], [], [false, true]⟩,
   10324310417504086, [
    (.fR, 10)]⟩
private def e116 : PadEdge :=
  ⟨⟨[false, true, true, true, false, true], [], [true]⟩, ⟨[true, true, false, false, false, true], [], [true, false]⟩,
   36735247644850653, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 8),
    (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0)]⟩
private def e117 : PadEdge :=
  ⟨⟨[false, true, true, true, false, true], [], [true, false]⟩, ⟨[true, true, false, false, false, true], [], [true, false]⟩,
   10075309010839181, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0)]⟩
private def e118 : PadEdge :=
  ⟨⟨[false, true, true, true, false, true], [], [true, false]⟩, ⟨[false, false, false, true, false, true], [], [false, true]⟩,
   36398371790385358, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e119 : PadEdge :=
  ⟨⟨[false, true, true, true, true, false], [], [false, true, false]⟩, ⟨[false, true, true, true, true, false], [], [false, true]⟩,
   870922086888962, [
    (.fR, 10)]⟩
private def e120 : PadEdge :=
  ⟨⟨[false, true, true, true, true, true], [], []⟩, ⟨[true, true, false, false, true, true], [], [true]⟩,
   50240251504057778, [
    (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 7), (.t2, 6),
    (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0)]⟩
private def e121 : PadEdge :=
  ⟨⟨[false, true, true, true, true, true], [], []⟩, ⟨[false, true, false, true, true, true], [], [true, true]⟩,
   1047319645830786, [
    (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 7), (.t2, 6),
    (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5),
    (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5),
    (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5),
    (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 10)]⟩
private def e122 : PadEdge :=
  ⟨⟨[false, true, true, true, true, true], [], [false]⟩, ⟨[false, true, false, true, true, true], [], [true, true, false]⟩,
   5065955104346252, [
    (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 7),
    (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 8), (.t2, 7), (.t2, 6),
    (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6),
    (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6),
    (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0)]⟩
private def e123 : PadEdge :=
  ⟨⟨[false, true, true, true, true, true], [], [false, true]⟩, ⟨[false, true, false, true, true, true], [], [true, true, false]⟩,
   17784433737823458, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 9),
    (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 9),
    (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0)]⟩
private def e124 : PadEdge :=
  ⟨⟨[false, true, true, true, true, true], [], [true, false]⟩, ⟨[false, true, true, true, true, true], [], [true]⟩,
   110356276423652322, [
    (.fR, 9)]⟩
private def e125 : PadEdge :=
  ⟨⟨[false, true, true, true, true, true], [], [true, true]⟩, ⟨[true, true, false, false, true, true], [], [true, true, true]⟩,
   7562625336105110, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0)]⟩
private def e126 : PadEdge :=
  ⟨⟨[false, true, true, true, true, true], [], [false, true, true]⟩, ⟨[true, true, false, false, true, true], [], [false, true, true]⟩,
   6652308044619300, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2),
    (.t2, 1), (.l2, 0), (.fR, 11)]⟩
private def e127 : PadEdge :=
  ⟨⟨[true, false, false, false, false, false], [], [true, false]⟩, ⟨[true, false, false, false, false, false], [], [true]⟩,
   47852067790729858, [
    (.fR, 9)]⟩
private def e128 : PadEdge :=
  ⟨⟨[true, false, false, false, false, false], [], [true, true]⟩, ⟨[true, true, false, true, false, true], [], [false]⟩,
   14842684245534716, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.fR, 10), (.fR, 9)]⟩
private def e129 : PadEdge :=
  ⟨⟨[true, false, false, false, false, false], [], [true, true, false]⟩, ⟨[true, false, false, false, false, false], [], [true, true]⟩,
   1632972075630148, [
    (.fR, 10)]⟩
private def e130 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], []⟩, ⟨[false, false, true, false, false, true], [], []⟩,
   426978735871034980, [
    (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 7), (.tR, 6),
    (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4),
    (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e131 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], []⟩, ⟨[false, true, true, false, true, true], [], []⟩,
   17853187212562828, [
    (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 7), (.tR, 6),
    (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4),
    (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e132 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], [true]⟩, ⟨[false, false, true, false, false, true], [], []⟩,
   201107868989947338, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 8),
    (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 9), (.fR, 8),
    (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e133 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], [false, true]⟩, ⟨[false, true, true, false, true, true], [], []⟩,
   31869722572571130, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.fR, 8), (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 7), (.f2, 6),
    (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4),
    (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e134 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], [false, false, true]⟩, ⟨[true, true, false, true, false, true], [], [false, true, true]⟩,
   16570560240498896, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2),
    (.t2, 1), (.l2, 0)]⟩
private def e135 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], [false, false, true]⟩, ⟨[true, false, true, true, false, false], [], [false, true, true]⟩,
   1644519719581080, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2),
    (.t2, 1), (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.f0, 6), (.f0, 5),
    (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7),
    (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9),
    (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 10),
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e136 : PadEdge :=
  ⟨⟨[true, false, false, false, false, true], [], [false, true, true]⟩, ⟨[false, false, true, false, false, false], [], [false, true]⟩,
   26504861481895476, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2),
    (.t2, 1), (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4),
    (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 11), (.fR, 10)]⟩
private def e137 : PadEdge :=
  ⟨⟨[true, false, false, false, true, false], [], [false, true]⟩, ⟨[true, true, false, true, true, false], [], [true, true]⟩,
   4838697154599372, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0)]⟩
private def e138 : PadEdge :=
  ⟨⟨[true, false, false, false, true, false], [], [false, true]⟩, ⟨[false, false, true, false, false, true], [], [false, false, true]⟩,
   17856989551317040, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e139 : PadEdge :=
  ⟨⟨[true, false, false, false, true, false], [], [false, true]⟩, ⟨[false, true, true, false, true, false], [], [false, true, true]⟩,
   20357520556008026, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.t0, 1), (.l1, 0)]⟩
private def e140 : PadEdge :=
  ⟨⟨[true, false, false, false, true, false], [], [true, true, true]⟩, ⟨[false, false, true, false, false, true], [], [true, false]⟩,
   6325160567245554, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2),
    (.t2, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4),
    (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.fR, 11), (.fR, 10)]⟩
private def e141 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true]⟩, ⟨[true, true, true, false, false, false], [], [false, true]⟩,
   20710365323408286, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e142 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true]⟩, ⟨[false, false, true, false, true, false], [], [false, true]⟩,
   16111469722124768, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 9), (.f2, 8),
    (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 10)]⟩
private def e143 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true]⟩, ⟨[false, true, true, false, true, true], [], [true, true]⟩,
   1624355242492668, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 9), (.f2, 8),
    (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 10), (.tR, 9),
    (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e144 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true, false]⟩, ⟨[false, false, true, false, true, false], [], [false, true, false]⟩,
   64886251235975062, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 9),
    (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e145 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true, false]⟩, ⟨[false, false, true, false, true, false], [], [false, true]⟩,
   5446917646222484, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 9),
    (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 10)]⟩
private def e146 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true, true]⟩, ⟨[true, true, true, false, false, false], [], [false, true, true]⟩,
   14574993970740894, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e147 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true, true]⟩, ⟨[false, true, true, false, true, true], [], [true, true]⟩,
   16885809080563538, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5),
    (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e148 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true, false, true]⟩, ⟨[false, false, true, false, true, false], [], [false, true, false]⟩,
   17835830020937004, [
    (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2),
    (.t2, 1), (.l2, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0)]⟩
private def e149 : PadEdge :=
  ⟨⟨[true, false, false, false, true, true], [], [true, true, true]⟩, ⟨[false, false, false, false, true, true], [], [true, false]⟩,
   4216773711497036, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2),
    (.t2, 1), (.l2, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4),
    (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 12), (.t2, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7),
    (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 12), (.f2, 11), (.f1, 10),
    (.f0, 9), (.t0, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0),
    (.fR, 13), (.tR, 12), (.f2, 11), (.t1, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4),
    (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 12), (.fR, 11), (.fR, 10), (.fR, 9), (.tR, 8), (.t2, 7),
    (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 9), (.f2, 8), (.t1, 7),
    (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 10)]⟩
private def e150 : PadEdge :=
  ⟨⟨[true, false, false, true, false, false], [], []⟩, ⟨[true, false, false, false, false, true], [], []⟩,
   94915327886799648, [
    (.fR, 7), (.fR, 6), (.tR, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 5), (.tR, 4),
    (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4),
    (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e151 : PadEdge :=
  ⟨⟨[true, false, false, true, false, false], [], [false, true]⟩, ⟨[true, true, true, false, false, true], [], [false]⟩,
   4909490720138370, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.fR, 9)]⟩
private def e152 : PadEdge :=
  ⟨⟨[true, false, false, true, false, false], [], [false, true]⟩, ⟨[true, true, true, false, false, true], [], []⟩,
   19930593779455484, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.fR, 9), (.fR, 8)]⟩
private def e153 : PadEdge :=
  ⟨⟨[true, false, false, true, false, false], [], [true, false]⟩, ⟨[false, false, true, false, true, true], [], [false, true]⟩,
   20139407148046450, [
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e154 : PadEdge :=
  ⟨⟨[true, false, false, true, false, true], [], []⟩, ⟨[true, false, false, false, false, true], [], []⟩,
   55174078314889470, [
    (.tR, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 7), (.fR, 6),
    (.fR, 5), (.tR, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6),
    (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e155 : PadEdge :=
  ⟨⟨[true, false, false, true, false, true], [], [false, true]⟩, ⟨[true, false, false, false, false, true], [], []⟩,
   11931380986081552, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.fR, 8), (.fR, 7), (.fR, 6), (.fR, 5), (.tR, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e156 : PadEdge :=
  ⟨⟨[true, false, false, true, false, true], [], [false, true, true]⟩, ⟨[true, true, true, false, true, false], [], [false, false, true]⟩,
   16503341038638844, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2),
    (.t2, 1), (.l2, 0), (.fR, 11)]⟩
private def e157 : PadEdge :=
  ⟨⟨[true, false, false, true, true, false], [], []⟩, ⟨[true, false, false, false, false, true], [], []⟩,
   122387642516441840, [
    (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 6), (.f2, 5),
    (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3),
    (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e158 : PadEdge :=
  ⟨⟨[true, false, false, true, true, false], [], [true, false, true]⟩, ⟨[true, false, false, false, false, true], [], []⟩,
   82291068690144806, [
    (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.fR, 10), (.fR, 9), (.fR, 8), (.fR, 7), (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2),
    (.t2, 1), (.l2, 0), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4),
    (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e159 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], []⟩, ⟨[true, true, true, true, false, false], [], [true]⟩,
   140260353557673992, [
    (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 7), (.t2, 6),
    (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e160 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], []⟩, ⟨[false, false, true, true, false, true], [], [true]⟩,
   196767532129042766, [
    (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 7), (.t2, 6),
    (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5),
    (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 9)]⟩
private def e161 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], []⟩, ⟨[false, true, true, true, true, true], [], [true, false]⟩,
   188056117008135446, [
    (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 7), (.t2, 6),
    (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5),
    (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5),
    (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4),
    (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e162 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [false, false]⟩, ⟨[true, true, true, true, false, false], [], [true]⟩,
   5287701850384912, [
    (.fR, 9), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e163 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [false, true]⟩, ⟨[true, true, true, true, false, false], [], [true]⟩,
   3222706201757436, [
    (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.fR, 8), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e164 : PadEdge :=
  ⟨⟨[true, false, false, true, true, true], [], [true, true]⟩, ⟨[true, true, true, true, false, false], [], [true, true, true]⟩,
   15629630077128588, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e165 : PadEdge :=
  ⟨⟨[true, false, true, false, false, false], [], [true]⟩, ⟨[true, false, false, false, false, true], [], [true]⟩,
   67302996048264783, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 8),
    (.tR, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 8), (.fR, 7),
    (.tR, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 7), (.t2, 6), (.t2, 5),
    (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e166 : PadEdge :=
  ⟨⟨[true, false, true, false, false, false], [], [false, true]⟩, ⟨[true, true, true, true, false, true], [], [true, false]⟩,
   8234802065150504, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e167 : PadEdge :=
  ⟨⟨[true, false, true, false, false, false], [], [false, true]⟩, ⟨[false, false, true, true, true, false], [], [false, true]⟩,
   33568687261827526, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e168 : PadEdge :=
  ⟨⟨[true, false, true, false, false, false], [], [true, false]⟩, ⟨[false, false, true, true, true, true], [], []⟩,
   52614124608914111, [
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 8), (.tR, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 8),
    (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e169 : PadEdge :=
  ⟨⟨[true, false, true, false, false, false], [], [true, true]⟩, ⟨[true, true, true, true, true, false], [], [false, false]⟩,
   8248610389068910, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.fR, 10)]⟩
private def e170 : PadEdge :=
  ⟨⟨[true, false, true, false, false, false], [], [false, false, true]⟩, ⟨[true, true, true, true, false, true], [], [false, true, false]⟩,
   6278526612558708, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2),
    (.t2, 1), (.l2, 0)]⟩
private def e171 : PadEdge :=
  ⟨⟨[true, false, true, false, false, false], [], [false, true, false]⟩, ⟨[false, false, true, true, true, false], [], [false, true]⟩,
   513693235548422, [
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0)]⟩
private def e172 : PadEdge :=
  ⟨⟨[true, false, true, false, false, true], [], [true, true]⟩, ⟨[true, true, true, true, true, true], [], [false, false, true]⟩,
   15404816075065444, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e173 : PadEdge :=
  ⟨⟨[true, false, true, false, false, true], [], [true, true, true]⟩, ⟨[true, false, false, false, false, true], [], [false, true, true]⟩,
   6325160567245554, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2),
    (.t2, 1), (.l2, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4),
    (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 12), (.f2, 11), (.t1, 10), (.t2, 9), (.f2, 8), (.t1, 7),
    (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 12), (.fR, 11), (.tR, 10),
    (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.fR, 11)]⟩
private def e174 : PadEdge :=
  ⟨⟨[true, false, true, false, true, false], [], [false, true]⟩, ⟨[true, true, true, true, true, true], [], [true, true]⟩,
   7099074530925600, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0)]⟩
private def e175 : PadEdge :=
  ⟨⟨[true, false, true, false, true, false], [], [true, true, true]⟩, ⟨[true, false, false, false, true, false], [], [true, false]⟩,
   75973521086224928, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5),
    (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 12), (.fR, 11), (.fR, 10), (.tR, 9), (.f2, 8),
    (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 9), (.tR, 8),
    (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e176 : PadEdge :=
  ⟨⟨[true, false, true, false, true, true], [], []⟩, ⟨[false, false, false, false, false, false], [], [true]⟩,
   41083196523637600, [
    (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e177 : PadEdge :=
  ⟨⟨[true, false, true, false, true, true], [], [false]⟩, ⟨[false, false, false, false, false, false], [], [true]⟩,
   4909490720138370, [
    (.fR, 8), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e178 : PadEdge :=
  ⟨⟨[true, false, true, false, true, true], [], [true, true]⟩, ⟨[false, false, false, false, false, false], [], [true, true, true]⟩,
   16867094845988144, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e179 : PadEdge :=
  ⟨⟨[true, false, true, false, true, true], [], [true, false, false]⟩, ⟨[true, false, true, false, true, true], [], [true, false]⟩,
   20356379928471232, [
    (.fR, 10)]⟩
private def e180 : PadEdge :=
  ⟨⟨[true, false, true, true, false, false], [], [false, true]⟩, ⟨[false, false, false, false, false, true], [], [false, true, false]⟩,
   8864115730828862, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e181 : PadEdge :=
  ⟨⟨[true, false, true, true, false, false], [], [false, true]⟩, ⟨[false, false, false, false, false, true], [], [false, true]⟩,
   1831409703269960, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.fR, 10)]⟩
private def e182 : PadEdge :=
  ⟨⟨[true, false, true, true, false, false], [], [false, false, true]⟩, ⟨[false, true, false, false, false, true], [], [false, true, true]⟩,
   5132029512314604, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4),
    (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0)]⟩
private def e183 : PadEdge :=
  ⟨⟨[true, false, true, true, false, false], [], [false, true, false]⟩, ⟨[false, false, false, false, false, true], [], [false, true, false]⟩,
   8625956390869936, [
    (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0)]⟩
private def e184 : PadEdge :=
  ⟨⟨[true, false, true, true, false, true], [], [false]⟩, ⟨[true, false, true, true, false, true], [], []⟩,
   5438750650862240, [
    (.fR, 8)]⟩
private def e185 : PadEdge :=
  ⟨⟨[true, false, true, true, false, true], [], [false, true, true]⟩, ⟨[true, false, false, true, false, false], [], [true, true]⟩,
   15565218735574482, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.f2, 5),
    (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7),
    (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8),
    (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 11), (.fR, 10)]⟩
private def e186 : PadEdge :=
  ⟨⟨[true, false, true, true, false, true], [], [true, true, false]⟩, ⟨[true, false, true, true, false, true], [], [true, true]⟩,
   14393228225338916, [
    (.fR, 10)]⟩
private def e187 : PadEdge :=
  ⟨⟨[true, false, true, true, true, false], [], [false]⟩, ⟨[true, false, true, true, true, false], [], []⟩,
   5282286266654358, [
    (.fR, 8)]⟩
private def e188 : PadEdge :=
  ⟨⟨[true, false, true, true, true, false], [], [true]⟩, ⟨[false, false, false, false, true, true], [], [false, false]⟩,
   15527334024357543, [
    (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e189 : PadEdge :=
  ⟨⟨[true, false, true, true, true, false], [], [true]⟩, ⟨[false, false, false, false, true, true], [], [false]⟩,
   4909490720138370, [
    (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 9)]⟩
private def e190 : PadEdge :=
  ⟨⟨[true, false, true, true, true, false], [], [true, false]⟩, ⟨[false, false, false, false, true, true], [], []⟩,
   29499840285000389, [
    (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.fR, 9), (.fR, 8)]⟩
private def e191 : PadEdge :=
  ⟨⟨[true, false, true, true, true, false], [], [true, true]⟩, ⟨[false, false, false, false, true, true], [], [false, false, true]⟩,
   12745345347929712, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e192 : PadEdge :=
  ⟨⟨[true, false, true, true, true, false], [], [false, true, true]⟩, ⟨[false, true, false, false, true, true], [], [false, true]⟩,
   1820611019588908, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5),
    (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 10)]⟩
private def e193 : PadEdge :=
  ⟨⟨[true, false, true, true, true, false], [], [true, true, true]⟩, ⟨[true, false, false, true, true, false], [], [false, true]⟩,
   10175391596771996, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5),
    (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 12), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8),
    (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 10), (.fR, 9),
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e194 : PadEdge :=
  ⟨⟨[true, false, true, true, true, true], [], [false]⟩, ⟨[true, false, true, true, true, true], [], []⟩,
   27249882386660678, [
    (.fR, 8)]⟩
private def e195 : PadEdge :=
  ⟨⟨[true, false, true, true, true, true], [], [false, true, false]⟩, ⟨[true, false, true, true, true, true], [], [false, true]⟩,
   5876251372695072, [
    (.fR, 10)]⟩
private def e196 : PadEdge :=
  ⟨⟨[true, false, true, true, true, true], [], [false, true, true]⟩, ⟨[true, false, false, true, true, false], [], [true, false, true]⟩,
   82291068690144806, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5),
    (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7),
    (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9),
    (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 11)]⟩
private def e197 : PadEdge :=
  ⟨⟨[true, true, false, false, false, false], [], [true]⟩, ⟨[false, true, false, true, false, true], [], [true]⟩,
   52860790465264170, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 9),
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 8),
    (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0)]⟩
private def e198 : PadEdge :=
  ⟨⟨[true, true, false, false, false, false], [], [true, false]⟩, ⟨[false, true, false, true, false, true], [], [true]⟩,
   18514284481556498, [
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0)]⟩
private def e199 : PadEdge :=
  ⟨⟨[true, true, false, false, false, false], [], [true, true]⟩, ⟨[false, true, false, true, false, true], [], [true]⟩,
   15058606529677102, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.fR, 9), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2),
    (.t0, 1), (.l1, 0)]⟩
private def e200 : PadEdge :=
  ⟨⟨[true, true, false, false, false, false], [], [false, false, true]⟩, ⟨[false, false, false, true, false, false], [], [false, false, true]⟩,
   12745345347929712, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.fR, 11)]⟩
private def e201 : PadEdge :=
  ⟨⟨[true, true, false, false, false, true], [], [true, true]⟩, ⟨[false, false, false, true, false, true], [], [false, true, true]⟩,
   20867857101871828, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e202 : PadEdge :=
  ⟨⟨[true, true, false, false, false, true], [], [false, true, true]⟩, ⟨[false, true, false, true, false, true], [], [true, true, false]⟩,
   16746651540506724, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5),
    (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 11)]⟩
private def e203 : PadEdge :=
  ⟨⟨[true, true, false, false, false, true], [], [true, true, true]⟩, ⟨[true, false, true, false, false, true], [], []⟩,
   1237464768859556, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5),
    (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 12), (.f2, 11), (.t1, 10), (.f2, 9), (.f1, 8),
    (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 12), (.fR, 11),
    (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.fR, 10), (.fR, 9), (.fR, 8)]⟩
private def e204 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], []⟩, ⟨[false, false, false, true, true, false], [], []⟩,
   15658166320199998, [
    (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e205 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], [false, true]⟩, ⟨[false, false, false, true, false, true], [], [true, true]⟩,
   719943619989954, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.fR, 10)]⟩
private def e206 : PadEdge :=
  ⟨⟨[true, true, false, false, true, false], [], [true, true]⟩, ⟨[false, true, false, true, true, true], [], [false, false, false]⟩,
   5894514298018736, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2),
    (.t0, 1), (.l1, 0)]⟩
private def e207 : PadEdge :=
  ⟨⟨[true, true, false, false, true, true], [], [true]⟩, ⟨[false, false, false, true, true, false], [], [true, true]⟩,
   20586904337377802, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e208 : PadEdge :=
  ⟨⟨[true, true, false, false, true, true], [], [true, false]⟩, ⟨[false, false, false, true, true, false], [], [true, true]⟩,
   9363759935692318, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e209 : PadEdge :=
  ⟨⟨[true, true, false, false, true, true], [], [true, true]⟩, ⟨[true, false, true, false, true, false], [], [true, true, true]⟩,
   98799233817488032, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2),
    (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4),
    (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6),
    (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e210 : PadEdge :=
  ⟨⟨[true, true, false, false, true, true], [], [true, true]⟩, ⟨[false, true, false, false, false, false], [], [false, true, false]⟩,
   38634951963663202, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2),
    (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4),
    (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6),
    (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7),
    (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9),
    (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11),
    (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.fR, 12), (.fR, 11)]⟩
private def e211 : PadEdge :=
  ⟨⟨[true, true, false, false, true, true], [], [false, true, false]⟩, ⟨[true, true, false, false, true, true], [], [false, true]⟩,
   357228851340540, [
    (.fR, 10)]⟩
private def e212 : PadEdge :=
  ⟨⟨[true, true, false, true, false, false], [], [true]⟩, ⟨[false, false, false, true, true, true], [], [true, false]⟩,
   26373663189192226, [
    (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e213 : PadEdge :=
  ⟨⟨[true, true, false, true, false, false], [], [false, true]⟩, ⟨[false, false, false, true, true, true], [], [false, true, false]⟩,
   4930472999044372, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0)]⟩
private def e214 : PadEdge :=
  ⟨⟨[true, true, false, true, false, false], [], [false, true]⟩, ⟨[false, false, false, true, true, true], [], [false, true]⟩,
   10544490017621834, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.fR, 10)]⟩
private def e215 : PadEdge :=
  ⟨⟨[true, true, false, true, false, false], [], [false, false, true]⟩, ⟨[false, false, false, true, true, true], [], [false, false, true]⟩,
   891507334062168, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.fR, 11)]⟩
private def e216 : PadEdge :=
  ⟨⟨[true, true, false, true, false, false], [], [false, true, true]⟩, ⟨[false, true, true, false, false, false], [], [true]⟩,
   342635306868098, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.fR, 9), (.fR, 8), (.tR, 7), (.t2, 6), (.f2, 5),
    (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0)]⟩
private def e217 : PadEdge :=
  ⟨⟨[true, true, false, true, false, false], [], [false, true, true]⟩, ⟨[true, false, true, true, false, false], [], [false]⟩,
   5438750650862240, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3),
    (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.fR, 9), (.fR, 8), (.tR, 7), (.t2, 6), (.f2, 5),
    (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4),
    (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 8), (.tR, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3),
    (.t0, 2), (.t1, 1), (.l2, 0)]⟩
private def e218 : PadEdge :=
  ⟨⟨[true, true, false, true, false, true], [], [false]⟩, ⟨[true, true, false, true, false, true], [], []⟩,
   9933193525396346, [
    (.fR, 8)]⟩
private def e219 : PadEdge :=
  ⟨⟨[true, true, false, true, true, true], [], []⟩, ⟨[false, false, true, false, false, true], [], [true]⟩,
   44531951115571572, [
    (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e220 : PadEdge :=
  ⟨⟨[true, true, false, true, true, true], [], [false]⟩, ⟨[true, true, false, true, true, true], [], []⟩,
   4909490720138370, [
    (.fR, 8)]⟩
private def e221 : PadEdge :=
  ⟨⟨[true, true, false, true, true, true], [], [true, true]⟩, ⟨[false, false, true, false, false, true], [], [true, true, true]⟩,
   10541934278742590, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e222 : PadEdge :=
  ⟨⟨[true, true, true, false, false, false], [], [true, true, true]⟩, ⟨[false, false, false, false, true, true], [], [true, true, false]⟩,
   12283778452520514, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.f0, 6), (.f0, 5),
    (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 12), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8),
    (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.tR, 10),
    (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.fR, 11)]⟩
private def e223 : PadEdge :=
  ⟨⟨[true, true, true, false, false, true], [], [true, false]⟩, ⟨[true, true, true, false, false, true], [], [true]⟩,
   6557512791204226, [
    (.fR, 9)]⟩
private def e224 : PadEdge :=
  ⟨⟨[true, true, true, false, true, false], [], [false, true]⟩, ⟨[false, false, true, false, true, true], [], [true, true]⟩,
   12426957374940982, [
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.fR, 10)]⟩
private def e225 : PadEdge :=
  ⟨⟨[true, true, true, false, true, false], [], [true, true]⟩, ⟨[false, false, true, true, false, false], [], [false, false, true]⟩,
   6023536846376772, [
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e226 : PadEdge :=
  ⟨⟨[true, true, true, false, true, false], [], [false, true, true]⟩, ⟨[true, true, false, false, false, true], [], [false, false, true]⟩,
   13636852681991880, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5),
    (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6),
    (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7),
    (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 11)]⟩
private def e227 : PadEdge :=
  ⟨⟨[true, true, true, false, true, true], [], []⟩, ⟨[false, false, true, true, false, false], [], [true]⟩,
   13761697271954814, [
    (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e228 : PadEdge :=
  ⟨⟨[true, true, true, false, true, true], [], [true, false]⟩, ⟨[true, true, true, false, true, true], [], [true]⟩,
   18595636383975723, [
    (.fR, 9)]⟩
private def e229 : PadEdge :=
  ⟨⟨[true, true, true, false, true, true], [], [false, false, true]⟩, ⟨[false, false, true, true, false, false], [], [false, true, true]⟩,
   2572253991915956, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.fR, 11)]⟩
private def e230 : PadEdge :=
  ⟨⟨[true, true, true, true, false, false], [], []⟩, ⟨[true, true, false, true, true, false], [], []⟩,
   77828420813150836, [
    (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5),
    (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2),
    (.t1, 1), (.l2, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0)]⟩
private def e231 : PadEdge :=
  ⟨⟨[true, true, true, true, false, false], [], [false]⟩, ⟨[true, true, false, true, true, false], [], []⟩,
   5438750650862240, [
    (.fR, 8), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6),
    (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0)]⟩
private def e232 : PadEdge :=
  ⟨⟨[true, true, true, true, false, true], [], [false]⟩, ⟨[true, true, true, true, false, true], [], []⟩,
   4380230789414500, [
    (.fR, 8)]⟩
private def e233 : PadEdge :=
  ⟨⟨[true, true, true, true, false, true], [], [true]⟩, ⟨[true, false, false, false, false, false], [], [false, true]⟩,
   74435590853009861, [
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 9),
    (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 9),
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e234 : PadEdge :=
  ⟨⟨[true, true, true, true, false, true], [], [true, false]⟩, ⟨[true, false, false, false, false, false], [], [false, true]⟩,
   21860568917037197, [
    (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e235 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [true]⟩, ⟨[false, false, true, true, true, true], [], [false, false]⟩,
   156464384207882, [
    (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e236 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [true]⟩, ⟨[false, false, true, true, true, true], [], []⟩,
   29492090569121224, [
    (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 9),
    (.fR, 8)]⟩
private def e237 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [false, false]⟩, ⟨[true, true, true, true, true, false], [], [false]⟩,
   5282286266654358, [
    (.fR, 9)]⟩
private def e238 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [false, false]⟩, ⟨[true, true, true, true, true, false], [], []⟩,
   2966324122414552, [
    (.fR, 9), (.fR, 8)]⟩
private def e239 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [false, true, false]⟩, ⟨[true, true, true, true, true, false], [], [false, true]⟩,
   4648100434465570, [
    (.fR, 10)]⟩
private def e240 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [false, true, true]⟩, ⟨[true, false, false, false, false, false], [], [true, true, false]⟩,
   1632972075630148, [
    (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5),
    (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0)]⟩
private def e241 : PadEdge :=
  ⟨⟨[true, true, true, true, true, false], [], [true, true, true]⟩, ⟨[true, false, false, false, false, true], [], [false, false, true]⟩,
   9671012191853628, [
    (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5),
    (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 12), (.fR, 11)]⟩
private def e242 : PadEdge :=
  ⟨⟨[true, true, true, true, true, true], [], [false]⟩, ⟨[true, true, true, true, true, true], [], []⟩,
   372795546515988, [
    (.fR, 8)]⟩
private def e243 : PadEdge :=
  ⟨⟨[true, true, true, true, true, true], [], [true]⟩, ⟨[false, false, true, true, true, true], [], [true, true]⟩,
   20258658490880902, [
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e244 : PadEdge :=
  ⟨⟨[true, true, true, true, true, true], [], [true, true]⟩, ⟨[false, false, true, true, true, true], [], [true, true, true]⟩,
   2979308942637480, [
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0)]⟩
private def e245 : PadEdge :=
  ⟨⟨[true, true, true, true, true, true], [], [false, false, true]⟩, ⟨[true, false, false, false, false, true], [], [false, true, true]⟩,
   29335903121788332, [
    (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.f2, 4),
    (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 11)]⟩
private def e246 : PadEdge :=
  ⟨⟨[true, true, true, true, true, true], [], [false, true, false]⟩, ⟨[true, true, true, true, true, true], [], [false, true]⟩,
   2906169402382746, [
    (.fR, 10)]⟩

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
  [e241, e242, e243, e244, e245, e246]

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
  | .tR => 8
  | .f2 => 7
  | .f1 => 6
  | .f0 => 5
  | .l0 => 0
  | .fR => 8
  | .t0 => 1
  | .l1 => 0
  | .t1 => 4
  | .t2 => 3
  | .l2 => 0

theorem uses (r : Rule) : (r, pos r) ∈ e0.path := by cases r <;> decide

theorem positive : 0 < e0.weight := by decide +kernel

end LogicUnity.Lanes.AstraC4.SinkLeftBinaryZeroRoutes
