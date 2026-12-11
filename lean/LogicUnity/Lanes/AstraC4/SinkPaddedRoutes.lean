import LogicUnity.Lanes.AstraC3.PaddedMoment

/-! Weighted derivations between words with one left trit, five binary bits and a binary tail.
The first derivation contains all eleven rules. -/

namespace LogicUnity.Lanes.AstraC4.SinkPaddedRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def render (e : PadPoint) : List Sym :=
  [.lmark] ++ e.trits.map tritSym ++ binWord e.prefixBits ++ binWord e.tailBits ++ [.rmark]

private def good (e : PadEdge) : Bool :=
  runDerivation e.path (render e.src) == some (render e.dst)

def e0 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [0], [true, true, true]⟩, ⟨[true, false, false, false, true], [1], [false, true, false]⟩,
   284172208253704164843344929427454, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3),
    (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.f0, 6), (.t0, 5),
    (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8),
    (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10),
    (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.fR, 10)]⟩
private def e1 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [0], [false, true, false]⟩, ⟨[false, false, false, false, false], [0], [false, true]⟩,
   1441815659792842603333560602576694, [
    (.fR, 9)]⟩
private def e2 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [0], [false, true, false]⟩, ⟨[true, false, false, false, false], [1], [true, false]⟩,
   382810589090858690798138476456020, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1)]⟩
private def e3 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [0], [false, true, true]⟩, ⟨[true, false, false, false, false], [1], [true, false, true]⟩,
   459323536242893060576360770959294, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1)]⟩
private def e4 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [0], [true, false, false]⟩, ⟨[false, false, false, false, false], [0], [true, false]⟩,
   94503708860525543817848987189286, [
    (.fR, 9)]⟩
private def e5 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [0], [true, true, true]⟩, ⟨[true, false, false, false, true], [1], [false, true, true]⟩,
   978483318674784556201520305791402, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1)]⟩
private def e6 : PadEdge :=
  ⟨⟨[false, false, false, false, true], [0], []⟩, ⟨[true, false, false, true, false], [1], []⟩,
   141799944372136199005697429213310, [
    (.l0, 0), (.tR, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1)]⟩
private def e7 : PadEdge :=
  ⟨⟨[false, false, false, false, true], [0], [false]⟩, ⟨[true, false, false, true, false], [1], []⟩,
   761685783370995867476380054349436, [
    (.l0, 0), (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1)]⟩
private def e8 : PadEdge :=
  ⟨⟨[false, false, false, false, true], [0], [false, true]⟩, ⟨[true, false, false, true, false], [1], [false, false]⟩,
   193326462531218369708229448899732, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1)]⟩
private def e9 : PadEdge :=
  ⟨⟨[false, false, false, false, true], [0], [false, false, true]⟩, ⟨[true, false, false, false, true], [1], [true, true, false]⟩,
   728760979074582006044033225807016, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1)]⟩
private def e10 : PadEdge :=
  ⟨⟨[false, false, false, false, true], [0], [true, true, true]⟩, ⟨[true, false, false, true, false], [1], [true, true, true]⟩,
   703159455720335587382801530702380, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1)]⟩
private def e11 : PadEdge :=
  ⟨⟨[false, false, false, true, false], [0], [false, true]⟩, ⟨[true, false, false, true, true], [1], [true]⟩,
   1196452915980236493037994465234646, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.fR, 8)]⟩
private def e12 : PadEdge :=
  ⟨⟨[false, false, false, true, false], [0], [true, true]⟩, ⟨[true, false, true, false, false], [1], [false, true]⟩,
   6710704030827913033801138399600992, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1)]⟩
private def e13 : PadEdge :=
  ⟨⟨[false, false, false, true, false], [0], [false, true, false]⟩, ⟨[false, false, false, true, false], [0], [false, true]⟩,
   80623288945148767310423317955148, [
    (.fR, 9)]⟩
private def e14 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [0], [true, false]⟩, ⟨[true, false, true, false, true], [1], [true]⟩,
   1103832859918327969590972549557160, [
    (.l0, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1)]⟩
private def e15 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [0], [true, true]⟩, ⟨[true, false, false, false, false], [0], [false, true, true]⟩,
   206167185081318571535923833584664, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1)]⟩
private def e16 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [0], [false, true, true]⟩, ⟨[true, false, true, false, true], [1], [false, false, true]⟩,
   19524038236906827083790237515082, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1)]⟩
private def e17 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [0], [true]⟩, ⟨[true, false, true, true, true], [1], [false]⟩,
   835181271380393267843200820816946, [
    (.l0, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1)]⟩
private def e18 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [0], [false, true]⟩, ⟨[true, false, true, true, false], [1], [true, false]⟩,
   325781572217123088423551242572186, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1)]⟩
private def e19 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [0], [false, false, true]⟩, ⟨[true, false, true, true, false], [1], [false, true]⟩,
   401445563024700034290420519593382, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1),
    (.fR, 9)]⟩
private def e20 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [0], [true, false, true]⟩, ⟨[true, false, true, true, true], [1], [false, false]⟩,
   783198728881062003837781564655364, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1),
    (.fR, 9)]⟩
private def e21 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [0], [true, true, false]⟩, ⟨[false, false, true, false, false], [0], [true, true]⟩,
   402085598638690266894604607931456, [
    (.fR, 9)]⟩
private def e22 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [0], [true, true, true]⟩, ⟨[true, false, true, true, true], [1], [false, true, true]⟩,
   273596577439634003810733642787626, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1)]⟩
private def e23 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [0], []⟩, ⟨[true, true, false, false, false], [1], []⟩,
   549338073612915270519598587754434, [
    (.l0, 0), (.tR, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e24 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [0], [false, false]⟩, ⟨[false, false, true, false, true], [0], [false]⟩,
   162921809266744544252998738638114, [
    (.fR, 8)]⟩
private def e25 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [0], [true, true]⟩, ⟨[true, true, false, false, false], [1], [true, true]⟩,
   322562397106962846914873437357440, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e26 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [0], [false, true, true]⟩, ⟨[true, true, false, false, false], [1], [false, false, true]⟩,
   48834005190783002869953766844268, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e27 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [0], [true, true, false]⟩, ⟨[true, true, false, false, false], [1], [true, true]⟩,
   136075919884743016854662553552096, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e28 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [0], [true]⟩, ⟨[true, true, false, true, false], [1], []⟩,
   31685984322813502812948439479068, [
    (.l0, 0), (.tR, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.fR, 7)]⟩
private def e29 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [0], [false, true]⟩, ⟨[true, true, false, false, true], [1], [true]⟩,
   96883127639483091750318231409062, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.fR, 8)]⟩
private def e30 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [0], [true, false]⟩, ⟨[true, true, false, true, false], [1], [false]⟩,
   63542998194107586076966297243510, [
    (.l0, 0), (.fR, 8), (.tR, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e31 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [0], [false, false, true]⟩, ⟨[true, true, false, false, true], [1], [false, true]⟩,
   544843463491930651475193112226664, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1),
    (.fR, 9)]⟩
private def e32 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [0], [false, true, false]⟩, ⟨[false, false, true, true, false], [0], [false, true]⟩,
   180760254503753866507305800323392, [
    (.fR, 9)]⟩
private def e33 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [0], [false, true, true]⟩, ⟨[true, true, false, false, true], [1], [true, false, true]⟩,
   126917315920649289420030429751890, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e34 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [0], [true, true, false]⟩, ⟨[false, false, true, true, false], [0], [true, true]⟩,
   85233417342760788115001153789034, [
    (.fR, 9)]⟩
private def e35 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [0], [true, true, false]⟩, ⟨[true, true, false, true, false], [1], [false, true]⟩,
   50842502541982228739661399763062, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e36 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [0], []⟩, ⟨[true, true, false, true, true], [1], []⟩,
   7954904806775046410743123055840844, [
    (.l0, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e37 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [0], []⟩, ⟨[true, false, true, false, false], [0], [true]⟩,
   2046218088851036439835233252122700, [
    (.l0, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 7), (.t2, 6),
    (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1)]⟩
private def e38 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [0], [false]⟩, ⟨[false, false, true, true, true], [0], []⟩,
   95867461259956175225253667726518, [
    (.fR, 7)]⟩
private def e39 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [0], [true]⟩, ⟨[true, true, false, true, true], [1], [true]⟩,
   358559356297723362659605136386452, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e40 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [0], [true, false]⟩, ⟨[false, false, true, true, true], [0], [true]⟩,
   470170545064375992384166366019126, [
    (.fR, 8)]⟩
private def e41 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [0], [true, true]⟩, ⟨[true, true, false, true, true], [1], [true, true]⟩,
   1290551119661232601438851417945708, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e42 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [0], [false, false, false]⟩, ⟨[false, false, true, true, true], [0], [false]⟩,
   95867461259956175225253667726518, [
    (.fR, 9), (.fR, 8)]⟩
private def e43 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [0], [false, true, false]⟩, ⟨[false, false, true, true, true], [0], [false, true]⟩,
   105149801044912547150006897416800, [
    (.fR, 9)]⟩
private def e44 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [0], [true, true, false]⟩, ⟨[false, false, true, true, true], [0], [true, true]⟩,
   1049529380549581355883968644392456, [
    (.fR, 9)]⟩
private def e45 : PadEdge :=
  ⟨⟨[false, true, false, false, false], [0], [true]⟩, ⟨[true, true, true, false, true], [1], [false]⟩,
   10449355481145225725371925199612, [
    (.l0, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1)]⟩
private def e46 : PadEdge :=
  ⟨⟨[false, true, false, false, false], [0], [true]⟩, ⟨[true, true, true, false, true], [1], []⟩,
   294272398157735517533324242651812, [
    (.l0, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.fR, 7)]⟩
private def e47 : PadEdge :=
  ⟨⟨[false, true, false, false, false], [0], [false, true]⟩, ⟨[true, true, true, false, false], [1], [true]⟩,
   197543359439397769275115752529368, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.fR, 8)]⟩
private def e48 : PadEdge :=
  ⟨⟨[false, true, false, false, false], [0], [true, false]⟩, ⟨[false, true, false, false, false], [0], [true]⟩,
   165346048499669740884055790605360, [
    (.fR, 8)]⟩
private def e49 : PadEdge :=
  ⟨⟨[false, true, false, false, false], [0], [false, true, false]⟩, ⟨[true, true, true, false, false], [1], [true, false]⟩,
   285739514977900299776734743239616, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1)]⟩
private def e50 : PadEdge :=
  ⟨⟨[false, true, false, false, false], [0], [false, true, true]⟩, ⟨[true, true, true, false, false], [1], [true, false, true]⟩,
   218840597764037501837437564810014, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1)]⟩
private def e51 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [0], [true]⟩, ⟨[true, true, true, true, false], [1], [true]⟩,
   379364725580888541166814126212058, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1)]⟩
private def e52 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [0], [true]⟩, ⟨[true, false, true, true, true], [0], [false, false]⟩,
   177838752903199578052179904607454, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 8),
    (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1)]⟩
private def e53 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [0], [false, true]⟩, ⟨[true, true, true, true, false], [1], [false, false]⟩,
   480975040857291734332617954943860, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1)]⟩
private def e54 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [0], [true, false]⟩, ⟨[true, true, true, true, false], [1], [true]⟩,
   63542998194107586076966297243510, [
    (.l0, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1)]⟩
private def e55 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [0], [true, true]⟩, ⟨[true, true, true, true, false], [1], [true, true]⟩,
   841096025348819394780946720582230, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1)]⟩
private def e56 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [0], [true]⟩, ⟨[false, false, false, false, false], [2], []⟩,
   202369243504745125023971891215188, [
    (.l0, 0), (.tR, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.fR, 7)]⟩
private def e57 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [0], [false, true]⟩, ⟨[true, true, true, true, true], [1], [true, false]⟩,
   306982570501408610978163009958965, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1)]⟩
private def e58 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [0], [false, true]⟩, ⟨[true, true, true, true, true], [1], [true]⟩,
   6558239737218130506127904702893665, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.fR, 8)]⟩
private def e59 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [0], [true, true]⟩, ⟨[false, false, false, false, false], [2], [false, true]⟩,
   993206871300410305761360682590408, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e60 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [0], [true, true]⟩, ⟨[true, true, false, false, false], [0], [false, true, false]⟩,
   959002931588894834002053703971054, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1)]⟩
private def e61 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [0], [false, false, true]⟩, ⟨[true, true, true, true, true], [1], [false, true]⟩,
   1044860247659272030433698020124170, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1),
    (.fR, 9)]⟩
private def e62 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [0], [true, true, false]⟩, ⟨[false, false, false, false, false], [2], [false, true]⟩,
   25833990172389409168622169538368, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e63 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [0], [true, true, true]⟩, ⟨[false, false, false, false, false], [2], [false, true, true]⟩,
   577225075276859554595578239720954, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e64 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [0], []⟩, ⟨[true, true, false, false, true], [0], [false]⟩,
   3577981269025813771970323772688186, [
    (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 7), (.f2, 6),
    (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1)]⟩
private def e65 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [0], [false]⟩, ⟨[false, false, false, false, true], [2], []⟩,
   1371581139562885190540831398502064, [
    (.l0, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e66 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [0], [true]⟩, ⟨[false, false, false, false, true], [2], [true]⟩,
   404607579302383175832432379836572, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e67 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [0], [false, false]⟩, ⟨[false, true, false, true, true], [0], [false]⟩,
   1534502948829629734793830137140178, [
    (.fR, 8)]⟩
private def e68 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [0], [true, false]⟩, ⟨[false, false, false, false, true], [2], [true]⟩,
   1058863237358576830758153022649770, [
    (.l0, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e69 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [0], [true, true]⟩, ⟨[false, false, false, false, true], [2], [true, true]⟩,
   442080577876494351401323080439020, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e70 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [0], [true, true]⟩, ⟨[true, true, false, false, true], [0], [false, true, true]⟩,
   491080544116173587812479689752842, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1)]⟩
private def e71 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [0], [false, true, true]⟩, ⟨[true, true, false, false, false], [0], [true, true, true]⟩,
   283495916501237661838967738779944, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.fR, 10)]⟩
private def e72 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [0], [true, false, true]⟩, ⟨[false, false, false, false, true], [2], [true, false, false]⟩,
   73239418521279814503237755170158, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e73 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [0], [true, true, true]⟩, ⟨[false, false, false, false, true], [2], [true, true, true]⟩,
   651923165925082143095012335116318, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e74 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [0], []⟩, ⟨[false, true, false, true, true], [0], []⟩,
   473885539859588711574896680009698, [
    (.l0, 0), (.fR, 6), (.fR, 5), (.tR, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 5), (.f2, 4),
    (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 5), (.tR, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.f0, 1)]⟩
private def e75 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [0], [false]⟩, ⟨[false, true, true, false, false], [0], []⟩,
   190755747989394282636490989376638, [
    (.fR, 7)]⟩
private def e76 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [0], [false, true]⟩, ⟨[false, false, false, true, false], [2], [true, false]⟩,
   27296161637094855992513197269900, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e77 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [0], [false, true]⟩, ⟨[false, false, false, true, false], [2], [true]⟩,
   688332087355602351441275296971594, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.fR, 8)]⟩
private def e78 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [0], [true, false]⟩, ⟨[false, true, true, false, false], [0], [true]⟩,
   39025961203846001714409513276604, [
    (.fR, 8)]⟩
private def e79 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [0], [true, false]⟩, ⟨[false, false, false, true, true], [2], [false]⟩,
   186434117604128740071843261742734, [
    (.l0, 0), (.fR, 8), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e80 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [0], [true, true]⟩, ⟨[true, true, false, true, false], [0], [true, false, false]⟩,
   489451101373862757975648018204552, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1)]⟩
private def e81 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [0], [false, true, false]⟩, ⟨[false, true, true, false, false], [0], [false, true]⟩,
   415686300642944135774826557728212, [
    (.fR, 9)]⟩
private def e82 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [0], [true, true, false]⟩, ⟨[false, false, false, true, true], [2], [false, true]⟩,
   136075919884743016854662553552096, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e83 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [0], []⟩, ⟨[false, false, true, false, false], [2], []⟩,
   1321516582437997280958465275475426, [
    (.l0, 0), (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e84 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [0], [true]⟩, ⟨[false, false, true, false, false], [2], [true]⟩,
   420212064927767732976590794831806, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e85 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [0], [false, false]⟩, ⟨[false, true, true, false, true], [0], [false]⟩,
   190755747989394282636490989376638, [
    (.fR, 8)]⟩
private def e86 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [0], [false, false]⟩, ⟨[false, true, true, false, true], [0], []⟩,
   1392298664550111112940089499513484, [
    (.fR, 8), (.fR, 7)]⟩
private def e87 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [0], [false, false, true]⟩, ⟨[false, false, false, true, true], [2], [true, true, false]⟩,
   58290381772932336125427603876162, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e88 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [0], [false, false, true]⟩, ⟨[false, false, false, true, true], [2], [true, true]⟩,
   653837143124904932772387023488098, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1),
    (.fR, 9)]⟩
private def e89 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [0], [false, true, true]⟩, ⟨[false, false, true, false, false], [2], [false, false, true]⟩,
   68039688570459681332790156910536, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e90 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [0], [false, true, true]⟩, ⟨[true, true, false, true, true], [0], [false, false, true]⟩,
   133824634423563208828978017395652, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1),
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.fR, 10)]⟩
private def e91 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [0], [true, true, true]⟩, ⟨[false, false, true, false, false], [2], [true, true, true]⟩,
   662541078129499388015066145980940, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e92 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [0], [true]⟩, ⟨[false, false, true, true, false], [2], [false]⟩,
   915269070691470052626224989719168, [
    (.l0, 0), (.tR, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e93 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [0], [false, false]⟩, ⟨[false, true, true, true, false], [0], [false]⟩,
   190755747989394282636490989376638, [
    (.fR, 8)]⟩
private def e94 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [0], [false, true]⟩, ⟨[false, false, true, false, true], [2], [true]⟩,
   132455109685904718715321793672454, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.fR, 8)]⟩
private def e95 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [0], [false, true, false]⟩, ⟨[false, false, true, false, true], [2], [true, false]⟩,
   99966424987838985316304527867668, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e96 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [0], [true, false, false]⟩, ⟨[false, true, true, true, false], [0], [true]⟩,
   781299307404359526516538326082494, [
    (.fR, 9), (.fR, 8)]⟩
private def e97 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [0], [true, true, false]⟩, ⟨[false, true, true, true, false], [0], [true, true]⟩,
   179952308435511496766331255176214, [
    (.fR, 9)]⟩
private def e98 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [0], [true, true, true]⟩, ⟨[false, false, true, true, false], [2], [false, true, true]⟩,
   124297551263206158533718929141490, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e99 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [0], [false]⟩, ⟨[false, true, true, true, true], [0], []⟩,
   353677557256138826889489728014752, [
    (.fR, 7)]⟩
private def e100 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [0], [true]⟩, ⟨[false, false, true, true, true], [2], [true]⟩,
   510979428931670560062906878684208, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e101 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [0], [false, true]⟩, ⟨[false, false, true, true, true], [2], [false]⟩,
   6919263926205443101047473563319124, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.fR, 8)]⟩
private def e102 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [0], [true, false]⟩, ⟨[false, true, true, true, true], [0], [true]⟩,
   1099068053262386538776079923547560, [
    (.fR, 8)]⟩
private def e103 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [0], [true, true]⟩, ⟨[false, false, true, true, true], [2], [true, true]⟩,
   1712018753526032515100668642692858, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e104 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [0], [false, false, true]⟩, ⟨[false, false, true, true, false], [2], [true, true, false]⟩,
   422735914327299072137759065761642, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e105 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [0], [false, true, false]⟩, ⟨[false, false, true, true, true], [2], [false, false]⟩,
   20210656002633904153900099383012, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e106 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [0], [false, true, true]⟩, ⟨[false, false, true, true, true], [2], [false, false, true]⟩,
   819260791100571883275232930689252, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e107 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [0], [true, false, true]⟩, ⟨[false, false, true, true, true], [2], [true, false]⟩,
   136263234141808496030450389681392, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1),
    (.fR, 9)]⟩
private def e108 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [0], [true, true, false]⟩, ⟨[false, true, true, true, true], [0], [true, true]⟩,
   161909910057132426023284723090464, [
    (.fR, 9)]⟩
private def e109 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [0], [true]⟩, ⟨[false, true, false, false, true], [2], []⟩,
   1270981019947050943026630277563642, [
    (.l0, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.fR, 7)]⟩
private def e110 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [0], [false, true]⟩, ⟨[false, true, false, false, false], [2], [true, false]⟩,
   922707625044501145201779911104776, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1)]⟩
private def e111 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [0], [true, false]⟩, ⟨[false, true, false, false, true], [2], [false]⟩,
   425848749438181768396585016686380, [
    (.l0, 0), (.fR, 8), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1)]⟩
private def e112 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [0], [true, true]⟩, ⟨[false, true, false, false, true], [2], [false, true]⟩,
   28246211365306373337499079398878, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1)]⟩
private def e113 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [0], [false, true, false]⟩, ⟨[false, true, false, false, false], [2], [true, false]⟩,
   290922891034973861610437112788748, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1)]⟩
private def e114 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [0], [true, false, true]⟩, ⟨[false, true, false, false, true], [2], [false, false, false]⟩,
   257302817732642762854976860343376, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1)]⟩
private def e115 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [0], [true, true, true]⟩, ⟨[false, true, false, false, true], [2], [false, true, true]⟩,
   58670988174550909525493022656250, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1)]⟩
private def e116 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [0], [true, true]⟩, ⟨[false, true, false, true, false], [2], [true, true]⟩,
   1118434898487981127273684330049940, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1)]⟩
private def e117 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [0], [false, false, true]⟩, ⟨[false, true, false, false, true], [2], [true, true, false]⟩,
   952954498149661669018644489977958, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1)]⟩
private def e118 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [0], [false, true, true]⟩, ⟨[false, true, false, true, false], [2], [false, false, true]⟩,
   51208701065115670122703761572208, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1)]⟩
private def e119 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [0], [true, true, true]⟩, ⟨[false, true, false, true, false], [2], [true, true, true]⟩,
   3815175249724367855707487959384836, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1)]⟩
private def e120 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [0], []⟩, ⟨[false, false, false, true, false], [0], []⟩,
   283129791870194428938405690633060, [
    (.l0, 0), (.fR, 6), (.tR, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 6), (.tR, 5),
    (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2),
    (.f0, 1)]⟩
private def e121 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [0], [false, true]⟩, ⟨[false, true, false, true, true], [2], [true]⟩,
   9009147192685595397933176285664, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.fR, 8)]⟩
private def e122 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [0], [true, false]⟩, ⟨[true, false, false, true, false], [0], [true]⟩,
   8248073998392326780869260865868, [
    (.fR, 8)]⟩
private def e123 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [0], [true, false]⟩, ⟨[false, true, true, false, false], [2], [false]⟩,
   1153092428217483613730245679424912, [
    (.l0, 0), (.fR, 8), (.tR, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e124 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [0], [true, true]⟩, ⟨[false, true, true, false, false], [2], [false, true]⟩,
   154981962411185697949295318142978, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e125 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [0], [false, true, false]⟩, ⟨[true, false, false, true, false], [0], [false, true]⟩,
   714975614605747668762527299353636, [
    (.fR, 9)]⟩
private def e126 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [0], [true, false, true]⟩, ⟨[false, true, true, false, false], [2], [false, false, false]⟩,
   160676373648901767531529641404778, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e127 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [0], [false]⟩, ⟨[true, false, false, true, true], [0], []⟩,
   141799944372136199005697429213310, [
    (.fR, 7)]⟩
private def e128 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [0], [true]⟩, ⟨[false, false, false, true, false], [1], [false, true]⟩,
   846559941987582855350618267329560, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 8),
    (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1)]⟩
private def e129 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [0], [true, false]⟩, ⟨[true, false, false, true, true], [0], [true]⟩,
   588635887471057847563948963380532, [
    (.fR, 8)]⟩
private def e130 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [0], [true, false]⟩, ⟨[false, true, true, false, true], [2], [true]⟩,
   78279037455164667343718437661550, [
    (.l0, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e131 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [0], [false, true, true]⟩, ⟨[false, true, true, false, true], [2], [false, false, true]⟩,
   152555959684238419152104904731466, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e132 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [0], [false, true, true]⟩, ⟨[false, false, false, false, true], [1], [true, true, true]⟩,
   396908713988183294712292043276952, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2),
    (.f2, 1), (.fR, 10)]⟩
private def e133 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [0], [true, false, true]⟩, ⟨[false, true, true, false, true], [2], [true, false, false]⟩,
   93450074523913718657137854553170, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e134 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [0], [true, true, true]⟩, ⟨[false, true, true, false, true], [2], [true, true, true]⟩,
   1502702055071125281000123001389660, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e135 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [0], [true, true]⟩, ⟨[false, true, true, true, true], [2], [false, true]⟩,
   148300017442688330223369367399866, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e136 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [0], [false, false, true]⟩, ⟨[false, true, true, true, false], [2], [false, true, false]⟩,
   787143864814340881010319185100894, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e137 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [0], []⟩, ⟨[true, false, false, false, false], [2], []⟩,
   212347709758080596956781466595002, [
    (.l0, 0), (.tR, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1)]⟩
private def e138 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [0], [true]⟩, ⟨[true, false, false, false, false], [2], [true]⟩,
   99446254643179015145778246499980, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1)]⟩
private def e139 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [0], [true]⟩, ⟨[false, false, true, false, false], [1], [true, false]⟩,
   1981106451123928761826403984408934, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 8),
    (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1)]⟩
private def e140 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [0], [true, true]⟩, ⟨[true, false, false, false, false], [2], [true, true]⟩,
   135687392791797482774641788829494, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1)]⟩
private def e141 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [0], [true, true]⟩, ⟨[false, false, true, false, false], [1], [true, false, true]⟩,
   25833990172389409168622169538368, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0),
    (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1)]⟩
private def e142 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [0], [false, false, true]⟩, ⟨[false, true, true, true, true], [2], [true, true, false]⟩,
   29145190886466168062713801938081, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e143 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [0], [false, false, true]⟩, ⟨[false, true, true, true, true], [2], [true, true]⟩,
   64312962950612924807607429640911, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1),
    (.fR, 9)]⟩
private def e144 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [0], [false, true, true]⟩, ⟨[true, false, false, false, false], [2], [false, false, true]⟩,
   44135655333602845299056945553468, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1)]⟩
private def e145 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [0], [true, false, false]⟩, ⟨[true, false, true, false, true], [0], [true, false]⟩,
   167182948243499330391318601771872, [
    (.fR, 9)]⟩
private def e146 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [0], [true, true, true]⟩, ⟨[true, false, false, false, false], [2], [true, true, true]⟩,
   1263177096910569033030360519815412, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1)]⟩
private def e147 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [0], [true, true]⟩, ⟨[true, false, false, true, false], [2], [false, true]⟩,
   795509410755084784141464151780104, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1)]⟩
private def e148 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [0], [false, true, true]⟩, ⟨[true, false, false, false, true], [2], [true, false, true]⟩,
   38636361369271864396301387276190, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1)]⟩
private def e149 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [0], [true, true, true]⟩, ⟨[true, false, false, true, false], [2], [false, true, true]⟩,
   51894946200731819104695571687428, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1)]⟩
private def e150 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [0], [true, true, true]⟩, ⟨[false, false, true, false, false], [0], [false, true, true]⟩,
   365209606876521934144052837340564, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1),
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.fR, 11), (.fR, 10)]⟩
private def e151 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [0], [false]⟩, ⟨[true, false, true, true, true], [0], []⟩,
   162921809266744544252998738638114, [
    (.fR, 7)]⟩
private def e152 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [0], [true]⟩, ⟨[false, false, true, true, false], [1], [true, true]⟩,
   764974773615445343284406749367916, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1)]⟩
private def e153 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [0], [false, false]⟩, ⟨[true, false, true, true, true], [0], []⟩,
   190755747989394282636490989376638, [
    (.fR, 8), (.fR, 7)]⟩
private def e154 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [0], [true, false]⟩, ⟨[true, false, true, true, true], [0], [true]⟩,
   861792792370055176037288902625994, [
    (.fR, 8)]⟩
private def e155 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [0], [false, true, true]⟩, ⟨[true, false, false, true, true], [2], [false, false, true]⟩,
   553345798657339137130398414700146, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1)]⟩
private def e156 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [0], [true, true, true]⟩, ⟨[true, false, false, true, true], [2], [true, true, true]⟩,
   135335404128979853542028917858488, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1)]⟩
private def e157 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [0], [true]⟩, ⟨[true, false, true, false, true], [2], [false]⟩,
   482798157843389939326564608421754, [
    (.l0, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1)]⟩
private def e158 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [0], [false, true]⟩, ⟨[true, false, true, false, false], [2], [true]⟩,
   728775766228171698717054371958654, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.fR, 8)]⟩
private def e159 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [0], [true, false]⟩, ⟨[true, false, true, false, true], [2], [false]⟩,
   391840551253076448453378102874360, [
    (.l0, 0), (.fR, 8), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1)]⟩
private def e160 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [0], [true, true]⟩, ⟨[true, false, true, false, true], [2], [false, true]⟩,
   285932045957479109516786593926228, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1)]⟩
private def e161 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [0], [false, true, false]⟩, ⟨[true, true, false, false, false], [0], [false, true]⟩,
   491292678324130573799815214655444, [
    (.fR, 9)]⟩
private def e162 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [0], [true, false, true]⟩, ⟨[true, false, true, false, true], [2], [false, false]⟩,
   24413139507093271501079251723386, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1),
    (.fR, 9)]⟩
private def e163 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [0], [true, true, true]⟩, ⟨[true, false, true, false, true], [2], [false, true, true]⟩,
   212313415641846612035834874373878, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1)]⟩
private def e164 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [0], []⟩, ⟨[false, true, false, false, true], [1], []⟩,
   8401738442660818130224764303120930, [
    (.l0, 0), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.fR, 7), (.tR, 6),
    (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e165 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [0], [false]⟩, ⟨[true, true, false, false, true], [0], []⟩,
   3415059459759069227717325034050072, [
    (.fR, 7)]⟩
private def e166 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [0], [true]⟩, ⟨[true, false, true, true, false], [2], [true]⟩,
   227989130842503599853029506370214, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1)]⟩
private def e167 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [0], [false, false]⟩, ⟨[true, true, false, false, true], [0], []⟩,
   870740844030111384706613484728910, [
    (.fR, 8), (.fR, 7)]⟩
private def e168 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [0], [true, true]⟩, ⟨[true, false, true, true, false], [2], [true, true]⟩,
   131290500837780889849152830534952, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1)]⟩
private def e169 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [0], [false, false, true]⟩, ⟨[true, false, true, false, true], [2], [true, true, false]⟩,
   29145190886466168062713801938081, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1)]⟩
private def e170 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [0], [false, false, true]⟩, ⟨[true, false, true, false, true], [2], [true, true]⟩,
   122914056306934962132223473855321, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1),
    (.fR, 9)]⟩
private def e171 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [0], [false, true, false]⟩, ⟨[true, true, false, false, true], [0], [false, true]⟩,
   76820937241951413275496848659194, [
    (.fR, 9)]⟩
private def e172 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [0], [true, false, true]⟩, ⟨[true, false, true, true, false], [2], [true, false]⟩,
   164878857153361134878708793745152, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1),
    (.fR, 9)]⟩
private def e173 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [0], [true, true, true]⟩, ⟨[true, false, true, true, false], [2], [true, true, true]⟩,
   2579949242200844594448288218900706, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1)]⟩
private def e174 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [0], [false, true]⟩, ⟨[true, false, true, true, true], [2], [true]⟩,
   220077257853029907286422458503578, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.fR, 8)]⟩
private def e175 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [0], [true, false]⟩, ⟨[true, true, false, true, false], [0], [true]⟩,
   783720046005577260520899214463444, [
    (.fR, 8)]⟩
private def e176 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [0], [true, true]⟩, ⟨[true, true, false, false, false], [2], [false, true]⟩,
   518655849758578412844282183016992, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1)]⟩
private def e177 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [0], [false, true, false]⟩, ⟨[true, false, true, true, true], [2], [true, false]⟩,
   362560452219851713052231591898810, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1)]⟩
private def e178 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [0], [true, false, false]⟩, ⟨[true, true, false, true, false], [0], [true, false]⟩,
   489451101373862757975648018204552, [
    (.fR, 9)]⟩
private def e179 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [0], [true, true, false]⟩, ⟨[true, true, false, true, false], [0], [true, true]⟩,
   876267032638718876604742710772746, [
    (.fR, 9)]⟩
private def e180 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [0], [true, true, true]⟩, ⟨[false, false, true, true, true], [0], [true, true, false]⟩,
   1185605300434324372738631197944552, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.fR, 11), (.fR, 10)]⟩
private def e181 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [0], []⟩, ⟨[true, true, false, false, true], [2], []⟩,
   326313715407567057578986645069788, [
    (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1)]⟩
private def e182 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [0], [false]⟩, ⟨[true, true, false, true, true], [0], []⟩,
   325843618533489088505997477276228, [
    (.fR, 7)]⟩
private def e183 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [0], [true, true]⟩, ⟨[true, true, false, false, true], [2], [true, true]⟩,
   1761009636648617685336500081466552, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1)]⟩
private def e184 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [0], [false, true, true]⟩, ⟨[true, true, false, false, true], [2], [false, false, true]⟩,
   68605984945427853973410447939840, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1)]⟩
private def e185 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [0], [false, true, true]⟩, ⟨[false, true, false, true, false], [1], [true, true, true]⟩,
   879946817950125985974602907229242, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.fR, 10)]⟩
private def e186 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [0], [true, false, true]⟩, ⟨[true, true, false, false, true], [2], [true, false, false]⟩,
   8540279368171861508244038305488, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1)]⟩
private def e187 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [0], [true, true, false]⟩, ⟨[true, true, false, false, true], [2], [true, true]⟩,
   25833990172389409168622169538368, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1)]⟩
private def e188 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [0], [false]⟩, ⟨[true, true, true, false, false], [0], []⟩,
   283129791870194428938405690633060, [
    (.fR, 7)]⟩
private def e189 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [0], [true]⟩, ⟨[true, true, false, true, true], [2], []⟩,
   597980500336726215812712185996370, [
    (.l0, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.fR, 7)]⟩
private def e190 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [0], [false, true]⟩, ⟨[true, true, false, true, false], [2], [true]⟩,
   139435924586267949750552551648574, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.fR, 8)]⟩
private def e191 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [0], [true, true]⟩, ⟨[true, true, false, true, true], [2], [false, true]⟩,
   245149242408377765899660051141920, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.t2, 1)]⟩
private def e192 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [0], [false, false, true]⟩, ⟨[true, true, false, true, false], [2], [false, true, false]⟩,
   467300519574352493501832801802740, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.t2, 1)]⟩
private def e193 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [0], [false, true, false]⟩, ⟨[true, true, false, true, false], [2], [true, false]⟩,
   176787362229790398591801376526862, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.t2, 1)]⟩
private def e194 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [0], [true, false, true]⟩, ⟨[true, true, false, true, true], [2], [false, false]⟩,
   20210656002633904153900099383012, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.t2, 1),
    (.fR, 9)]⟩
private def e195 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [0], []⟩, ⟨[false, true, false, true, true], [0], []⟩,
   2078258824151642985120860839332348, [
    (.l0, 0), (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.fR, 7), (.fR, 6),
    (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.f0, 1)]⟩
private def e196 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [0], [false]⟩, ⟨[true, true, true, false, false], [2], []⟩,
   353677557256138826889489728014752, [
    (.l0, 0), (.fR, 7), (.tR, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e197 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [0], [true]⟩, ⟨[false, true, true, false, true], [1], [true, false]⟩,
   6018484704856973162183152493489290, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 8),
    (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e198 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [0], [true, false]⟩, ⟨[true, true, true, false, false], [2], [true]⟩,
   1009697033118913823747100378430700, [
    (.l0, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e199 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [0], [false, true, false]⟩, ⟨[true, true, true, false, true], [0], [false, true]⟩,
   28328863802961133874510048757606, [
    (.fR, 9)]⟩
private def e200 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [0], [false, true, true]⟩, ⟨[true, true, true, false, false], [2], [false, false, true]⟩,
   1458985432152027497715349785292494, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e201 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [0], [true, false, false]⟩, ⟨[true, true, true, false, true], [0], [true, false]⟩,
   741894990735365185245330646177116, [
    (.fR, 9)]⟩
private def e202 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [0], [false]⟩, ⟨[false, true, true, true, true], [1], []⟩,
   190755747989394282636490989376638, [
    (.l0, 0), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 6),
    (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e203 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [0], [true]⟩, ⟨[true, true, true, true, false], [2], [false]⟩,
   920827887708499363707574011562194, [
    (.l0, 0), (.tR, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e204 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [0], [true]⟩, ⟨[true, true, true, true, false], [2], []⟩,
   726020864015830201611751010793978, [
    (.l0, 0), (.tR, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.fR, 7)]⟩
private def e205 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [0], [true, false]⟩, ⟨[true, true, true, true, false], [0], [true]⟩,
   37076095945941722033484833238202, [
    (.fR, 8)]⟩
private def e206 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [0], [true, true]⟩, ⟨[false, true, true, true, false], [1], [true, true, false]⟩,
   211769703279885997495132619377314, [
    (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0),
    (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e207 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [0], [false, true, true]⟩, ⟨[false, true, true, true, false], [1], [false, true, false]⟩,
   274318165761136763873444111152554, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.fR, 10)]⟩
private def e208 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [0], [true, false, true]⟩, ⟨[true, true, true, true, false], [2], [false, false]⟩,
   24413139507093271501079251723386, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1),
    (.fR, 9)]⟩
private def e209 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [0], [true, true, false]⟩, ⟨[true, true, true, true, false], [2], [false, true]⟩,
   25833990172389409168622169538368, [
    (.l0, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e210 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [0], [true, true, true]⟩, ⟨[true, true, true, true, false], [2], [false, true, true]⟩,
   37966844427810805795927428581064, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e211 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [0], []⟩, ⟨[true, true, true, true, true], [2], []⟩,
   2700663059938784260198189386060594, [
    (.l0, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e212 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [0], [false]⟩, ⟨[true, true, true, true, true], [0], []⟩,
   2488785447054781632314397087259152, [
    (.fR, 7)]⟩
private def e213 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [0], [true]⟩, ⟨[true, true, true, true, true], [2], [true]⟩,
   362821602962063475497392841739354, [
    (.l0, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e214 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [0], [false, true]⟩, ⟨[true, true, true, true, true], [2], [false]⟩,
   779451304433422651190854301260392, [
    (.l0, 0), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.fR, 8)]⟩
private def e215 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [0], [true, false]⟩, ⟨[true, true, true, true, true], [0], [true]⟩,
   228835404928993217925878097770850, [
    (.fR, 8)]⟩
private def e216 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [0], [false, false, true]⟩, ⟨[true, true, true, true, false], [2], [true, true, false]⟩,
   58290381772932336125427603876162, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e217 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [0], [false, false, true]⟩, ⟨[true, true, true, true, false], [2], [true, true]⟩,
   476797539805568911582948484509866, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1),
    (.fR, 9)]⟩
private def e218 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [0], [false, true, false]⟩, ⟨[true, true, true, true, true], [0], [false, true]⟩,
   76820937241951413275496848659194, [
    (.fR, 9)]⟩
private def e219 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [0], [true, false, true]⟩, ⟨[true, true, true, true, true], [2], [true, false, false]⟩,
   66448062684593088710393844368148, [
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e220 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [0], [true, true, true]⟩, ⟨[true, true, true, true, true], [2], [true, true, true]⟩,
   337230194083146713630652936251976, [
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e221 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [1], [false, true]⟩, ⟨[false, false, false, false, false], [0], [false, true, false]⟩,
   1736081173112625844718685183252108, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1)]⟩
private def e222 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [1], [false, true, false]⟩, ⟨[false, false, false, false, false], [0], [false, true, false]⟩,
   274318165761136763873444111152554, [
    (.l1, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2),
    (.f0, 1)]⟩
private def e223 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [1], [false, true, true]⟩, ⟨[true, false, false, false, false], [1], [true, false, false]⟩,
   33003521285808135527762721647196, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3),
    (.f0, 2), (.t0, 1), (.fR, 10)]⟩
private def e224 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [1], [true, false, true]⟩, ⟨[false, false, false, false, false], [0], [true, false, false]⟩,
   94503708860525543817848987189286, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e225 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [1], [true, true, true]⟩, ⟨[false, false, false, true, true], [2], [false, true]⟩,
   559628886015726362389652093174256, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3),
    (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.t0, 7), (.f1, 6), (.f0, 5),
    (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7),
    (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.fR, 10), (.fR, 9)]⟩
private def e226 : PadEdge :=
  ⟨⟨[false, false, false, false, true], [1], []⟩, ⟨[false, false, false, false, true], [0], [false]⟩,
   598763974104251323223381315711322, [
    (.l1, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.f0, 1)]⟩
private def e227 : PadEdge :=
  ⟨⟨[false, false, false, true, false], [1], [true, true]⟩, ⟨[false, false, false, true, false], [0], [false, false, true]⟩,
   62318129705072670745676071079730, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1)]⟩
private def e228 : PadEdge :=
  ⟨⟨[false, false, false, true, false], [1], [true, true, false]⟩, ⟨[false, false, false, true, false], [1], [true, true]⟩,
   339856327285267240091388874580610, [
    (.fR, 9)]⟩
private def e229 : PadEdge :=
  ⟨⟨[false, false, false, true, false], [1], [true, true, true]⟩, ⟨[false, true, true, true, false], [0], [true, false, false]⟩,
   781299307404359526516538326082494, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3),
    (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5),
    (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.fR, 11), (.fR, 10)]⟩
private def e230 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [1], []⟩, ⟨[true, false, true, false, false], [1], [false]⟩,
   354147654130216795962478895808312, [
    (.l1, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 7),
    (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1)]⟩
private def e231 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [1], [true]⟩, ⟨[false, false, false, true, false], [0], [true, true]⟩,
   247501112914921347651254102976156, [
    (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1)]⟩
private def e232 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [1], [true, true]⟩, ⟨[false, false, false, true, false], [0], [true, true, true]⟩,
   287691485180051485380795123434616, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1)]⟩
private def e233 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [1], [true, true]⟩, ⟨[true, false, true, false, false], [1], [false, true, true]⟩,
   76382295863676270428155425480288, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1)]⟩
private def e234 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [1], [false, false, true]⟩, ⟨[false, false, false, true, false], [0], [false, true, true]⟩,
   21375315700419635524617343058136, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e235 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [1], [true, true, false]⟩, ⟨[false, false, false, true, false], [0], [true, true, true]⟩,
   476170451401362682328400470726208, [
    (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2),
    (.f0, 1)]⟩
private def e236 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [1], [true, false]⟩, ⟨[false, false, true, false, false], [1], [true]⟩,
   438063756807642757592147758778424, [
    (.fR, 8)]⟩
private def e237 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [1], [true, false]⟩, ⟨[false, false, false, true, true], [0], [true, false]⟩,
   1543042694316286004234256225630510, [
    (.l1, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1)]⟩
private def e238 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [1], [true, true]⟩, ⟨[false, false, false, true, true], [0], [true, false, true]⟩,
   69036935016820447156058602829784, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1)]⟩
private def e239 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [1], [true, true]⟩, ⟨[true, false, true, false, true], [1], [true, false, false]⟩,
   151483106300244467231530839164442, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1)]⟩
private def e240 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [1], [false, false, true]⟩, ⟨[false, false, false, true, true], [0], [false, false, true]⟩,
   157248354235038863000688179608356, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e241 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [1], [false, true, false]⟩, ⟨[false, false, true, false, false], [1], [false, true]⟩,
   804587895716057522361068776943220, [
    (.fR, 9)]⟩
private def e242 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [1], [true, true, true]⟩, ⟨[true, true, true, true, false], [0], [false, true, false]⟩,
   176787362229790398591801376526862, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3),
    (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.t1, 7), (.f2, 6), (.t1, 5),
    (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7),
    (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.t1, 9),
    (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.fR, 11), (.fR, 10)]⟩
private def e243 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [1], [true]⟩, ⟨[true, false, true, true, false], [1], [true, false]⟩,
   641605975628794087644220937082084, [
    (.l1, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0),
    (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1)]⟩
private def e244 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [1], [true, false]⟩, ⟨[false, false, true, false, true], [1], [true]⟩,
   306982570501408610978163009958965, [
    (.fR, 8)]⟩
private def e245 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [1], [false, false, true]⟩, ⟨[false, false, false, true, true], [0], [true, true, true]⟩,
   19914233844096095638169790646254, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e246 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [1], [true, true, true]⟩, ⟨[false, true, false, true, true], [0], [false, true, true]⟩,
   475048565672207233846028838657066, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3),
    (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.t1, 6), (.t2, 5),
    (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7),
    (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 12), (.tR, 11), (.f2, 10),
    (.f1, 9), (.t0, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0),
    (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2),
    (.t2, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4),
    (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7),
    (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.fR, 10)]⟩
private def e247 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [1], [false, true]⟩, ⟨[false, false, true, false, false], [0], [true, true, false]⟩,
   538161518523433283749267161483552, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1)]⟩
private def e248 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [1], [true, false]⟩, ⟨[false, false, true, true, false], [1], [true]⟩,
   144060761234664066725164271320851, [
    (.fR, 8)]⟩
private def e249 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [1], [true, false]⟩, ⟨[false, false, true, false, true], [0], [false, false]⟩,
   162921809266744544252998738638114, [
    (.l1, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1)]⟩
private def e250 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [1], [true, true]⟩, ⟨[false, false, true, false, true], [0], [false, false, true]⟩,
   136869318322226838170400399087636, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1)]⟩
private def e251 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [1], [true, true]⟩, ⟨[true, false, true, true, true], [1], [true, true, false]⟩,
   300918202721545944390370339792920, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1)]⟩
private def e252 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [1], [false, false, true]⟩, ⟨[true, false, true, true, true], [1], [false, false, false]⟩,
   67503966357220543395879365470560, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3),
    (.f0, 2), (.t0, 1)]⟩
private def e253 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [1], []⟩, ⟨[false, false, true, false, true], [0], [true]⟩,
   665572288329608690416822188869040, [
    (.l1, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1)]⟩
private def e254 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [1], []⟩, ⟨[true, true, false, false, false], [1], [true]⟩,
   745874571013032347594605100339838, [
    (.l1, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 7),
    (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e255 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [1], [false]⟩, ⟨[false, false, true, false, true], [0], [true]⟩,
   16751021287261729173460742122824, [
    (.l1, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1)]⟩
private def e256 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [1], [true, true]⟩, ⟨[false, false, true, false, true], [0], [true, true, true]⟩,
   20131627791074459872808823079110, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1)]⟩
private def e257 : PadEdge :=
  ⟨⟨[false, true, false, false, false], [1], [false]⟩, ⟨[false, true, false, false, false], [1], []⟩,
   10449355481145225725371925199612, [
    (.fR, 7)]⟩
private def e258 : PadEdge :=
  ⟨⟨[false, true, false, false, false], [1], [true, false]⟩, ⟨[false, true, false, false, false], [1], [true]⟩,
   415814110376666826325901198103216, [
    (.fR, 8)]⟩
private def e259 : PadEdge :=
  ⟨⟨[false, true, false, false, false], [1], [true, true]⟩, ⟨[false, false, true, true, false], [0], [true, false, true]⟩,
   140465717646267863377629542021766, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1)]⟩
private def e260 : PadEdge :=
  ⟨⟨[false, true, false, false, false], [1], [true, true, true]⟩, ⟨[false, true, true, false, true], [2], [false, true, true]⟩,
   404898252277918752128574068572176, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3),
    (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.t0, 6), (.f1, 5),
    (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7),
    (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.fR, 10)]⟩
private def e261 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [1], []⟩, ⟨[false, false, true, true, true], [0], []⟩,
   9409777932737851649457915483008964, [
    (.l1, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.fR, 7)]⟩
private def e262 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [1], [false, false]⟩, ⟨[false, true, false, false, true], [1], []⟩,
   869391023137677641852006423632656, [
    (.fR, 8), (.fR, 7)]⟩
private def e263 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [1], [false, true]⟩, ⟨[false, false, true, true, true], [0], [false, false, false]⟩,
   95867461259956175225253667726518, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1)]⟩
private def e264 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [1], [true, true]⟩, ⟨[true, true, false, true, true], [1], [false, false, true]⟩,
   134390070032920591424705724691266, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e265 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [1], [false, false, true]⟩, ⟨[false, false, true, true, false], [0], [true, true, true]⟩,
   267915034245663042165099343773432, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e266 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [1], [true, false, true]⟩, ⟨[false, false, true, true, true], [0], [false, true]⟩,
   4095074081403258618796769843592, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2),
    (.f0, 1), (.fR, 10), (.fR, 9)]⟩
private def e267 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [1], [false, true]⟩, ⟨[false, false, true, true, true], [0], [true, true]⟩,
   17076258848779753706939429585190, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1),
    (.fR, 9)]⟩
private def e268 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [1], []⟩, ⟨[false, true, false, false, false], [0], [true]⟩,
   885734400936372260125188291081822, [
    (.l1, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e269 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [1], [false]⟩, ⟨[false, true, false, false, false], [0], [true]⟩,
   344888848174371440983545288364038, [
    (.l1, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e270 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [1], [true]⟩, ⟨[false, true, false, false, false], [0], [true, true]⟩,
   420630480385911794705471200328328, [
    (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e271 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [1], [false, true]⟩, ⟨[false, true, false, false, false], [0], [true, false]⟩,
   33766243693202475032721970177872, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.fR, 9)]⟩
private def e272 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [1], [true, true]⟩, ⟨[false, true, false, false, false], [0], [true, true, true]⟩,
   234915085094775440144529650435724, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e273 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [1], [true, true]⟩, ⟨[true, true, true, false, true], [1], [false, true, true]⟩,
   70748812789736975163599984382606, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1)]⟩
private def e274 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [1], [true, true, false]⟩, ⟨[false, true, false, false, false], [0], [true, true, true]⟩,
   276752558644110066406594807629462, [
    (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2),
    (.f0, 1)]⟩
private def e275 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [1], [true, true, true]⟩, ⟨[false, false, true, false, false], [1], [true, true, true]⟩,
   651835927901997632437830215183928, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3),
    (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5),
    (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7),
    (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 12), (.f2, 11), (.t1, 10),
    (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.fR, 12),
    (.fR, 11), (.fR, 10)]⟩
private def e276 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [1], [true, false]⟩, ⟨[false, true, true, false, false], [1], [true]⟩,
   84584875641804514047048655683885, [
    (.fR, 8)]⟩
private def e277 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [1], [true, true]⟩, ⟨[false, true, false, false, true], [0], [true, false, true]⟩,
   4202483504459367347179152340374, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e278 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [1], [true, true, true]⟩, ⟨[false, true, true, true, true], [1], [false, false, false]⟩,
   553188417356231172979765634037180, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3),
    (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.f1, 7), (.t0, 6), (.t1, 5),
    (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7),
    (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 11), (.t2, 10), (.t2, 9),
    (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 12),
    (.t2, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.tR, 12), (.f2, 11), (.f1, 10), (.t0, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5),
    (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.fR, 13), (.tR, 12), (.t2, 11), (.f2, 10), (.f1, 9),
    (.t0, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 12),
    (.f2, 11), (.t1, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.t1, 1), (.l2, 0), (.fR, 13), (.fR, 12), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6),
    (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8),
    (.f0, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 12), (.f2, 11),
    (.t1, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.fR, 12), (.fR, 11), (.fR, 10)]⟩
private def e279 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [1], [false]⟩, ⟨[false, true, true, false, true], [1], []⟩,
   220526839299625324607062116222168, [
    (.fR, 7)]⟩
private def e280 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [1], [true]⟩, ⟨[false, true, false, true, false], [0], [false, true]⟩,
   7411081137789692112816041413928394, [
    (.l1, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e281 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [1], [true, false]⟩, ⟨[false, true, true, false, true], [1], [true]⟩,
   5602670594480306335857251295386074, [
    (.fR, 8)]⟩
private def e282 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [1], [true, true]⟩, ⟨[false, true, false, true, false], [0], [false, true, true]⟩,
   141642966354131910867976616359386, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e283 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [1], [true, true]⟩, ⟨[true, true, true, true, true], [1], [true, false, true]⟩,
   25833990172389409168622169538368, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1)]⟩
private def e284 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [1], [true, false, true]⟩, ⟨[false, true, false, true, false], [0], [false, true, false]⟩,
   67885845320809634924521680207039, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e285 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [1], [true, true, false]⟩, ⟨[false, true, false, true, false], [0], [false, true, true]⟩,
   276853560996506371297181968763112, [
    (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1)]⟩
private def e286 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [1], []⟩, ⟨[false, true, false, true, true], [0], []⟩,
   425166308743970947706125283009802, [
    (.l1, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e287 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [1], [true]⟩, ⟨[false, true, false, true, true], [0], [false, false]⟩,
   1534502948829629734793830137140178, [
    (.l1, 0), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e288 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [1], [true, true]⟩, ⟨[false, true, false, true, true], [0], [false, false, true]⟩,
   239537207684074984956950677631874, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e289 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [1], [true, true, false]⟩, ⟨[false, true, false, true, true], [0], [false, false, true]⟩,
   272276459949971879234690220881316, [
    (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1)]⟩
private def e290 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [1], [false]⟩, ⟨[false, true, true, true, true], [1], []⟩,
   633961196849399714074594216246836, [
    (.fR, 7)]⟩
private def e291 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [1], [false, true]⟩, ⟨[false, true, false, true, true], [0], [true, false]⟩,
   720272497100668104225320477058132, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1),
    (.fR, 9)]⟩
private def e292 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [1], [true, false]⟩, ⟨[false, true, false, true, true], [0], [true, true]⟩,
   862310523100719187695299187487479, [
    (.l1, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e293 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [1], [false, false, false]⟩, ⟨[false, true, true, true, true], [1], [false]⟩,
   553188417356231172979765634037180, [
    (.fR, 9), (.fR, 8)]⟩
private def e294 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [1], [false, false, true]⟩, ⟨[false, true, false, true, true], [0], [false, true, true]⟩,
   66263680021809899800751545226634, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e295 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [1], [false, false, true]⟩, ⟨[false, false, false, false, true], [2], [false, false, true]⟩,
   99362262124220816611400830682178, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.t1, 1)]⟩
private def e296 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [1], [false, true, false]⟩, ⟨[false, true, true, true, true], [1], [false, true]⟩,
   274318165761136763873444111152554, [
    (.fR, 9)]⟩
private def e297 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [1], [false, true, true]⟩, ⟨[true, false, true, false, true], [2], [true, false, true]⟩,
   66007042571616271055525443294392, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5),
    (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6),
    (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.fR, 10)]⟩
private def e298 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [1], [true, false, false]⟩, ⟨[false, true, true, true, true], [1], [true, false]⟩,
   139513842222643750391234979425298, [
    (.fR, 9)]⟩
private def e299 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [1], [true, false, true]⟩, ⟨[false, true, false, true, true], [0], [true, true, false]⟩,
   25833990172389409168622169538368, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e300 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [1], [true, true, false]⟩, ⟨[false, true, true, true, true], [1], [true, true]⟩,
   111745437237138886554616182535296, [
    (.fR, 9)]⟩
private def e301 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [1], [false]⟩, ⟨[true, false, false, false, false], [1], []⟩,
   210077483818480098881690191022556, [
    (.fR, 7)]⟩
private def e302 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [1], [false, true]⟩, ⟨[false, true, true, false, false], [0], [false, true, false]⟩,
   515652725630783121091131085595880, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1)]⟩
private def e303 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [1], [true, true]⟩, ⟨[false, true, true, false, false], [0], [true, false, true]⟩,
   69036935016820447156058602829784, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1)]⟩
private def e304 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [1], [false, true, false]⟩, ⟨[true, false, false, false, false], [1], [false, true]⟩,
   2739346262344655306456057100624324, [
    (.fR, 9)]⟩
private def e305 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [1], [true, false, false]⟩, ⟨[true, false, false, false, false], [1], [true, false]⟩,
   33003521285808135527762721647196, [
    (.fR, 9)]⟩
private def e306 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [1], [true, false, true]⟩, ⟨[false, true, true, false, false], [0], [true, false]⟩,
   326079172948024049896703905501050, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.fR, 10), (.fR, 9)]⟩
private def e307 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [1], [true, true, true]⟩, ⟨[true, false, true, true, true], [2], [true, false, false]⟩,
   781299307404359526516538326082494, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3),
    (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.t0, 7), (.t1, 6), (.f2, 5),
    (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7),
    (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.fR, 10)]⟩
private def e308 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [1], [false, true]⟩, ⟨[false, true, true, false, true], [0], [false, false]⟩,
   1583054412539505395576580488890122, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.fR, 9)]⟩
private def e309 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [1], [true, true]⟩, ⟨[false, false, true, false, false], [2], [false, false, true]⟩,
   127055644521253511728798587131730, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e310 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [1], [false, false, true]⟩, ⟨[false, true, true, false, false], [0], [true, true, true]⟩,
   108403320294547006004286946043778, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e311 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [1], [false, true, false]⟩, ⟨[true, false, false, false, true], [1], [false, true]⟩,
   558490374014840928716789040580008, [
    (.fR, 9)]⟩
private def e312 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [1], [false, true, true]⟩, ⟨[true, true, false, true, false], [0], [true, true, false]⟩,
   902101022811108285773364880311114, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3),
    (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5),
    (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.fR, 10)]⟩
private def e313 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [1], [true, false, true]⟩, ⟨[false, true, true, false, true], [0], [false, true]⟩,
   55752723601941430064915732881734, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.fR, 10), (.fR, 9)]⟩
private def e314 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [1], [true, true, false]⟩, ⟨[false, true, true, false, true], [0], [false, true, true]⟩,
   563652855315214521301467439579200, [
    (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2),
    (.f0, 1)]⟩
private def e315 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [1], []⟩, ⟨[true, true, true, false, true], [0], []⟩,
   1865676797667392954133539186080980, [
    (.l1, 0), (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 6),
    (.tR, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.f1, 3),
    (.t0, 2), (.f1, 1)]⟩
private def e316 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [1], [false, false]⟩, ⟨[true, false, false, true, false], [1], [false]⟩,
   193326462531218369708229448899732, [
    (.fR, 8)]⟩
private def e317 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [1], [false, true]⟩, ⟨[false, true, true, false, true], [0], [true, true, false]⟩,
   136075919884743016854662553552096, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1)]⟩
private def e318 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [1], [false, true]⟩, ⟨[false, true, true, false, true], [0], [true, true]⟩,
   830393444805042938071392367884438, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.fR, 9)]⟩
private def e319 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [1], [true, false]⟩, ⟨[true, false, false, true, false], [1], [true]⟩,
   225058362387272543689410208726578, [
    (.fR, 8)]⟩
private def e320 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [1], [true, false]⟩, ⟨[false, true, true, true, false], [0], [false, false]⟩,
   190755747989394282636490989376638, [
    (.l1, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1)]⟩
private def e321 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [1], [true, true]⟩, ⟨[false, false, true, false, true], [2], [false, true, false]⟩,
   447176769557841495896409664276320, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.l0, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e322 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [1], [false, false, true]⟩, ⟨[false, true, true, false, true], [0], [true, false, true]⟩,
   136263234141808496030450389681392, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e323 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [1], [false, true, true]⟩, ⟨[false, false, true, false, false], [2], [true, true, false]⟩,
   325159592818379051169518290479972, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3),
    (.f2, 2), (.t1, 1), (.fR, 10)]⟩
private def e324 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [1], [true, true, false]⟩, ⟨[true, false, false, true, false], [1], [true, true]⟩,
   770966579020710246754197826046958, [
    (.fR, 9)]⟩
private def e325 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [1], [true, true, false]⟩, ⟨[false, true, true, true, false], [0], [false, false, true]⟩,
   1278519854155279756766728449260886, [
    (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2),
    (.f0, 1)]⟩
private def e326 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [1], [true]⟩, ⟨[false, true, true, true, false], [0], [true, true]⟩,
   1088403052990591695968519334351306, [
    (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1)]⟩
private def e327 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [1], [true]⟩, ⟨[false, false, true, true, false], [2], [false, true]⟩,
   85607112461995993107631236633762, [
    (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0),
    (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1)]⟩
private def e328 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [1], [true, true]⟩, ⟨[false, true, true, true, false], [0], [true, true, true]⟩,
   41161646461261605509693226395100, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1)]⟩
private def e329 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [1], [false, true, false]⟩, ⟨[true, false, false, true, true], [1], [false, true]⟩,
   72402605062474339429023357454062, [
    (.fR, 9)]⟩
private def e330 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [1], [false, true, true]⟩, ⟨[false, false, true, false, true], [2], [true, true, true]⟩,
   109385817149484405955918147127484, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3),
    (.f2, 2), (.t1, 1), (.fR, 10)]⟩
private def e331 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [1], [true, false, true]⟩, ⟨[false, true, true, true, false], [0], [true, true, false]⟩,
   341862218492643922789615978266678, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e332 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [1], [false]⟩, ⟨[true, false, true, false, false], [1], []⟩,
   123171459349446245630044854386532, [
    (.fR, 7)]⟩
private def e333 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [1], [true]⟩, ⟨[false, true, true, true, true], [0], [true, false]⟩,
   1467587857774087933096331408521158, [
    (.l1, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1)]⟩
private def e334 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [1], [false, true]⟩, ⟨[false, true, true, true, true], [0], [false, true, false]⟩,
   125360457047546451303906996799812, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1)]⟩
private def e335 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [1], [false, true]⟩, ⟨[false, true, true, true, true], [0], [false, true]⟩,
   7428567830865695969254601567020590, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1),
    (.fR, 9)]⟩
private def e336 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [1], [true, false, true]⟩, ⟨[false, true, true, true, true], [0], [true, false]⟩,
   64574644606732876030430047807326, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2),
    (.f0, 1), (.fR, 10), (.fR, 9)]⟩
private def e337 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [1], [false]⟩, ⟨[true, false, true, false, true], [1], []⟩,
   20898710962290451450743850399224, [
    (.fR, 7)]⟩
private def e338 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [1], [true, false]⟩, ⟨[true, false, true, false, true], [1], [true]⟩,
   260314646175502682579269027308693, [
    (.fR, 8)]⟩
private def e339 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [1], [false, true, true]⟩, ⟨[false, true, false, false, false], [2], [false, false, true]⟩,
   81014706348989110784622492827286, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3),
    (.t0, 2), (.t1, 1), (.fR, 10)]⟩
private def e340 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [1], [false, true, true]⟩, ⟨[true, true, true, true, false], [0], [false, false, true]⟩,
   71749885378363430071688358133290, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3),
    (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5),
    (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.fR, 10)]⟩
private def e341 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [1], [true, false, false]⟩, ⟨[true, false, true, false, true], [1], [true, false]⟩,
   151483106300244467231530839164442, [
    (.fR, 9)]⟩
private def e342 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [1], [true, true, false]⟩, ⟨[true, false, true, false, true], [1], [true, true]⟩,
   409836578881319782851649180986918, [
    (.fR, 9)]⟩
private def e343 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [1], [true, true, false]⟩, ⟨[true, false, false, false, false], [0], [false, true, true]⟩,
   32125105874554073188098574004010, [
    (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2),
    (.f1, 1)]⟩
private def e344 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [1], [false]⟩, ⟨[true, false, true, true, false], [1], []⟩,
   214225173493508821158973299298956, [
    (.fR, 7)]⟩
private def e345 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [1], [false, true]⟩, ⟨[true, false, false, false, false], [0], [true, true]⟩,
   239857441670766887362069445155914, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.fR, 9)]⟩
private def e346 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [1], [true, false]⟩, ⟨[true, false, true, true, false], [1], [true]⟩,
   660404977344508565089609169695305, [
    (.fR, 8)]⟩
private def e347 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [1], [true, true]⟩, ⟨[true, false, false, false, true], [0], [false, false, true]⟩,
   638958283280850519383488930934868, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1)]⟩
private def e348 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [1], [false, false, true]⟩, ⟨[true, false, false, false, false], [0], [true, false, true]⟩,
   442392330888637801887585753471540, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2),
    (.f1, 1), (.fR, 10)]⟩
private def e349 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [1], [false, true, true]⟩, ⟨[false, true, false, false, true], [2], [false, true, false]⟩,
   109385817149484405955918147127484, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3),
    (.t0, 2), (.t1, 1), (.fR, 10)]⟩
private def e350 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [1], [false]⟩, ⟨[true, false, false, false, true], [0], [true]⟩,
   1447724243145499902691125220975326, [
    (.l1, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1)]⟩
private def e351 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [1], [true]⟩, ⟨[true, false, false, false, true], [0], [true, true]⟩,
   804465738579172631814773441016156, [
    (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1)]⟩
private def e352 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [1], [false, false]⟩, ⟨[true, false, true, true, true], [1], [false]⟩,
   565937716370176542902788885087044, [
    (.fR, 8)]⟩
private def e353 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [1], [false, false]⟩, ⟨[true, false, true, true, true], [1], []⟩,
   393818242300535270530009507410966, [
    (.fR, 8), (.fR, 7)]⟩
private def e354 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [1], [false, true]⟩, ⟨[true, false, false, false, true], [0], [true, false]⟩,
   164162092334156894187417427725222, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1),
    (.fR, 9)]⟩
private def e355 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [1], [true, false]⟩, ⟨[true, false, false, false, true], [0], [true, true]⟩,
   198151030626150395630424821814714, [
    (.l1, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1)]⟩
private def e356 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [1], [false, false, false]⟩, ⟨[true, false, true, true, true], [1], [false]⟩,
   67503966357220543395879365470560, [
    (.fR, 9), (.fR, 8)]⟩
private def e357 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [1], [false, true, false]⟩, ⟨[true, false, true, true, true], [1], [false, true]⟩,
   540735489503657031008333514771306, [
    (.fR, 9)]⟩
private def e358 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [1], [false, true, true]⟩, ⟨[true, true, true, true, true], [2], [true, true, false]⟩,
   120831985712281462954422791827050, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3),
    (.t0, 2), (.t1, 1), (.l2, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5),
    (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6),
    (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.fR, 10)]⟩
private def e359 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [1], [true, true, false]⟩, ⟨[true, false, true, true, true], [1], [true, true]⟩,
   135810078962178459647804553565104, [
    (.fR, 9)]⟩
private def e360 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [1], [false]⟩, ⟨[true, true, false, false, false], [1], []⟩,
   10449355481145225725371925199612, [
    (.fR, 7)]⟩
private def e361 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [1], [true]⟩, ⟨[true, false, false, true, false], [0], [true, false]⟩,
   1448818167865160149655782571111508, [
    (.l1, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1)]⟩
private def e362 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [1], [false, true]⟩, ⟨[true, false, false, true, false], [0], [false, true, false]⟩,
   900748704595808983222957514725584, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1)]⟩
private def e363 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [1], [false, false, true]⟩, ⟨[true, false, false, true, false], [0], [false, false, true]⟩,
   170339799938667733904000802908106, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2),
    (.f1, 1), (.fR, 10)]⟩
private def e364 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [1], [false, true, true]⟩, ⟨[false, true, false, true, true], [2], [true, false, false]⟩,
   43378774577868134900392703833092, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3),
    (.t0, 2), (.t1, 1), (.fR, 10)]⟩
private def e365 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [1], [true, false, true]⟩, ⟨[true, false, false, true, false], [0], [true, false]⟩,
   107410373122479601511034695919876, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2),
    (.f1, 1), (.fR, 10), (.fR, 9)]⟩
private def e366 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [1], []⟩, ⟨[true, false, false, true, true], [0], [false]⟩,
   304721753638880743258696167851424, [
    (.l1, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1)]⟩
private def e367 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [1], [true, true]⟩, ⟨[true, false, false, true, true], [0], [false, true, true]⟩,
   654745218801677506656046181180376, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1)]⟩
private def e368 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [1], [true, false, true]⟩, ⟨[true, false, false, true, true], [0], [false, true]⟩,
   84081587404902563939425781639340, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2),
    (.f1, 1), (.fR, 10), (.fR, 9)]⟩
private def e369 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [1], [true, true, false]⟩, ⟨[true, false, false, true, true], [0], [false, true, true]⟩,
   165108123759367484742565786227816, [
    (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2),
    (.f1, 1)]⟩
private def e370 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [1], [false]⟩, ⟨[true, true, false, true, false], [1], []⟩,
   150190817207761563986480633862952, [
    (.fR, 7)]⟩
private def e371 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [1], [true, true]⟩, ⟨[true, false, true, false, false], [0], [false, false, true]⟩,
   850463671371680873439348811329504, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1)]⟩
private def e372 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [1], [false, false, false]⟩, ⟨[true, true, false, true, false], [1], [false]⟩,
   124297551263206158533718929141490, [
    (.fR, 9), (.fR, 8)]⟩
private def e373 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [1], [true, true, true]⟩, ⟨[false, false, false, true, false], [1], [true, true, false]⟩,
   228110890048128353536772692045314, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3),
    (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5),
    (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.fR, 11), (.fR, 10)]⟩
private def e374 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [1], []⟩, ⟨[false, true, true, true, true], [2], [false]⟩,
   7639733697655020441759054962789808, [
    (.l1, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 7),
    (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e375 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [1], [false]⟩, ⟨[true, false, true, false, false], [0], [true]⟩,
   10449355481145225725371925199612, [
    (.l1, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1)]⟩
private def e376 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [1], [true, true]⟩, ⟨[true, false, true, false, false], [0], [true, true, true]⟩,
   323740087969294181155432710790566, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1)]⟩
private def e377 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [1], [true, true]⟩, ⟨[false, true, true, true, true], [2], [false, true, true]⟩,
   6776041973819090420797450968822, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1),
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e378 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [1], [true, true, false]⟩, ⟨[true, false, true, false, false], [0], [true, true, true]⟩,
   111745437237138886554616182535296, [
    (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2),
    (.f1, 1)]⟩
private def e379 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [1], []⟩, ⟨[false, false, true, false, true], [0], []⟩,
   903485727743132066482077483562746, [
    (.l1, 0), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 5),
    (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1)]⟩
private def e380 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [1], [true, false]⟩, ⟨[true, true, true, false, false], [1], [true]⟩,
   644617031680040729859593324886009, [
    (.fR, 8)]⟩
private def e381 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [1], [true, true]⟩, ⟨[true, false, true, false, true], [0], [true, false, true]⟩,
   24413139507093271501079251723386, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1)]⟩
private def e382 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [1], [false, false, true]⟩, ⟨[true, false, true, false, true], [0], [false, false, true]⟩,
   21397202345794731689534902505208, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2),
    (.f1, 1), (.fR, 10)]⟩
private def e383 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [1], [true, false, false]⟩, ⟨[true, true, true, false, false], [1], [true, false]⟩,
   51894946200731819104695571687428, [
    (.fR, 9)]⟩
private def e384 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [1], [true, false, true]⟩, ⟨[true, false, true, false, true], [0], [true, false, false]⟩,
   167182948243499330391318601771872, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2),
    (.f1, 1), (.fR, 10)]⟩
private def e385 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [1], [true, true, true]⟩, ⟨[true, true, true, true, true], [1], [false, true, false]⟩,
   488525878287663496681507946728446, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3),
    (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.f1, 7), (.f0, 6), (.f0, 5),
    (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8),
    (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.t2, 10),
    (.f2, 9), (.t1, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0),
    (.tR, 12), (.f2, 11), (.f1, 10), (.f0, 9), (.f0, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3),
    (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 12), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.t1, 7), (.t2, 6),
    (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 12), (.tR, 11), (.t2, 10), (.f2, 9),
    (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 11),
    (.f2, 10), (.f1, 9), (.t0, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1),
    (.l2, 0), (.fR, 12), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4),
    (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 12), (.f2, 11), (.f1, 10), (.f0, 9), (.t0, 8), (.t1, 7),
    (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 12), (.tR, 11), (.f2, 10),
    (.t1, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.fR, 11),
    (.fR, 10)]⟩
private def e386 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [1], [true]⟩, ⟨[true, false, true, true, false], [0], [false, true]⟩,
   132659570226536507897760006397464, [
    (.l1, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1)]⟩
private def e387 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [1], [false, true, true]⟩, ⟨[true, false, false, false, true], [2], [false, false, true]⟩,
   27370038211868840263207280549514, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3),
    (.t1, 2), (.t2, 1), (.fR, 10)]⟩
private def e388 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [1], [true, true, true]⟩, ⟨[true, true, false, false, false], [1], [false, false, true]⟩,
   98647510545766459458064581146748, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3),
    (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.f1, 5),
    (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 12), (.f2, 11), (.f1, 10), (.t0, 9), (.f1, 8),
    (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 12), (.tR, 11),
    (.t2, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1),
    (.l1, 0), (.tR, 12), (.t2, 11), (.t2, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4),
    (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 12), (.t2, 11), (.t2, 10), (.t2, 9), (.t2, 8), (.f2, 7),
    (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0), (.tR, 13), (.t2, 12), (.t2, 11),
    (.t2, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 13), (.t2, 12), (.t2, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.t0, 7), (.f1, 6), (.t0, 5),
    (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 14), (.t2, 13), (.f2, 12), (.t1, 11), (.f2, 10),
    (.t1, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.tR, 15), (.f2, 14), (.f1, 13), (.f0, 12), (.f0, 11), (.t0, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.t0, 6),
    (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 15), (.tR, 14), (.f2, 13), (.f1, 12),
    (.t0, 11), (.f1, 10), (.f0, 9), (.t0, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2),
    (.t1, 1), (.l2, 0), (.fR, 15), (.tR, 14), (.t2, 13), (.t2, 12), (.f2, 11), (.t1, 10), (.f2, 9), (.f1, 8),
    (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.tR, 14), (.t2, 13),
    (.f2, 12), (.f1, 11), (.f0, 10), (.t0, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.t0, 3),
    (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 15), (.f2, 14), (.t1, 13), (.f2, 12), (.t1, 11), (.t2, 10), (.f2, 9),
    (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 16),
    (.fR, 15), (.fR, 14), (.fR, 13), (.tR, 12), (.f2, 11), (.t1, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6),
    (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 12), (.fR, 11), (.fR, 10), (.tR, 9),
    (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e389 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [1], [false]⟩, ⟨[true, true, true, true, false], [1], []⟩,
   95563409524030491085813300133010, [
    (.fR, 7)]⟩
private def e390 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [1], [false, false]⟩, ⟨[true, true, true, true, false], [1], []⟩,
   480975040857291734332617954943860, [
    (.fR, 8), (.fR, 7)]⟩
private def e391 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [1], [true, true]⟩, ⟨[true, false, true, true, true], [0], [false, false, true]⟩,
   40652122626948897928295276444862, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1)]⟩
private def e392 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [1], [false, false, false]⟩, ⟨[true, true, true, true, false], [1], [false]⟩,
   68363032755623536186980632810574, [
    (.fR, 9), (.fR, 8)]⟩
private def e393 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [1], [false, false, true]⟩, ⟨[true, false, true, true, false], [0], [true, false, true]⟩,
   44623795509727175654979351106398, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.f2, 2),
    (.f1, 1), (.fR, 10)]⟩
private def e394 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [1], [false, true, false]⟩, ⟨[true, true, true, true, false], [1], [false, true]⟩,
   274318165761136763873444111152554, [
    (.fR, 9)]⟩
private def e395 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [1], [true, false, true]⟩, ⟨[true, false, true, true, true], [0], [false, false]⟩,
   12916995086194704584311084769184, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2),
    (.f1, 1), (.fR, 10), (.fR, 9)]⟩
private def e396 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [1], [true, true, false]⟩, ⟨[true, false, true, true, true], [0], [false, false, true]⟩,
   111745437237138886554616182535296, [
    (.l1, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2),
    (.f1, 1)]⟩
private def e397 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [1], [true, true, true]⟩, ⟨[false, false, true, false, false], [0], [true, false, true]⟩,
   573696076217973693304093419803814, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3),
    (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5),
    (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8),
    (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.fR, 10)]⟩
private def e398 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [1], []⟩, ⟨[true, false, false, true, true], [2], [true]⟩,
   719438706901706465239449525661614, [
    (.l1, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 7),
    (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1)]⟩
private def e399 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [1], [true]⟩, ⟨[true, false, true, true, true], [0], [true, true]⟩,
   1030014574697997902070490640497098, [
    (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1)]⟩
private def e400 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [1], [true]⟩, ⟨[true, false, false, true, true], [2], [true, true]⟩,
   6433132594273109374886889453893892, [
    (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1)]⟩
private def e401 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [1], [false, true]⟩, ⟨[true, false, true, true, true], [0], [true, false]⟩,
   1228323387385039424107102964116758, [
    (.l1, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1),
    (.fR, 9)]⟩
private def e402 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [1], [true, true]⟩, ⟨[true, false, true, true, true], [0], [true, true, true]⟩,
   742857866273472637076284050692478, [
    (.l1, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1)]⟩
private def e403 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [1], [false, false, true]⟩, ⟨[true, false, true, true, true], [0], [false, true, true]⟩,
   178645556580833594690223082113564, [
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2),
    (.f1, 1), (.fR, 10)]⟩
private def e404 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [1], [false, true, false]⟩, ⟨[true, true, true, true, true], [1], [false, true]⟩,
   214207712526526732808063835575892, [
    (.fR, 9)]⟩
private def e405 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [1], [false, true, true]⟩, ⟨[true, false, false, true, true], [2], [false, true, true]⟩,
   10375253292059999372629982185896, [
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.t1, 2), (.t2, 1), (.fR, 10)]⟩
private def e406 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [1], [true, true, false]⟩, ⟨[true, true, true, true, true], [1], [true, true]⟩,
   53362686522228598187949603692520, [
    (.fR, 9)]⟩
private def e407 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [2], [true]⟩, ⟨[true, true, false, false, false], [0], [true, false]⟩,
   754146302497150630772996822317230, [
    (.l2, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1)]⟩
private def e408 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [2], [true, false]⟩, ⟨[false, false, false, false, false], [2], [true]⟩,
   27296161637094855992513197269900, [
    (.fR, 8)]⟩
private def e409 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [2], [false, false, true]⟩, ⟨[true, true, false, false, false], [0], [false, false, true]⟩,
   155114985726162246676316563563912, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.fR, 10)]⟩
private def e410 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [2], [false, true, true]⟩, ⟨[true, false, true, false, false], [2], [true, false, false]⟩,
   577225075276859554595578239720954, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3),
    (.t1, 2), (.t2, 1), (.fR, 10)]⟩
private def e411 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [2], [true, true, true]⟩, ⟨[false, false, true, false, true], [0], [true, true, true]⟩,
   906995786293497601650975308046090, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3),
    (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.t0, 7), (.f1, 6), (.t0, 5),
    (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8),
    (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.fR, 11), (.fR, 10)]⟩
private def e412 : PadEdge :=
  ⟨⟨[false, false, false, false, false], [2], [true, true, true]⟩, ⟨[true, true, false, false, false], [1], [true, true, true]⟩,
   228110890048128353536772692045314, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3),
    (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.t0, 7), (.f1, 6), (.t0, 5),
    (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.fR, 12), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8),
    (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10),
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e413 : PadEdge :=
  ⟨⟨[false, false, false, false, true], [2], []⟩, ⟨[true, true, false, false, true], [0], []⟩,
   4257738083243773716806523213555258, [
    (.l2, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.fR, 7)]⟩
private def e414 : PadEdge :=
  ⟨⟨[false, false, false, false, true], [2], [false]⟩, ⟨[false, false, false, false, true], [2], []⟩,
   20210656002633904153900099383012, [
    (.fR, 7)]⟩
private def e415 : PadEdge :=
  ⟨⟨[false, false, false, false, true], [2], [true]⟩, ⟨[true, true, false, false, true], [0], [false, true]⟩,
   513398978741656126825924773545058, [
    (.l2, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1)]⟩
private def e416 : PadEdge :=
  ⟨⟨[false, false, false, false, true], [2], [false, true]⟩, ⟨[true, true, false, false, true], [0], [false, false]⟩,
   870740844030111384706613484728910, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.fR, 9)]⟩
private def e417 : PadEdge :=
  ⟨⟨[false, false, false, false, true], [2], [true, false, false]⟩, ⟨[false, false, false, false, true], [2], [true, false]⟩,
   64699139153107952994993716864670, [
    (.fR, 9)]⟩
private def e418 : PadEdge :=
  ⟨⟨[false, false, false, false, true], [2], [true, true, false]⟩, ⟨[false, false, false, false, true], [2], [true, true]⟩,
   58290381772932336125427603876162, [
    (.fR, 9)]⟩
private def e419 : PadEdge :=
  ⟨⟨[false, false, false, true, false], [2], [false, true]⟩, ⟨[true, true, false, false, true], [0], [true, true]⟩,
   741894990735365185245330646177116, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1),
    (.fR, 9)]⟩
private def e420 : PadEdge :=
  ⟨⟨[false, false, false, true, false], [2], [false, true, true]⟩, ⟨[true, false, true, true, false], [2], [true, true, false]⟩,
   51894946200731819104695571687428, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3),
    (.t1, 2), (.t2, 1), (.fR, 10)]⟩
private def e421 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [2], [false]⟩, ⟨[false, false, false, true, true], [2], []⟩,
   166223461601494835917943162359722, [
    (.fR, 7)]⟩
private def e422 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [2], [true]⟩, ⟨[true, true, false, true, false], [0], [true, true]⟩,
   1064675452695475504946621596429716, [
    (.l2, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1)]⟩
private def e423 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [2], [true, false]⟩, ⟨[true, true, false, true, false], [0], [true, true]⟩,
   73239418521279814503237755170158, [
    (.l2, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1)]⟩
private def e424 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [2], [true, true]⟩, ⟨[true, true, false, true, false], [0], [true, true, true]⟩,
   1008667765858402884326464491083544, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1)]⟩
private def e425 : PadEdge :=
  ⟨⟨[false, false, false, true, true], [2], [true, true, true]⟩, ⟨[true, false, true, false, false], [0], [true, true]⟩,
   134505097852345387990817856655746, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3),
    (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5),
    (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 12), (.t2, 11), (.f2, 10), (.t1, 9), (.f2, 8),
    (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 12), (.f2, 11),
    (.f1, 10), (.f0, 9), (.t0, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.fR, 13), (.tR, 12), (.f2, 11), (.t1, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5),
    (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.fR, 12), (.fR, 11), (.fR, 10), (.fR, 9)]⟩
private def e426 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [2], []⟩, ⟨[false, false, false, false, true], [2], []⟩,
   1974965726840665210573500654552684, [
    (.l2, 0), (.fR, 7), (.fR, 6), (.tR, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 5),
    (.tR, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5),
    (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1)]⟩
private def e427 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [2], [false]⟩, ⟨[false, false, true, false, false], [2], []⟩,
   429368792248430315053304435350176, [
    (.fR, 7)]⟩
private def e428 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [2], [true]⟩, ⟨[true, true, false, true, true], [0], [true, false]⟩,
   465676736646123898686765140078658, [
    (.l2, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1)]⟩
private def e429 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [2], [false, true]⟩, ⟨[true, true, false, true, true], [0], [false, true, false]⟩,
   76820937241951413275496848659194, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1)]⟩
private def e430 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [2], [true, false]⟩, ⟨[false, false, true, false, false], [2], [true]⟩,
   8540279368171861508244038305488, [
    (.fR, 8)]⟩
private def e431 : PadEdge :=
  ⟨⟨[false, false, true, false, false], [2], [true, true, false]⟩, ⟨[true, true, false, true, true], [0], [true, false, true]⟩,
   266869211045446715044090686603810, [
    (.l2, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2),
    (.f1, 1)]⟩
private def e432 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [2], []⟩, ⟨[true, true, true, false, false], [0], [false]⟩,
   473885539859588711574896680009698, [
    (.l2, 0), (.tR, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1)]⟩
private def e433 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [2], [true]⟩, ⟨[true, true, true, false, false], [0], [false, true]⟩,
   681077857748241545893639949094702, [
    (.l2, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1)]⟩
private def e434 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [2], [false, false]⟩, ⟨[false, false, true, false, true], [2], []⟩,
   20210656002633904153900099383012, [
    (.fR, 8), (.fR, 7)]⟩
private def e435 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [2], [true, false]⟩, ⟨[false, false, true, false, true], [2], [true]⟩,
   219149100393303758330266840938084, [
    (.fR, 8)]⟩
private def e436 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [2], [true, true]⟩, ⟨[true, true, true, false, false], [0], [false, true, true]⟩,
   74662236174535983545723090840070, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1)]⟩
private def e437 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [2], [false, false, true]⟩, ⟨[true, true, false, true, true], [0], [true, true, true]⟩,
   72973279157199995674991719754712, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.fR, 10)]⟩
private def e438 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [2], [false, false, true]⟩, ⟨[true, true, false, false, true], [2], [true, true, true]⟩,
   135335404128979853542028917858488, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2),
    (.f1, 1), (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.t2, 2), (.t2, 1)]⟩
private def e439 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [2], [false, true, false]⟩, ⟨[false, false, true, false, true], [2], [false, true]⟩,
   447176769557841495896409664276320, [
    (.fR, 9)]⟩
private def e440 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [2], [false, true, true]⟩, ⟨[true, true, false, true, false], [2], [false, false, true]⟩,
   72402605062474339429023357454062, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3),
    (.t2, 2), (.t2, 1), (.fR, 10)]⟩
private def e441 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [2], [true, false, false]⟩, ⟨[false, false, true, false, true], [2], [true]⟩,
   8540279368171861508244038305488, [
    (.fR, 9), (.fR, 8)]⟩
private def e442 : PadEdge :=
  ⟨⟨[false, false, true, false, true], [2], [true, true, false]⟩, ⟨[false, false, true, false, true], [2], [true, true]⟩,
   29145190886466168062713801938081, [
    (.fR, 9)]⟩
private def e443 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [2], [true, true]⟩, ⟨[true, true, true, false, true], [0], [false, false, true]⟩,
   335101035630581655206892908220771, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1)]⟩
private def e444 : PadEdge :=
  ⟨⟨[false, false, true, true, false], [2], [true, true, false]⟩, ⟨[true, true, true, false, true], [0], [false, false, true]⟩,
   451881105213765240200472867699723, [
    (.l2, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2),
    (.f1, 1)]⟩
private def e445 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [2], [false]⟩, ⟨[false, false, true, true, true], [2], []⟩,
   230769672532412769697853213235570, [
    (.fR, 7)]⟩
private def e446 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [2], [false]⟩, ⟨[true, true, true, false, true], [0], [true]⟩,
   7174394532116070068922540904452546, [
    (.l2, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1)]⟩
private def e447 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [2], [false, true]⟩, ⟨[true, true, true, false, true], [0], [true, false, false]⟩,
   741894990735365185245330646177116, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1)]⟩
private def e448 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [2], [true, true]⟩, ⟨[true, true, true, false, true], [0], [true, true, true]⟩,
   1012470701147854454461385267516592, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1)]⟩
private def e449 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [2], [true, true]⟩, ⟨[true, true, true, false, false], [2], [true, true, true]⟩,
   464470308375455325922054394773242, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e450 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [2], [false, false, true]⟩, ⟨[true, true, true, false, true], [0], [false, true, true]⟩,
   750294717304163797054885304236584, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2),
    (.f1, 1), (.fR, 10)]⟩
private def e451 : PadEdge :=
  ⟨⟨[false, false, true, true, true], [2], [true, true, true]⟩, ⟨[true, true, true, true, true], [2], [true, true]⟩,
   154238287010094593887430771477592, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2),
    (.f1, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3),
    (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5),
    (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 12), (.t2, 11), (.t2, 10), (.f2, 9), (.t1, 8),
    (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 12), (.t2, 11),
    (.f2, 10), (.f1, 9), (.t0, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1),
    (.l1, 0), (.tR, 13), (.f2, 12), (.t1, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5),
    (.t2, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 13), (.fR, 12), (.tR, 11), (.t2, 10), (.f2, 9),
    (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0), (.tR, 12),
    (.f2, 11), (.t1, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.fR, 13), (.fR, 12), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.f1, 7), (.t0, 6),
    (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8),
    (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.t2, 10),
    (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0),
    (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2),
    (.t1, 1), (.l2, 0), (.tR, 12), (.f2, 11), (.t1, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5),
    (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 12), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8),
    (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.fR, 10), (.fR, 9)]⟩
private def e452 : PadEdge :=
  ⟨⟨[false, true, false, false, false], [2], [true]⟩, ⟨[true, true, true, true, false], [0], [true]⟩,
   1112896769569403688589373608448112, [
    (.l2, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.fR, 8)]⟩
private def e453 : PadEdge :=
  ⟨⟨[false, true, false, false, false], [2], [true, false]⟩, ⟨[false, true, false, false, false], [2], [true]⟩,
   1169253795706036427803215750012648, [
    (.fR, 8)]⟩
private def e454 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [2], []⟩, ⟨[true, true, true, true, true], [0], [false]⟩,
   1738177239428464499465404688064852, [
    (.l2, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1)]⟩
private def e455 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [2], [false]⟩, ⟨[true, true, true, true, true], [0], [false]⟩,
   1267207574149200503991480865847166, [
    (.l2, 0), (.fR, 8), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1)]⟩
private def e456 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [2], [true, true]⟩, ⟨[true, true, true, true, true], [0], [false, true, true]⟩,
   1365818903213844733123719166784634, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1)]⟩
private def e457 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [2], [true, true]⟩, ⟨[true, true, true, true, true], [2], [false, false, true]⟩,
   64926501489557282978304901809180, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.l0, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1)]⟩
private def e458 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [2], [false, false, false]⟩, ⟨[false, true, false, false, true], [2], [false, false]⟩,
   20210656002633904153900099383012, [
    (.fR, 9)]⟩
private def e459 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [2], [false, false, false]⟩, ⟨[false, true, false, false, true], [2], [false]⟩,
   841358824711018735594895849160786, [
    (.fR, 9), (.fR, 8)]⟩
private def e460 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [2], [false, false, true]⟩, ⟨[true, true, true, true, false], [2], [false, true, true]⟩,
   34435760634663533633095928872998, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2),
    (.f1, 1), (.l0, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3),
    (.t2, 2), (.t2, 1)]⟩
private def e461 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [2], [false, true, false]⟩, ⟨[false, true, false, false, true], [2], [false, true]⟩,
   109385817149484405955918147127484, [
    (.fR, 9)]⟩
private def e462 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [2], [true, false, false]⟩, ⟨[false, true, false, false, true], [2], [true, false]⟩,
   17080558736343723016488076610976, [
    (.fR, 9)]⟩
private def e463 : PadEdge :=
  ⟨⟨[false, true, false, false, true], [2], [true, true, false]⟩, ⟨[false, true, false, false, true], [2], [true, true]⟩,
   894664116376729332893216886101796, [
    (.fR, 9)]⟩
private def e464 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [2], [false, true]⟩, ⟨[true, true, true, true, true], [0], [true, true, false]⟩,
   25833990172389409168622169538368, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1)]⟩
private def e465 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [2], [false, true]⟩, ⟨[true, true, true, true, true], [0], [true, true]⟩,
   397730084299880479641581650914222, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.f1, 1),
    (.fR, 9)]⟩
private def e466 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [2], [true, false]⟩, ⟨[false, true, false, true, false], [2], [true]⟩,
   35836441005266717500757235575388, [
    (.fR, 8)]⟩
private def e467 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [2], [true, true]⟩, ⟨[false, false, false, false, false], [1], [false, false, true]⟩,
   135873038534619227476070836550220, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1)]⟩
private def e468 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [2], [true, true]⟩, ⟨[false, false, false, false, false], [0], [false, false, true]⟩,
   650311290315550288686907131603600, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e469 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [2], [false, false, true]⟩, ⟨[true, true, true, true, true], [0], [true, false, true]⟩,
   42034923177499817209314592644762, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2),
    (.f1, 1), (.fR, 10)]⟩
private def e470 : PadEdge :=
  ⟨⟨[false, true, false, true, false], [2], [true, true, true]⟩, ⟨[true, false, false, false, false], [1], [false, true, false]⟩,
   3013664428105792070329501211776878, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.f0, 6),
    (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.fR, 11), (.fR, 10)]⟩
private def e471 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [2], [false, false]⟩, ⟨[false, true, false, true, true], [2], []⟩,
   20210656002633904153900099383012, [
    (.fR, 8), (.fR, 7)]⟩
private def e472 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [2], [true, false]⟩, ⟨[false, true, false, true, true], [2], [true]⟩,
   17080558736343723016488076610976, [
    (.fR, 8)]⟩
private def e473 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [2], [false, true, true]⟩, ⟨[true, true, false, true, false], [0], [false, false, true]⟩,
   6776041973819090420797450968822, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6),
    (.f0, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8),
    (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10),
    (.f1, 9), (.f0, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
    (.fR, 12), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3),
    (.t0, 2), (.f1, 1), (.fR, 11), (.fR, 10)]⟩
private def e474 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [2], [true, false, false]⟩, ⟨[false, true, false, true, true], [2], [true]⟩,
   34838495209696273392148665527604, [
    (.fR, 9), (.fR, 8)]⟩
private def e475 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [2], [true, true, false]⟩, ⟨[false, true, false, true, true], [2], [true, true]⟩,
   58290381772932336125427603876162, [
    (.fR, 9)]⟩
private def e476 : PadEdge :=
  ⟨⟨[false, true, false, true, true], [2], [true, true, true]⟩, ⟨[false, false, false, true, true], [2], [false, true]⟩,
   183822213349686585294433225977126, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.f0, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6),
    (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 12), (.t2, 11), (.f2, 10), (.f1, 9),
    (.f0, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 12),
    (.f2, 11), (.t1, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2),
    (.t1, 1), (.fR, 12), (.fR, 11), (.fR, 10), (.fR, 9)]⟩
private def e477 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [2], [false, true]⟩, ⟨[false, false, false, false, true], [1], [false, true, false]⟩,
   274318165761136763873444111152554, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1)]⟩
private def e478 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [2], [false, true]⟩, ⟨[false, false, false, false, true], [1], [false, true]⟩,
   536951674923418126213550616533778, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.fR, 9)]⟩
private def e479 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [2], [false, false, false]⟩, ⟨[false, true, true, false, false], [2], [false]⟩,
   160676373648901767531529641404778, [
    (.fR, 9), (.fR, 8)]⟩
private def e480 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [2], [false, false, true]⟩, ⟨[false, false, false, false, true], [1], [false, false, true]⟩,
   130168831602155910083283842233086, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2),
    (.f2, 1), (.fR, 10)]⟩
private def e481 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [2], [true, true, false]⟩, ⟨[false, true, true, false, false], [2], [true, true]⟩,
   2850465992770044096186546324651, [
    (.fR, 9)]⟩
private def e482 : PadEdge :=
  ⟨⟨[false, true, true, false, false], [2], [true, true, false]⟩, ⟨[false, false, false, false, true], [1], [true, false, true]⟩,
   29929064253792667787418939381960, [
    (.l2, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.t1, 2),
    (.f2, 1)]⟩
private def e483 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [2], [false]⟩, ⟨[false, true, true, false, true], [2], []⟩,
   864189353615321162054570786096502, [
    (.fR, 7)]⟩
private def e484 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [2], [true, false]⟩, ⟨[false, false, false, true, false], [1], [false, true]⟩,
   47506817639728760146413296652912, [
    (.l2, 0), (.fR, 9), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1)]⟩
private def e485 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [2], [true, true]⟩, ⟨[true, false, false, true, false], [1], [true, true, false]⟩,
   2161231870413128890075542457843140, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3),
    (.f0, 2), (.t0, 1), (.fR, 10)]⟩
private def e486 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [2], [false, true, true]⟩, ⟨[true, false, false, true, false], [1], [false, true, true]⟩,
   391166635389995322225043733774364, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.f0, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6),
    (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.fR, 10)]⟩
private def e487 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [2], [true, false, false]⟩, ⟨[false, true, true, false, true], [2], [true, false]⟩,
   76369515787569995640649777942194, [
    (.fR, 9)]⟩
private def e488 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [2], [true, true, false]⟩, ⟨[false, true, true, false, true], [2], [true, true]⟩,
   2239608778385674657144421698597314, [
    (.fR, 9)]⟩
private def e489 : PadEdge :=
  ⟨⟨[false, true, true, false, true], [2], [true, true, true]⟩, ⟨[true, true, false, true, true], [0], [true, true, true]⟩,
   1791445439933565262878371629522998, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6),
    (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 12), (.f2, 11), (.f1, 10), (.t0, 9),
    (.t1, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 12),
    (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2),
    (.t1, 1), (.l2, 0), (.tR, 12), (.f2, 11), (.t1, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5),
    (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.fR, 12), (.fR, 11), (.fR, 10)]⟩
private def e490 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [2], []⟩, ⟨[false, false, false, true, false], [0], [true]⟩,
   72932757319683721341305099671476, [
    (.l2, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 7),
    (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1)]⟩
private def e491 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [2], [false]⟩, ⟨[false, true, true, true, false], [2], []⟩,
   94643865969176210879064152183370, [
    (.fR, 7)]⟩
private def e492 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [2], [false]⟩, ⟨[false, false, false, true, true], [1], []⟩,
   1705025214340248907955631723015312, [
    (.l2, 0), (.fR, 8), (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1)]⟩
private def e493 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [2], [true]⟩, ⟨[false, false, false, true, true], [1], [false]⟩,
   16751021287261729173460742122824, [
    (.l2, 0), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.fR, 8)]⟩
private def e494 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [2], [false, true, false]⟩, ⟨[false, true, true, true, false], [2], [false, true]⟩,
   793919906788159971431116636069716, [
    (.fR, 9)]⟩
private def e495 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [2], [false, true, true]⟩, ⟨[true, false, false, true, true], [1], [false, true, false]⟩,
   72402605062474339429023357454062, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6),
    (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1)]⟩
private def e496 : PadEdge :=
  ⟨⟨[false, true, true, true, false], [2], [true, true, true]⟩, ⟨[true, false, false, true, true], [1], [true, false, true]⟩,
   328945223406449218205304893497494, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.f2, 5), (.f1, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.f1, 6),
    (.t0, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.fR, 11), (.fR, 10)]⟩
private def e497 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [2], []⟩, ⟨[false, false, false, true, false], [0], [true, true]⟩,
   6728558964382693541439019149814512, [
    (.l2, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1)]⟩
private def e498 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [2], [false]⟩, ⟨[false, true, true, true, true], [2], []⟩,
   6289644065596659542131563622324314, [
    (.fR, 7)]⟩
private def e499 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [2], [true]⟩, ⟨[false, false, false, true, false], [0], [true, true, true]⟩,
   260592941332712945202151549003152, [
    (.l2, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2), (.f0, 1)]⟩
private def e500 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [2], [true, false]⟩, ⟨[false, true, true, true, true], [2], [true]⟩,
   37402977516013097002480519594770, [
    (.fR, 8)]⟩
private def e501 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [2], [false, false, true]⟩, ⟨[true, false, false, true, true], [1], [true, true, true]⟩,
   78139851684023939133736795380114, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5),
    (.f1, 4), (.f0, 3), (.f0, 2), (.t0, 1), (.fR, 10)]⟩
private def e502 : PadEdge :=
  ⟨⟨[false, true, true, true, true], [2], [true, false, false]⟩, ⟨[false, true, true, true, true], [2], [true]⟩,
   8540279368171861508244038305488, [
    (.fR, 9), (.fR, 8)]⟩
private def e503 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [2], [false, true]⟩, ⟨[false, false, true, false, false], [1], [false, true, false]⟩,
   804587895716057522361068776943220, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1)]⟩
private def e504 : PadEdge :=
  ⟨⟨[true, false, false, false, false], [2], [false, false, true]⟩, ⟨[false, false, false, true, true], [0], [false, false, true]⟩,
   2539619749063599341916599650314, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.f0, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.f1, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.fR, 10)]⟩
private def e505 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [2], []⟩, ⟨[false, false, true, false, true], [1], []⟩,
   244616319974034527260902419903010, [
    (.l2, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.fR, 7)]⟩
private def e506 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [2], [true, true]⟩, ⟨[false, false, true, false, true], [1], [false, true, true]⟩,
   33003521285808135527762721647196, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1)]⟩
private def e507 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [2], [true, true]⟩, ⟨[true, false, true, true, false], [1], [false, false, true]⟩,
   667534847088086476838532851681628, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3),
    (.f0, 2), (.t0, 1), (.fR, 10)]⟩
private def e508 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [2], [false, true, true]⟩, ⟨[true, false, true, false, true], [1], [true, true]⟩,
   6776041973819090420797450968822, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4),
    (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6),
    (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.fR, 10), (.fR, 9)]⟩
private def e509 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [2], [true, false, true]⟩, ⟨[false, false, true, false, true], [1], [false, true]⟩,
   38636361369271864396301387276190, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.fR, 10), (.fR, 9)]⟩
private def e510 : PadEdge :=
  ⟨⟨[true, false, false, false, true], [2], [true, true, true]⟩, ⟨[false, true, false, false, true], [2], [false, false, false]⟩,
   604266662981009876893819088200422, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6),
    (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 12), (.f2, 11), (.t1, 10), (.f2, 9),
    (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 12),
    (.fR, 11), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2),
    (.t1, 1)]⟩
private def e511 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [2], []⟩, ⟨[false, false, true, true, false], [1], []⟩,
   414716953262825721980753357810190, [
    (.l2, 0), (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1)]⟩
private def e512 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [2], [false, true]⟩, ⟨[false, false, true, false, true], [1], [true, true, false]⟩,
   276853560996506371297181968763112, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2), (.f2, 1)]⟩
private def e513 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [2], [false, false, true]⟩, ⟨[false, false, true, false, true], [1], [true, false, true]⟩,
   25823659348148762277496793499774, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.f0, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.fR, 10)]⟩
private def e514 : PadEdge :=
  ⟨⟨[true, false, false, true, false], [2], [true, true, true]⟩, ⟨[true, false, true, true, true], [1], [false, false]⟩,
   176557229789649809595016827842646, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.t1, 7), (.f2, 6),
    (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.fR, 11), (.fR, 10), (.fR, 9)]⟩
private def e515 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [2], [true]⟩, ⟨[false, false, true, false, true], [0], [false, false, true]⟩,
   665763293264260431864058476597426, [
    (.l2, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0),
    (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1)]⟩
private def e516 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [2], [true, true]⟩, ⟨[true, false, false, false, true], [0], [true, true, true]⟩,
   6013821955606940981267908886114298, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1),
    (.l1, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3),
    (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5),
    (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.fR, 11), (.fR, 10)]⟩
private def e517 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [2], [false, false, true]⟩, ⟨[true, false, true, true, true], [1], [false, true, false]⟩,
   540735489503657031008333514771306, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.f1, 5),
    (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.fR, 10)]⟩
private def e518 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [2], [false, true, true]⟩, ⟨[true, true, true, true, true], [2], [true, true]⟩,
   3599211318240908951832531217074, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6),
    (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8),
    (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 11), (.t2, 10),
    (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1), (.l2, 0),
    (.tR, 12), (.f2, 11), (.t1, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3),
    (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 12), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6),
    (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.fR, 10), (.fR, 9)]⟩
private def e519 : PadEdge :=
  ⟨⟨[true, false, false, true, true], [2], [true, false, false]⟩, ⟨[true, false, false, true, true], [2], [true, false]⟩,
   8540279368171861508244038305488, [
    (.fR, 9)]⟩
private def e520 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [2], [false]⟩, ⟨[true, false, true, false, false], [2], []⟩,
   425059260845402168572738176562926, [
    (.fR, 7)]⟩
private def e521 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [2], [true]⟩, ⟨[false, false, true, true, true], [1], [true, false]⟩,
   613965141002817221956326019917930, [
    (.l2, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1)]⟩
private def e522 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [2], [true, false]⟩, ⟨[true, false, true, false, false], [2], [true]⟩,
   486905098019236017075852407939820, [
    (.fR, 8)]⟩
private def e523 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [2], [true, true]⟩, ⟨[false, false, true, true, true], [1], [true, false, true]⟩,
   12916995086194704584311084769184, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1)]⟩
private def e524 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [2], [true, false, false]⟩, ⟨[true, false, true, false, false], [2], [true, false]⟩,
   577225075276859554595578239720954, [
    (.fR, 9)]⟩
private def e525 : PadEdge :=
  ⟨⟨[true, false, true, false, false], [2], [true, true, true]⟩, ⟨[false, false, false, false, false], [1], [true, true, true]⟩,
   944019479431902594193898375979798, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.t1, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.t1, 7), (.t2, 6),
    (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 12), (.tR, 11), (.t2, 10), (.f2, 9),
    (.t1, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 11),
    (.f2, 10), (.f1, 9), (.f0, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.fR, 12), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.t1, 4),
    (.f2, 3), (.t1, 2), (.f2, 1), (.fR, 11), (.fR, 10)]⟩
private def e526 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [2], [true]⟩, ⟨[false, true, false, false, false], [1], [false, true]⟩,
   385765659792218235917492626931046, [
    (.l2, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e527 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [2], [true]⟩, ⟨[false, false, true, true, false], [0], [false, true, false]⟩,
   180760254503753866507305800323392, [
    (.l2, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1)]⟩
private def e528 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [2], [false, false]⟩, ⟨[true, false, true, false, true], [2], []⟩,
   4202483504459367347179152340374, [
    (.fR, 8), (.fR, 7)]⟩
private def e529 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [2], [false, true, true]⟩, ⟨[true, true, false, false, true], [1], [false, false, true]⟩,
   133134768605553182186014065950994, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6),
    (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.fR, 10)]⟩
private def e530 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [2], [true, false, true]⟩, ⟨[false, true, false, false, false], [1], [false, true]⟩,
   66007042571616271055525443294392, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.fR, 10), (.fR, 9)]⟩
private def e531 : PadEdge :=
  ⟨⟨[true, false, true, false, true], [2], [true, true, true]⟩, ⟨[false, true, true, false, false], [2], [true, true, false]⟩,
   3634339360096543820891683768530, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6),
    (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 12), (.f2, 11), (.f1, 10), (.f0, 9),
    (.t0, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 12),
    (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.f1, 3), (.t0, 2),
    (.t1, 1), (.fR, 11), (.fR, 10)]⟩
private def e532 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [2], []⟩, ⟨[false, true, false, false, true], [1], []⟩,
   200978908691164554011007232835844, [
    (.l2, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e533 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [2], [false]⟩, ⟨[false, true, false, false, true], [1], []⟩,
   60841017597637569000182377806066, [
    (.l2, 0), (.fR, 8), (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e534 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [2], [true]⟩, ⟨[false, true, false, false, true], [1], [false, false]⟩,
   869391023137677641852006423632656, [
    (.l2, 0), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e535 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [2], [true]⟩, ⟨[false, true, false, false, true], [1], [false]⟩,
   230976194780770550332434041421780, [
    (.l2, 0), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.fR, 8)]⟩
private def e536 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [2], [true, false]⟩, ⟨[true, false, true, true, false], [2], [true]⟩,
   246658555042812810890190587220798, [
    (.fR, 8)]⟩
private def e537 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [2], [false, false, true]⟩, ⟨[false, true, false, false, false], [1], [true, false, true]⟩,
   55752723601941430064915732881734, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.fR, 10)]⟩
private def e538 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [2], [false, true, true]⟩, ⟨[true, true, false, true, false], [1], [false, false, false]⟩,
   124297551263206158533718929141490, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.fR, 10), (.tR, 9), (.f2, 8), (.t1, 7), (.f2, 6),
    (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1)]⟩
private def e539 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [2], [true, true, false]⟩, ⟨[true, false, true, true, false], [2], [true, true]⟩,
   81040137087197987167409373625509, [
    (.fR, 9)]⟩
private def e540 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [2], [true, true, true]⟩, ⟨[true, true, false, true, false], [1], [false, true, true]⟩,
   10375253292059999372629982185896, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.f2, 6),
    (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.fR, 11), (.fR, 10)]⟩
private def e541 : PadEdge :=
  ⟨⟨[true, false, true, true, false], [2], [true, true, true]⟩, ⟨[false, true, true, false, true], [2], [true, true, false]⟩,
   2239608778385674657144421698597314, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.t2, 7), (.f2, 6),
    (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 12), (.fR, 11), (.tR, 10), (.t2, 9),
    (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.tR, 10),
    (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.fR, 10)]⟩
private def e542 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [2], [false]⟩, ⟨[true, false, true, true, true], [2], []⟩,
   198492071817448766222064115667730, [
    (.fR, 7)]⟩
private def e543 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [2], [false]⟩, ⟨[false, true, false, false, true], [1], [true]⟩,
   190246358835977883984958041259392, [
    (.l2, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e544 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [2], [true]⟩, ⟨[false, true, false, false, true], [1], [true, true]⟩,
   667055269027234056573702646945386, [
    (.l2, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e545 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [2], [true]⟩, ⟨[false, false, true, true, true], [0], [false, true, true]⟩,
   268013973014290610281465024671834, [
    (.l2, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1)]⟩
private def e546 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [2], [false, false]⟩, ⟨[true, false, true, true, true], [2], []⟩,
   20210656002633904153900099383012, [
    (.fR, 8), (.fR, 7)]⟩
private def e547 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [2], [true, false]⟩, ⟨[true, false, true, true, true], [2], [true]⟩,
   1152400038992383101077013956286792, [
    (.fR, 8)]⟩
private def e548 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [2], [true, true]⟩, ⟨[false, true, false, false, true], [1], [true, true, true]⟩,
   176787362229790398591801376526862, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e549 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [2], [false, true, true]⟩, ⟨[false, true, true, true, false], [2], [false, true, false]⟩,
   6776041973819090420797450968822, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.t0, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4),
    (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.t0, 6),
    (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8),
    (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11), (.fR, 10),
    (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1)]⟩
private def e550 : PadEdge :=
  ⟨⟨[true, false, true, true, true], [2], [true, false, false]⟩, ⟨[true, false, true, true, true], [2], [true, false]⟩,
   772759028036187665008294287777006, [
    (.fR, 9)]⟩
private def e551 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [2], [true]⟩, ⟨[false, true, false, true, false], [1], [true, false]⟩,
   316953853750871427297931328016594, [
    (.l2, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e552 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [2], [true]⟩, ⟨[false, true, false, true, false], [1], [true]⟩,
   62071124088188432045866063941876, [
    (.l2, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.fR, 8)]⟩
private def e553 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [2], [true, false]⟩, ⟨[false, true, false, true, false], [1], [true, false]⟩,
   98860256625795399027969870086622, [
    (.l2, 0), (.fR, 9), (.tR, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e554 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [2], [true, true]⟩, ⟨[false, true, false, true, false], [1], [true, false, true]⟩,
   12916995086194704584311084769184, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e555 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [2], [false, false, true]⟩, ⟨[false, true, false, true, false], [1], [false, false, true]⟩,
   23248479809307540130362008048262, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.fR, 10)]⟩
private def e556 : PadEdge :=
  ⟨⟨[true, true, false, false, false], [2], [true, true, true]⟩, ⟨[false, false, false, true, true], [1], [true, true, false]⟩,
   311062327641995197585834684498392, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4),
    (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.f0, 6),
    (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.fR, 12), (.tR, 11), (.f2, 10), (.f1, 9),
    (.f0, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0), (.fR, 11),
    (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1),
    (.l2, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3),
    (.t1, 2), (.f2, 1), (.fR, 10)]⟩
private def e557 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [2], []⟩, ⟨[false, true, false, true, true], [1], [false]⟩,
   107610987587484387203022430019046, [
    (.l2, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e558 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [2], [false, false]⟩, ⟨[true, true, false, false, true], [2], [false]⟩,
   20210656002633904153900099383012, [
    (.fR, 8)]⟩
private def e559 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [2], [true, true]⟩, ⟨[false, true, false, true, true], [1], [false, true, true]⟩,
   33003521285808135527762721647196, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e560 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [2], [true, true]⟩, ⟨[true, true, true, false, false], [1], [true, true, true]⟩,
   1140361806189661129119338161912374, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.t0, 3),
    (.f1, 2), (.t0, 1), (.fR, 10)]⟩
private def e561 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [2], [false, false, true]⟩, ⟨[true, false, true, false, true], [0], [false, true, false]⟩,
   105149801044912547150006897416800, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.t0, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4),
    (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.f0, 5),
    (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7),
    (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.fR, 11), (.fR, 10)]⟩
private def e562 : PadEdge :=
  ⟨⟨[true, true, false, false, true], [2], [false, true, true]⟩, ⟨[true, true, true, false, false], [1], [true, false, false]⟩,
   51894946200731819104695571687428, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.t0, 7), (.t1, 6), (.f2, 5), (.t1, 4),
    (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.f1, 6),
    (.f0, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.fR, 10)]⟩
private def e563 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [2], [false, true]⟩, ⟨[false, true, false, true, true], [1], [true, true, false]⟩,
   86305600066263944201943974589834, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2), (.f2, 1)]⟩
private def e564 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [2], [true, false]⟩, ⟨[true, true, false, true, false], [2], [true]⟩,
   86467384972166861072075544745728, [
    (.fR, 8)]⟩
private def e565 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [2], [true, true]⟩, ⟨[false, true, true, false, false], [1], [false, false, true]⟩,
   65630802248332638790134700480434, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e566 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [2], [true, true]⟩, ⟨[false, true, false, false, true], [0], [false, false, true]⟩,
   389390165095081750510902365475996, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e567 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [2], [false, true, false]⟩, ⟨[false, true, false, true, true], [1], [true, true, false]⟩,
   467300519574352493501832801802740, [
    (.l2, 0), (.fR, 10), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.f1, 5), (.t0, 4), (.t1, 3), (.t2, 2),
    (.f2, 1)]⟩
private def e568 : PadEdge :=
  ⟨⟨[true, true, false, true, false], [2], [true, true, true]⟩, ⟨[true, true, true, false, true], [1], [true, true, false]⟩,
   441961684755873856039747754990928, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4),
    (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.f2, 8), (.f1, 7), (.t0, 6),
    (.f1, 5), (.f0, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.fR, 11), (.fR, 10)]⟩
private def e569 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [2], []⟩, ⟨[false, true, true, false, false], [1], [true]⟩,
   369697664678029233903802089928914, [
    (.l2, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e570 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [2], [false]⟩, ⟨[false, true, true, false, false], [1], [true]⟩,
   20210656002633904153900099383012, [
    (.l2, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e571 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [2], [false, true]⟩, ⟨[false, true, true, false, false], [1], [true, false]⟩,
   391567446143213125025211665642850, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.fR, 9)]⟩
private def e572 : PadEdge :=
  ⟨⟨[true, true, false, true, true], [2], [false, false, true]⟩, ⟨[true, true, true, true, false], [1], [false, false, false]⟩,
   68363032755623536186980632810574, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.t2, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5), (.t1, 4),
    (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.f2, 7), (.t1, 6), (.f2, 5),
    (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.fR, 10)]⟩
private def e573 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [2], []⟩, ⟨[false, false, false, false, true], [2], []⟩,
   969373419210129102881250318660786, [
    (.l2, 0), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6),
    (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3),
    (.f2, 2), (.t1, 1)]⟩
private def e574 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [2], [false]⟩, ⟨[false, true, false, true, true], [0], []⟩,
   459340748772552897635732708916588, [
    (.l2, 0), (.fR, 8), (.fR, 7), (.fR, 6), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0),
    (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e575 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [2], [true]⟩, ⟨[false, true, true, false, true], [1], [true]⟩,
   624416526094016133617090202528596, [
    (.l2, 0), (.tR, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.fR, 8)]⟩
private def e576 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [2], [true, true]⟩, ⟨[false, true, false, true, false], [0], [false, true, false]⟩,
   112703868612178117702206165615777, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2), (.f2, 1),
    (.l1, 0), (.tR, 10), (.f2, 9), (.t1, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.f2, 3), (.f1, 2),
    (.f0, 1), (.fR, 10)]⟩
private def e577 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [2], [false, false, true]⟩, ⟨[false, true, true, false, true], [1], [false, false, true]⟩,
   113404949939690224454467934764302, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.fR, 10)]⟩
private def e578 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [2], [false, false, true]⟩, ⟨[false, true, false, false, true], [0], [true, true, true]⟩,
   1354754260099953126174271019455638, [
    (.l2, 0), (.tR, 10), (.f2, 9), (.f1, 8), (.f0, 7), (.f0, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6), (.t0, 5), (.t1, 4),
    (.f2, 3), (.f1, 2), (.f0, 1), (.fR, 10)]⟩
private def e579 : PadEdge :=
  ⟨⟨[true, true, true, false, false], [2], [true, true, false]⟩, ⟨[false, true, true, false, true], [1], [true, false, true]⟩,
   29145190886466168062713801938081, [
    (.l2, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.f2, 7), (.f1, 6), (.t0, 5), (.t1, 4), (.t2, 3), (.t2, 2),
    (.f2, 1)]⟩
private def e580 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [2], [false]⟩, ⟨[false, true, true, true, false], [1], [false]⟩,
   10449355481145225725371925199612, [
    (.l2, 0), (.fR, 8), (.tR, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e581 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [2], [true]⟩, ⟨[false, true, true, true, false], [1], [false, true]⟩,
   140891592777635237343773363169720, [
    (.l2, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e582 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [2], [true, true]⟩, ⟨[false, true, true, true, false], [1], [false, true, true]⟩,
   33003521285808135527762721647196, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e583 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [2], [false, true, true]⟩, ⟨[true, true, true, true, true], [1], [true, true, true]⟩,
   20507658861742520324327785766634, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.f2, 8), (.t1, 7), (.f2, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.f2, 10), (.f1, 9), (.f0, 8), (.f0, 7), (.t0, 6), (.t1, 5), (.t2, 4),
    (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 11), (.tR, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.f1, 6),
    (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.t0, 1), (.fR, 10)]⟩
private def e584 : PadEdge :=
  ⟨⟨[true, true, true, false, true], [2], [true, false, false]⟩, ⟨[true, true, true, false, true], [2], [true, false]⟩,
   8540279368171861508244038305488, [
    (.fR, 9)]⟩
private def e585 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [2], []⟩, ⟨[false, true, true, true, true], [1], []⟩,
   132036110711332415157749472659838, [
    (.l2, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e586 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [2], [true]⟩, ⟨[false, true, true, true, true], [1], [false]⟩,
   307601284598910369149979515355036, [
    (.l2, 0), (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.fR, 8)]⟩
private def e587 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [2], [false, false]⟩, ⟨[true, true, true, true, false], [2], [false]⟩,
   24413139507093271501079251723386, [
    (.fR, 8)]⟩
private def e588 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [2], [false, true]⟩, ⟨[false, true, true, true, false], [1], [true, true, false]⟩,
   172252193907224768294173784039298, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.t0, 6), (.t1, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e589 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [2], [true, true]⟩, ⟨[false, true, true, true, true], [1], [false, false, true]⟩,
   231256744394363355202287076389246, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e590 : PadEdge :=
  ⟨⟨[true, true, true, true, false], [2], [true, true, true]⟩, ⟨[true, true, false, false, false], [0], [true, true, true]⟩,
   184011894189712839469153809394386, [
    (.l2, 0), (.tR, 10), (.t2, 9), (.t2, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2),
    (.f2, 1), (.l1, 0), (.tR, 11), (.t2, 10), (.f2, 9), (.f1, 8), (.t0, 7), (.t1, 6), (.t2, 5), (.t2, 4),
    (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 11), (.f2, 10), (.t1, 9), (.t2, 8), (.f2, 7), (.t1, 6),
    (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 12), (.fR, 11), (.tR, 10), (.f2, 9),
    (.f1, 8), (.t0, 7), (.f1, 6), (.f0, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.fR, 10)]⟩
private def e591 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [2], []⟩, ⟨[false, true, true, true, true], [1], [true]⟩,
   741600429412293215341122174752163, [
    (.l2, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e592 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [2], []⟩, ⟨[false, true, false, true, true], [0], [true, true]⟩,
   2384337085355778207604182469914735, [
    (.l2, 0), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 8),
    (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1)]⟩
private def e593 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [2], [false]⟩, ⟨[false, true, true, true, true], [1], [true]⟩,
   1254902227395317163038402930429772, [
    (.l2, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e594 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [2], [true]⟩, ⟨[false, true, true, true, true], [1], [true, true]⟩,
   212935627014383599322874687920682, [
    (.l2, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e595 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [2], [false, true]⟩, ⟨[false, true, true, true, true], [1], [true, false, false]⟩,
   139513842222643750391234979425298, [
    (.l2, 0), (.tR, 9), (.f2, 8), (.t1, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e596 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [2], [true, true]⟩, ⟨[false, true, true, true, true], [1], [true, true, true]⟩,
   403211240757483541962629040272049, [
    (.l2, 0), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2), (.f2, 1)]⟩
private def e597 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [2], [true, false, false]⟩, ⟨[true, true, true, true, true], [2], [true]⟩,
   66448062684593088710393844368148, [
    (.fR, 9), (.fR, 8)]⟩
private def e598 : PadEdge :=
  ⟨⟨[true, true, true, true, true], [2], [true, true, false]⟩, ⟨[false, true, true, true, true], [1], [true, true, true]⟩,
   149977176598747631017136593765131, [
    (.l2, 0), (.fR, 10), (.tR, 9), (.t2, 8), (.t2, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.t2, 2),
    (.f2, 1)]⟩

def chunk0 : List PadEdge :=
  [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20]
def chunk1 : List PadEdge :=
  [e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40]
def chunk2 : List PadEdge :=
  [e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60]
def chunk3 : List PadEdge :=
  [e61, e62, e63, e64, e65, e66, e67, e68, e69, e70, e71, e72, e73, e74, e75, e76, e77, e78, e79, e80]
def chunk4 : List PadEdge :=
  [e81, e82, e83, e84, e85, e86, e87, e88, e89, e90, e91, e92, e93, e94, e95, e96, e97, e98, e99, e100]
def chunk5 : List PadEdge :=
  [e101, e102, e103, e104, e105, e106, e107, e108, e109, e110, e111, e112, e113, e114, e115, e116, e117, e118, e119, e120]
def chunk6 : List PadEdge :=
  [e121, e122, e123, e124, e125, e126, e127, e128, e129, e130, e131, e132, e133, e134, e135, e136, e137, e138, e139, e140]
def chunk7 : List PadEdge :=
  [e141, e142, e143, e144, e145, e146, e147, e148, e149, e150, e151, e152, e153, e154, e155, e156, e157, e158, e159, e160]
def chunk8 : List PadEdge :=
  [e161, e162, e163, e164, e165, e166, e167, e168, e169, e170, e171, e172, e173, e174, e175, e176, e177, e178, e179, e180]
def chunk9 : List PadEdge :=
  [e181, e182, e183, e184, e185, e186, e187, e188, e189, e190, e191, e192, e193, e194, e195, e196, e197, e198, e199, e200]
def chunk10 : List PadEdge :=
  [e201, e202, e203, e204, e205, e206, e207, e208, e209, e210, e211, e212, e213, e214, e215, e216, e217, e218, e219, e220]
def chunk11 : List PadEdge :=
  [e221, e222, e223, e224, e225, e226, e227, e228, e229, e230, e231, e232, e233, e234, e235, e236, e237, e238, e239, e240]
def chunk12 : List PadEdge :=
  [e241, e242, e243, e244, e245, e246, e247, e248, e249, e250, e251, e252, e253, e254, e255, e256, e257, e258, e259, e260]
def chunk13 : List PadEdge :=
  [e261, e262, e263, e264, e265, e266, e267, e268, e269, e270, e271, e272, e273, e274, e275, e276, e277, e278, e279, e280]
def chunk14 : List PadEdge :=
  [e281, e282, e283, e284, e285, e286, e287, e288, e289, e290, e291, e292, e293, e294, e295, e296, e297, e298, e299, e300]
def chunk15 : List PadEdge :=
  [e301, e302, e303, e304, e305, e306, e307, e308, e309, e310, e311, e312, e313, e314, e315, e316, e317, e318, e319, e320]
def chunk16 : List PadEdge :=
  [e321, e322, e323, e324, e325, e326, e327, e328, e329, e330, e331, e332, e333, e334, e335, e336, e337, e338, e339, e340]
def chunk17 : List PadEdge :=
  [e341, e342, e343, e344, e345, e346, e347, e348, e349, e350, e351, e352, e353, e354, e355, e356, e357, e358, e359, e360]
def chunk18 : List PadEdge :=
  [e361, e362, e363, e364, e365, e366, e367, e368, e369, e370, e371, e372, e373, e374, e375, e376, e377, e378, e379, e380]
def chunk19 : List PadEdge :=
  [e381, e382, e383, e384, e385, e386, e387, e388, e389, e390, e391, e392, e393, e394, e395, e396, e397, e398, e399, e400]
def chunk20 : List PadEdge :=
  [e401, e402, e403, e404, e405, e406, e407, e408, e409, e410, e411, e412, e413, e414, e415, e416, e417, e418, e419, e420]
def chunk21 : List PadEdge :=
  [e421, e422, e423, e424, e425, e426, e427, e428, e429, e430, e431, e432, e433, e434, e435, e436, e437, e438, e439, e440]
def chunk22 : List PadEdge :=
  [e441, e442, e443, e444, e445, e446, e447, e448, e449, e450, e451, e452, e453, e454, e455, e456, e457, e458, e459, e460]
def chunk23 : List PadEdge :=
  [e461, e462, e463, e464, e465, e466, e467, e468, e469, e470, e471, e472, e473, e474, e475, e476, e477, e478, e479, e480]
def chunk24 : List PadEdge :=
  [e481, e482, e483, e484, e485, e486, e487, e488, e489, e490, e491, e492, e493, e494, e495, e496, e497, e498, e499, e500]
def chunk25 : List PadEdge :=
  [e501, e502, e503, e504, e505, e506, e507, e508, e509, e510, e511, e512, e513, e514, e515, e516, e517, e518, e519, e520]
def chunk26 : List PadEdge :=
  [e521, e522, e523, e524, e525, e526, e527, e528, e529, e530, e531, e532, e533, e534, e535, e536, e537, e538, e539, e540]
def chunk27 : List PadEdge :=
  [e541, e542, e543, e544, e545, e546, e547, e548, e549, e550, e551, e552, e553, e554, e555, e556, e557, e558, e559, e560]
def chunk28 : List PadEdge :=
  [e561, e562, e563, e564, e565, e566, e567, e568, e569, e570, e571, e572, e573, e574, e575, e576, e577, e578, e579, e580]
def chunk29 : List PadEdge :=
  [e581, e582, e583, e584, e585, e586, e587, e588, e589, e590, e591, e592, e593, e594, e595, e596, e597, e598]

def chunks : List (List PadEdge) :=
  [[e0],
   chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9,
   chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19,
   chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29]
def rest : List PadEdge :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++
    chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++
    chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29
theorem flatten_chunks : chunks.flatten = e0 :: rest := rfl

private theorem valid_chunk0 : chunk0.all good = true := by decide
private theorem valid_chunk1 : chunk1.all good = true := by decide
private theorem valid_chunk2 : chunk2.all good = true := by decide
private theorem valid_chunk3 : chunk3.all good = true := by decide
private theorem valid_chunk4 : chunk4.all good = true := by decide
private theorem valid_chunk5 : chunk5.all good = true := by decide
private theorem valid_chunk6 : chunk6.all good = true := by decide
private theorem valid_chunk7 : chunk7.all good = true := by decide
private theorem valid_chunk8 : chunk8.all good = true := by decide
private theorem valid_chunk9 : chunk9.all good = true := by decide
private theorem valid_chunk10 : chunk10.all good = true := by decide
private theorem valid_chunk11 : chunk11.all good = true := by decide
private theorem valid_chunk12 : chunk12.all good = true := by decide
private theorem valid_chunk13 : chunk13.all good = true := by decide
private theorem valid_chunk14 : chunk14.all good = true := by decide
private theorem valid_chunk15 : chunk15.all good = true := by decide
private theorem valid_chunk16 : chunk16.all good = true := by decide
private theorem valid_chunk17 : chunk17.all good = true := by decide
private theorem valid_chunk18 : chunk18.all good = true := by decide
private theorem valid_chunk19 : chunk19.all good = true := by decide
private theorem valid_chunk20 : chunk20.all good = true := by decide
private theorem valid_chunk21 : chunk21.all good = true := by decide
private theorem valid_chunk22 : chunk22.all good = true := by decide
private theorem valid_chunk23 : chunk23.all good = true := by decide
private theorem valid_chunk24 : chunk24.all good = true := by decide
private theorem valid_chunk25 : chunk25.all good = true := by decide
private theorem valid_chunk26 : chunk26.all good = true := by decide
private theorem valid_chunk27 : chunk27.all good = true := by decide
private theorem valid_chunk28 : chunk28.all good = true := by decide
private theorem valid_chunk29 : chunk29.all good = true := by decide

theorem valid : (e0 :: rest).all good = true := by
  have h : good e0 = true := by decide
  simp only [rest, List.all_cons, List.all_append, h,
    valid_chunk0, valid_chunk1, valid_chunk2, valid_chunk3, valid_chunk4, valid_chunk5, valid_chunk6, valid_chunk7, valid_chunk8, valid_chunk9,
    valid_chunk10, valid_chunk11, valid_chunk12, valid_chunk13, valid_chunk14, valid_chunk15, valid_chunk16, valid_chunk17, valid_chunk18, valid_chunk19,
    valid_chunk20, valid_chunk21, valid_chunk22, valid_chunk23, valid_chunk24, valid_chunk25, valid_chunk26, valid_chunk27, valid_chunk28, valid_chunk29,
    Bool.and_self]

private theorem shape_chunk0 : chunk0.all (goodShape 5 1) = true := by decide
private theorem shape_chunk1 : chunk1.all (goodShape 5 1) = true := by decide
private theorem shape_chunk2 : chunk2.all (goodShape 5 1) = true := by decide
private theorem shape_chunk3 : chunk3.all (goodShape 5 1) = true := by decide
private theorem shape_chunk4 : chunk4.all (goodShape 5 1) = true := by decide
private theorem shape_chunk5 : chunk5.all (goodShape 5 1) = true := by decide
private theorem shape_chunk6 : chunk6.all (goodShape 5 1) = true := by decide
private theorem shape_chunk7 : chunk7.all (goodShape 5 1) = true := by decide
private theorem shape_chunk8 : chunk8.all (goodShape 5 1) = true := by decide
private theorem shape_chunk9 : chunk9.all (goodShape 5 1) = true := by decide
private theorem shape_chunk10 : chunk10.all (goodShape 5 1) = true := by decide
private theorem shape_chunk11 : chunk11.all (goodShape 5 1) = true := by decide
private theorem shape_chunk12 : chunk12.all (goodShape 5 1) = true := by decide
private theorem shape_chunk13 : chunk13.all (goodShape 5 1) = true := by decide
private theorem shape_chunk14 : chunk14.all (goodShape 5 1) = true := by decide
private theorem shape_chunk15 : chunk15.all (goodShape 5 1) = true := by decide
private theorem shape_chunk16 : chunk16.all (goodShape 5 1) = true := by decide
private theorem shape_chunk17 : chunk17.all (goodShape 5 1) = true := by decide
private theorem shape_chunk18 : chunk18.all (goodShape 5 1) = true := by decide
private theorem shape_chunk19 : chunk19.all (goodShape 5 1) = true := by decide
private theorem shape_chunk20 : chunk20.all (goodShape 5 1) = true := by decide
private theorem shape_chunk21 : chunk21.all (goodShape 5 1) = true := by decide
private theorem shape_chunk22 : chunk22.all (goodShape 5 1) = true := by decide
private theorem shape_chunk23 : chunk23.all (goodShape 5 1) = true := by decide
private theorem shape_chunk24 : chunk24.all (goodShape 5 1) = true := by decide
private theorem shape_chunk25 : chunk25.all (goodShape 5 1) = true := by decide
private theorem shape_chunk26 : chunk26.all (goodShape 5 1) = true := by decide
private theorem shape_chunk27 : chunk27.all (goodShape 5 1) = true := by decide
private theorem shape_chunk28 : chunk28.all (goodShape 5 1) = true := by decide
private theorem shape_chunk29 : chunk29.all (goodShape 5 1) = true := by decide

theorem shape : (e0 :: rest).all (goodShape 5 1) = true := by
  have h : (goodShape 5 1) e0 = true := by decide
  simp only [rest, List.all_cons, List.all_append, h,
    shape_chunk0, shape_chunk1, shape_chunk2, shape_chunk3, shape_chunk4, shape_chunk5, shape_chunk6, shape_chunk7, shape_chunk8, shape_chunk9,
    shape_chunk10, shape_chunk11, shape_chunk12, shape_chunk13, shape_chunk14, shape_chunk15, shape_chunk16, shape_chunk17, shape_chunk18, shape_chunk19,
    shape_chunk20, shape_chunk21, shape_chunk22, shape_chunk23, shape_chunk24, shape_chunk25, shape_chunk26, shape_chunk27, shape_chunk28, shape_chunk29,
    Bool.and_self]

def pos : Rule → ℕ
  | .l0 => 0
  | .tR => 9
  | .t2 => 8
  | .f2 => 5
  | .t1 => 4
  | .f1 => 2
  | .t0 => 1
  | .l1 => 0
  | .f0 => 5
  | .l2 => 0
  | .fR => 12

theorem uses (r : Rule) : (r, pos r) ∈ e0.path := by cases r <;> decide

theorem positive : 0 < e0.weight := by decide

end LogicUnity.Lanes.AstraC4.SinkPaddedRoutes

#print axioms LogicUnity.Lanes.AstraC4.SinkPaddedRoutes.valid
