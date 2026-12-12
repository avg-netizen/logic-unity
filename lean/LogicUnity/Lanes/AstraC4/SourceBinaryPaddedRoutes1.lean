import LogicUnity.Lanes.AstraC4.PaddedBitModel

/-! Group 1 of the fixed binary-zero pad certificate. -/

namespace LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def e0 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[]⟩, ⟨[true,false,false,true,true,true],[],[]⟩,
  1006261826289417946156941731651601111776729811316131230995540848, [
  (.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


def pos : Rule → ℕ
  | .f0 => 1
  | .f1 => 3
  | .f2 => 6
  | .fR => 7
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
  | .t0 => 4
  | .t1 => 3
  | .t2 => 2
  | .tR => 7

theorem uses (r : Rule) : (r, pos r) ∈ e0.path := by cases r <;> decide

theorem positive : 0 < e0.weight := by decide

theorem valid0 : (goodPadEdgeFor fixedBinaryZeroPadWord) e0 = true := by decide

theorem shape0 : (goodShape 6 0) e0 = true := by decide

private def e1 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[false,true]⟩, ⟨[true,false,false,false,false,false],[],[true,false]⟩,
  4623912506935165108753688133790371351479184221357432336497136, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e2 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,false]⟩, ⟨[false,false,false,false,false,false],[],[true]⟩,
  38652521016586417472747512123474110067097465587381344923710712, [
  (.fR,9)]⟩


private def e3 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,true]⟩, ⟨[true,false,true,true,false,true],[],[]⟩,
  32025052133550793723935216946825320200699736110660832651945808, [
  (.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),
  (.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10),(.fR,9),(.fR,8),(.tR,7),(.f2,6),(.f1,5),
  (.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e4 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,true]⟩, ⟨[false,true,false,false,true,false],[],[]⟩,
  82711035343545611513098331818200134832463327861989949690541760, [
  (.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),
  (.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10),(.fR,9),(.fR,8),(.tR,7),(.f2,6),(.f1,5),
  (.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e5 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,false,false]⟩, ⟨[false,false,false,false,false,false],[],[true]⟩,
  20795525273761589428832454535886454122751008031539551504792672, [
  (.fR,10),(.fR,9)]⟩


private def e6 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,true,false]⟩, ⟨[true,false,true,true,false,true],[],[]⟩,
  27435418983460821132180529941877921446714103243867781177814784, [
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),
  (.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10),(.fR,9),(.fR,8),(.tR,7),(.f2,6),
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e7 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[false,true,false,true]⟩, ⟨[true,false,false,false,false,false],[],[true,false,false]⟩,
  2072916010727109610175264599745454385888079047096988017929904, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def e8 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,false,false,false]⟩, ⟨[false,false,false,false,false,false],[],[true,false,false]⟩,
  20795525273761589428832454535886454122751008031539551504792672, [
  (.fR,11)]⟩


private def e9 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[false,false,false,false,true]⟩, ⟨[true,false,false,false,false,false],[],[false,false,false,true,false]⟩,
  5817802510904244672919692671781648537052765524669221887374184, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e10 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[false,false,false,true,false]⟩, ⟨[false,false,false,false,false,false],[],[false,false,false,true]⟩,
  50747811188068057705004190599079189768409318684787801617672, [
  (.fR,12)]⟩


private def e11 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,false,false,false,false]⟩, ⟨[false,false,false,false,false,false],[],[true,false,false,false]⟩,
  20795525273761589428832454535886454122751008031539551504792672, [
  (.fR,12)]⟩


private def e12 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,false,false,true,false]⟩, ⟨[false,false,false,false,false,false],[],[true,false,false,true]⟩,
  37860013763384430111086568931051475894727944733235503170691440, [
  (.fR,12)]⟩


private def e13 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,true,false,false,true]⟩, ⟨[true,true,true,false,true,false],[],[true,false,true,false]⟩,
  4290827751110909697736162286294844325799206760528515413290328, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e14 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,true,false,true,true]⟩, ⟨[false,false,true,false,false,false],[],[true,true,true,true,true]⟩,
  19266468981077374709757249545459602394973267879707873873666320, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13)]⟩


private def e15 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,true,true,false,false]⟩, ⟨[false,false,false,false,false,false],[],[true,true,true,false]⟩,
  1556961473718691057603361626140288047374248219209011575092888, [
  (.fR,12)]⟩


private def e16 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,true]⟩, ⟨[true,false,true,true,true,false],[],[false,true]⟩,
  82977015108878749122100989981585314324986483618808367259452960, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e17 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,false]⟩, ⟨[false,false,false,false,false,true],[],[true]⟩,
  26215273827544053787478173416973819788899521155098958804213520, [
  (.fR,9)]⟩


private def e18 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true,true]⟩, ⟨[true,false,false,false,true,false],[],[false,true,true]⟩,
  22875788978914685508588792676337597232922251756472663756406208, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e19 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,false,true,true]⟩, ⟨[false,false,true,false,false,true],[],[true,false,false,false]⟩,
  18302458668544459053127707291335311983433659689189870986715712, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),
  (.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12)]⟩


private def e20 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,true,false,true]⟩, ⟨[true,false,true,true,true,false],[],[false,true]⟩,
  34933738329809446406624159604772080976439551854964024093083368, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),
  (.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),
  (.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def chunk0 : List PadEdge := [
  e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]

private theorem valid_chunk0 : chunk0.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk0 : chunk0.all (goodShape 6 0) = true := by decide

private def e21 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,true,true,true]⟩, ⟨[false,false,true,false,false,true],[],[true,true,false,false,true]⟩,
  8581655502221819395472324572589688651598413521057030826580656, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e22 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,false,false,true]⟩, ⟨[false,false,true,false,false,true],[],[true,true,true,true]⟩,
  44173584715787607452290672475979297670283591875425331144177768, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e23 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true,true,false]⟩, ⟨[true,false,false,false,true,false],[],[false,true,true]⟩,
  415533427869945550276334850650745335819062956646077599678808, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e24 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true,true,true]⟩, ⟨[true,false,false,false,true,false],[],[false,true,true,true]⟩,
  4862116724052142821122041058045450055017452048506120444372560, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e25 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,false,false,false,true]⟩, ⟨[false,false,true,false,false,true],[],[false,true,false,true,false]⟩,
  2370808347045205706834750586247456208116668207149814113521824, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e26 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,false,true,true,true]⟩, ⟨[false,true,false,false,true,false],[],[true,true,false,true,true]⟩,
  3448830624838217365210515977457755047224509622092098158773264, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,13)]⟩


private def e27 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,true,false,false,true]⟩, ⟨[false,true,false,false,true,false],[],[true,true,true,true,false]⟩,
  28784091198161981796781939465603141973863663644804141730682464, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,13)]⟩


private def e28 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,false,false,true,false]⟩, ⟨[false,false,true,false,false,true],[],[true,true,true,true]⟩,
  3109961571331790874477361260443815198728119040806085130811552, [
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e29 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,false,false,true,true]⟩, ⟨[false,false,true,false,false,true],[],[true,true,true,true,false]⟩,
  27712186466756156461017117734548873619831173661924271675019704, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13)]⟩


private def e30 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true,false,false,false]⟩, ⟨[false,false,false,false,false,true],[],[true,true,false]⟩,
  4666793021116602409968778124624000200258494622775934439329384, [
  (.fR,12),(.fR,11)]⟩


private def e31 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true,true,true,false]⟩, ⟨[true,false,false,false,true,false],[],[false,true,true,true]⟩,
  5221081080574594304719194187586469654366306253062924847851024, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e32 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,false,true]⟩, ⟨[true,false,false,false,true,true],[],[false,true,false]⟩,
  25059272608405246666892920626980832246362784547284104404494072, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e33 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[true,false,true]⟩, ⟨[true,true,false,false,false,false],[],[true]⟩,
  16011269675713749504287859765951416316359715537927289428935640, [
  (.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10),(.fR,9),
  (.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e34 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[true,true,false]⟩, ⟨[false,false,false,false,true,false],[],[true,true]⟩,
  19847812446586951753492206472673064156766090997948649165754623, [
  (.fR,10)]⟩


private def e35 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[true,true,false]⟩, ⟨[true,true,false,false,false,false],[],[true]⟩,
  6938339151661718094465295544451211593920572880170451977414656, [
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),
  (.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.f2,6),
  (.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e36 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,false,false,true]⟩, ⟨[true,false,false,false,true,true],[],[false,false,true]⟩,
  11400375217831559713207782061776652685594519021793036656761464, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def e37 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,false,true,true]⟩, ⟨[true,false,false,false,true,true],[],[false,true,false,true]⟩,
  7454119230129602183924727385012108387066173349226094191193304, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e38 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,false,true,true]⟩, ⟨[false,false,true,false,true,false],[],[true,true,false,false,false]⟩,
  30921129176707941262206505165053078419938681587855593153352088, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),
  (.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e39 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,true,true,true]⟩, ⟨[true,false,false,false,true,true],[],[true,false,true,true]⟩,
  35477312405385018507406162466950455956566492355739653867776656, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e40 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,false,false,false,true]⟩, ⟨[true,false,false,false,true,true],[],[false,false,false,true,false]⟩,
  4957394448890806330953307264016210989005139446862717439699328, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def chunk1 : List PadEdge := [
  e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40]

private theorem valid_chunk1 : chunk1.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk1 : chunk1.all (goodShape 6 0) = true := by decide

private def e41 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,true,false,false,true]⟩, ⟨[true,false,false,false,true,true],[],[false,true,true,true,false]⟩,
  5062671696520053443865960835457667285515533169979760501961576, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e42 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,true,false,false,true]⟩, ⟨[true,false,false,false,true,true],[],[false,true,true,true]⟩,
  18624869382974141627893865078772573007693882611484478379345592, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e43 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,true,true,true,false]⟩, ⟨[false,false,false,false,true,false],[],[false,true,true,true]⟩,
  28527667793194645151088739371861556014933070918226730417075008, [
  (.fR,12)]⟩


private def e44 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,true,true,true,true]⟩, ⟨[true,false,false,false,true,true],[],[true,false,true,true,true]⟩,
  4474396586190759599383489504169003938733816298829864806610976, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e45 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[true,false,false,false,true]⟩, ⟨[true,false,false,false,true,true],[],[true,true,false,true]⟩,
  1171708388770438096999903383431510638691236918805532921755384, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e46 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[true,true,false,true,true]⟩, ⟨[true,true,false,false,false,false],[],[false,false,true,true,true]⟩,
  2804297311233890173442744583797987587978443374957830180633496, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0)]⟩


private def e47 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[false]⟩, ⟨[false,false,false,false,true,true],[],[]⟩,
  188842470557961463409963085331973361904893095821177815350632, [
  (.fR,8)]⟩


private def e48 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[false,true,false]⟩, ⟨[false,false,false,false,true,true],[],[false,true]⟩,
  26549246363912183723549766463121570543628777329351485704217843, [
  (.fR,10)]⟩


private def e49 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,true,false]⟩, ⟨[false,false,false,false,true,true],[],[true,true]⟩,
  19654743765321665787106684224170055003217176209980167037562920, [
  (.fR,10)]⟩


private def e50 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[false,false,false,true]⟩, ⟨[false,false,true,false,true,true],[],[true,true,true,false]⟩,
  3373772516559372954931232167536001730364456124236662519660488, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e51 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[false,true,false,false]⟩, ⟨[false,false,false,false,true,true],[],[false,true]⟩,
  807746540414239148255710297095924600373359068755855684302144, [
  (.fR,11),(.fR,10)]⟩


private def e52 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[false,true,true,true]⟩, ⟨[true,true,false,false,false,true],[],[true,true,true,true,false]⟩,
  16428646116637196423332497241484368052093376894099316565585848, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,12),(.f2,11),
  (.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e53 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,false,false,true]⟩, ⟨[false,true,false,true,false,true],[],[false,true,true,false,true]⟩,
  6757217886070959078333977837936977676965892261257330567005024, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),
  (.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),
  (.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e54 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,false,true,true]⟩, ⟨[true,false,false,true,false,true],[],[false,false,false,true]⟩,
  32194580651567130886995693707033673853411585617578230073231048, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e55 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,true,true,true]⟩, ⟨[true,false,false,true,false,true],[],[false,true,true,true]⟩,
  57925204232907578065916935160761892526808311481602635336551280, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e56 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[false,false,false,false,true]⟩, ⟨[false,false,true,false,true,true],[],[true,true,false,true,false]⟩,
  18138665057078957767760173473222147934987500250463937489272544, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e57 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[false,false,true,true,true]⟩, ⟨[true,true,false,false,false,true],[],[true,false,false,false,true]⟩,
  2539021659678899956358298889064904924190206403129158701180064, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e58 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[false,false,true,true,true]⟩, ⟨[true,true,true,true,true,true],[],[true,true,true,false,false]⟩,
  2922975438574694631720791428189599271926879577705742949958872, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),
  (.t0,2),(.f1,1),(.l0,0)]⟩


private def e59 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[false,true,true,true,true]⟩, ⟨[false,true,false,true,false,true],[],[false,false,true,true,true]⟩,
  7295457058111181649919883154065865836144347453742098216875104, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,14),(.fR,13)]⟩


private def e60 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,false,false,false,true]⟩, ⟨[false,true,false,true,false,true],[],[false,true,true,false]⟩,
  18463867264643079206895481032680637191434819816150768729360904, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def chunk2 : List PadEdge := [
  e41,e42,e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59,e60]

private theorem valid_chunk2 : chunk2.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk2 : chunk2.all (goodShape 6 0) = true := by decide

private def e61 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,false,false,true,false]⟩, ⟨[false,true,false,true,false,true],[],[false,true,true,false,true]⟩,
  153908122311024040537695135716134092516344436454028146954168, [
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),
  (.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e62 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,false,true,true,true]⟩, ⟨[false,true,false,true,false,true],[],[true,false,false,true]⟩,
  3914681944925152906884821296547343146067363909533552609447424, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),
  (.t1,1),(.l2,0)]⟩


private def e63 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,true,false,false,true]⟩, ⟨[true,false,false,true,false,true],[],[false,false,true,true]⟩,
  4290827751110909697736162286294844325799206760528515413290328, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e64 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,true,true,false,false]⟩, ⟨[false,false,false,false,true,true],[],[true,true,true,false]⟩,
  11501533089358875868084790943993058516978086400824744656648016, [
  (.fR,12)]⟩


private def e65 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,true,true,true,false]⟩, ⟨[false,false,false,false,true,true],[],[true,true,true,true]⟩,
  5064297910504634400748566035343296081347355757493080481110216, [
  (.fR,12)]⟩


private def e66 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,true,true,true,true]⟩, ⟨[true,false,false,true,false,true],[],[false,true,true,true,true]⟩,
  1923503753631335535366194670701459672555359285125942375908392, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e67 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,true]⟩, ⟨[true,false,false,true,true,false],[],[true,false]⟩,
  5762364890172861600427518868629020469257139096369066812389521, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e68 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,true,false]⟩, ⟨[true,false,false,true,true,false],[],[true,false]⟩,
  3286386780747130228279947548965683489521848246029321604206583, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e69 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[true,true,false]⟩, ⟨[false,false,false,true,false,false],[],[true,true]⟩,
  19826408856241010097528683666259366826782457608248117809943560, [
  (.fR,10)]⟩


private def e70 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,false,false,true]⟩, ⟨[true,false,false,true,true,false],[],[false,false,true,false]⟩,
  24768111487165906176562050818194486547718759657658405006888048, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e71 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,false,true,true]⟩, ⟨[true,false,false,true,true,false],[],[false,true,false,true]⟩,
  21541112133053791314023324515596000361695261791462744223957248, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e72 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,true,false,false]⟩, ⟨[false,false,false,true,false,false],[],[false,true,false]⟩,
  73691884871950139861674200197052373936240415997201582021616, [
  (.fR,11)]⟩


private def e73 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,true,true,false]⟩, ⟨[false,false,false,true,false,false],[],[false,true,true]⟩,
  10488209869294700875425306731525430834789831343924266949156728, [
  (.fR,11)]⟩


private def e74 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[true,true,true,true]⟩, ⟨[false,false,true,true,false,true],[],[false,false,false,true,true]⟩,
  8894699150670826130712988736391932746050397519876446306304496, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e75 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,false,false,false,true]⟩, ⟨[true,false,false,true,true,false],[],[false,false,false,true]⟩,
  25595435026330436025176659163338180112421616462632828037682832, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e76 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,true,false,false,true]⟩, ⟨[true,false,false,true,true,false],[],[false,true,true,true,false]⟩,
  4982550132270864156778677587392631414261510762369791206242152, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e77 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,true,false,false,true]⟩, ⟨[true,false,false,true,true,false],[],[false,true,true,true]⟩,
  622943750704849316873319649481680551023896790910434620232912, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e78 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,true,true,true,false]⟩, ⟨[false,false,false,true,false,false],[],[false,true,true,true]⟩,
  4654774312264690479536568565370701208907470080669832445956416, [
  (.fR,12)]⟩


private def e79 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,true,true,true,false]⟩, ⟨[true,false,false,true,true,false],[],[true,false,true,true]⟩,
  1267343121470292573265552305949624981685785032972403501313896, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e80 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,true,true,true,true]⟩, ⟨[true,false,false,true,true,false],[],[true,false,true,true,true]⟩,
  2979523590316415209263542350099795761036971180115119034182120, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def chunk3 : List PadEdge := [
  e61,e62,e63,e64,e65,e66,e67,e68,e69,e70,e71,e72,e73,e74,e75,e76,e77,e78,e79,e80]

private theorem valid_chunk3 : chunk3.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk3 : chunk3.all (goodShape 6 0) = true := by decide

private def e81 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[true,false,true,true,true]⟩, ⟨[true,true,false,false,true,true],[],[true,true,false,false]⟩,
  1183228657403064749831949522854774472642560825293197104223840, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13),(.fR,12)]⟩


private def e82 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[true,true,false,false,true]⟩, ⟨[true,true,false,false,true,true],[],[true,true,true,false]⟩,
  17615985378066677254032389154943473153004998892039236138784640, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12)]⟩


private def e83 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true]⟩, ⟨[true,false,true,false,false,false],[],[false]⟩,
  9007469422452321242537094261438758264729101558091646159151168, [
  (.tR,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e84 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true]⟩, ⟨[true,false,true,false,false,false],[],[]⟩,
  16590796971142910208645032036015828192558019021163410474291392, [
  (.tR,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,8)]⟩


private def e85 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true]⟩, ⟨[true,false,true,false,false,false],[],[false,true]⟩,
  42364549868140031325513452634324108340912196758720082854994656, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e86 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[false,true,true]⟩, ⟨[false,false,true,false,true,false],[],[false,false,false,true]⟩,
  51881430042456096750006078620590045948228095033180778435616656, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),
  (.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),
  (.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),
  (.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),
  (.l1,0)]⟩


private def e87 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,false]⟩, ⟨[true,false,true,false,false,false],[],[false,true]⟩,
  28629940058988065549837249138256315092445371883964082789507600, [
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e88 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,true]⟩, ⟨[true,false,true,false,false,false],[],[false,true,true]⟩,
  4491567124422779606143990111602557488030354027855201539151496, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e89 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,true]⟩, ⟨[false,false,true,true,true,false],[],[false,true,false,true]⟩,
  3445500254962379954552378778409138063314310834733734912054568, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),
  (.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e90 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,false,false,false]⟩, ⟨[false,false,false,true,false,true],[],[true,false]⟩,
  34028608509651252363993823989683738715618281366023912587213576, [
  (.fR,11),(.fR,10)]⟩


private def e91 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,true,false]⟩, ⟨[true,false,true,false,false,false],[],[false,true,true]⟩,
  5994293291502520397792054840672061846994416099168938477098640, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e92 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,false,true,true,true]⟩, ⟨[true,false,true,false,false,false],[],[false,false,false,true,true]⟩,
  18387924842284623295776471797327742769309899982938986683041648, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e93 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,false,true,true]⟩, ⟨[true,false,true,false,false,false],[],[false,true,false,false,true]⟩,
  14101747746653518095742459890541472055747241242878344994354016, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e94 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,true,true,false]⟩, ⟨[true,false,true,false,false,false],[],[false,true,true,true]⟩,
  11471448164227719849733557599161040496424769021325900724457040, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e95 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,true,true,true]⟩, ⟨[true,false,true,false,false,false],[],[false,true,true,true,true]⟩,
  6544280952520117440036578418924088893624806687272711530596208, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e96 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,true]⟩, ⟨[true,false,true,false,false,true],[],[true,false]⟩,
  29087261819199665923526744132227829762315525349985795908817328, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e97 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,true]⟩, ⟨[true,false,true,false,false,true],[],[true]⟩,
  2784201204343809427523480195633120459706998930753723501698008, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9)]⟩


private def e98 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,false]⟩, ⟨[false,false,false,true,true,false],[],[true]⟩,
  6283675485586110281540917937265598833872297482607573177103296, [
  (.fR,9)]⟩


private def e99 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true]⟩, ⟨[false,false,true,true,true,true],[],[true,false,false]⟩,
  1603465059247663625719382087826470710740573157557107464271720, [
  (.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),
  (.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e100 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,true,false]⟩, ⟨[true,false,true,false,false,true],[],[true,false]⟩,
  6999769064634241294748608116508524034922557913305746349061208, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def chunk4 : List PadEdge := [
  e81,e82,e83,e84,e85,e86,e87,e88,e89,e90,e91,e92,e93,e94,e95,e96,e97,e98,e99,e100]

private theorem valid_chunk4 : chunk4.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk4 : chunk4.all (goodShape 6 0) = true := by decide

private def e101 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,true]⟩, ⟨[false,true,true,false,false,true],[],[false,true,true,true]⟩,
  79968398444049467169094889593939029940809866516360635195396384, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),
  (.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),
  (.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e102 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,false,false,true]⟩, ⟨[true,false,true,false,false,true],[],[false,false,true]⟩,
  4336495400942221360168443935428819926724266854474430504063472, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def e103 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,false,true,true]⟩, ⟨[true,false,true,false,false,true],[],[false,true,false,true]⟩,
  12731148679111315940646477630538537624109255347865798662289784, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e104 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,true,false,true]⟩, ⟨[true,false,true,false,false,true],[],[true,false,false]⟩,
  7722067041902592946499330881960390989035695808567979426814624, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def e105 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,true,true,true]⟩, ⟨[false,false,true,true,true,true],[],[false,false,false,false,true]⟩,
  3504425224101751006133461400541671632697450140461884279704696, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e106 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,true,false]⟩, ⟨[false,false,false,true,true,false],[],[true,true,true]⟩,
  11357792095551163160957843584215731109222649040442010259601384, [
  (.fR,11)]⟩


private def e107 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,true,true]⟩, ⟨[false,false,true,true,true,true],[],[true,false,false,true,true]⟩,
  15869965158732614992350980596598170269838621730870139530538800, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e108 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,true,true]⟩, ⟨[false,true,true,false,false,true],[],[false,true,true,true,false]⟩,
  2958631661662686723504780208918648255890109522274084100096768, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),(.t2,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),
  (.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,13)]⟩


private def e109 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,false,false,false,true]⟩, ⟨[true,false,true,false,false,true],[],[false,false,false,true,false]⟩,
  1634369743519501433727079287079288448409092641310842721656512, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e110 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,false,true,true,false]⟩, ⟨[false,false,false,true,true,false],[],[true,false,true,true]⟩,
  11274970343774840879894280635589011726626918551973750815674984, [
  (.fR,12)]⟩


private def e111 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,false,true,true]⟩, ⟨[true,false,false,true,false,false],[],[true,false,false,true,true]⟩,
  4259060423195072732081928789369332964290344281390403396518560, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),
  (.l2,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13)]⟩


private def e112 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,true,false,false]⟩, ⟨[false,false,false,true,true,false],[],[true,true,true]⟩,
  10417524692407669380186288972846138901982231448043814862763576, [
  (.fR,12),(.fR,11)]⟩


private def e113 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,true,true,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,true,true]⟩,
  50240796086178833563567966046487649729105837284156956883100536, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),
  (.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,15),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),
  (.f0,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,15),(.tR,14),
  (.f2,13),(.f1,12),(.t0,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),
  (.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),
  (.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,15),(.fR,14),(.tR,13),
  (.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,14),(.fR,13),(.fR,12)]⟩


private def e114 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[]⟩, ⟨[true,true,true,false,false,true],[],[]⟩,
  129998562943049849722941906992410416793758132839371651180417536, [
  (.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e115 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,true]⟩, ⟨[true,false,true,false,true,true],[],[false,true]⟩,
  276622134168866290898099281691339279281458687164579411215056, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e116 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[false,true,false]⟩, ⟨[false,false,false,true,true,true],[],[false,true]⟩,
  19159321299963240236934098632828609724640581380371089618037614, [
  (.fR,10)]⟩


private def e117 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,true,false]⟩, ⟨[true,false,true,false,true,true],[],[false,true]⟩,
  10288929950736339345676229578272771862530376379842548403125536, [
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e118 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,true,true]⟩, ⟨[true,false,true,false,true,true],[],[false,true,true]⟩,
  13664446634978134229018597545418786046668908904544557395191088, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e119 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[false,true,false,false]⟩, ⟨[false,false,false,true,true,true],[],[false,true]⟩,
  5533227091800666548954080702806114819949809303531259971640184, [
  (.fR,11),(.fR,10)]⟩


private def e120 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[false,true,true,false]⟩, ⟨[false,false,false,true,true,true],[],[false,true,true]⟩,
  6664977813030720660030917303861672927065017609895900706901136, [
  (.fR,11)]⟩


private def chunk5 : List PadEdge := [
  e101,e102,e103,e104,e105,e106,e107,e108,e109,e110,e111,e112,e113,e114,e115,e116,e117,e118,e119,e120]

private theorem valid_chunk5 : chunk5.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk5 : chunk5.all (goodShape 6 0) = true := by decide

private def e121 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[false,true,true,true]⟩, ⟨[false,true,false,false,false,false],[],[false,true,false,false,true]⟩,
  3921068825584831459805155048177092936527339330403690651867504, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e122 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,false,false,true]⟩, ⟨[true,true,true,false,false,false],[],[true,false,true,true]⟩,
  8959186097408753748096749133202617325013449413781307618874184, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11),
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),
  (.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e123 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,true,false,false]⟩, ⟨[false,false,false,true,true,true],[],[true,true,false]⟩,
  28886939942896946857206898355340754767701474062333076149560072, [
  (.fR,11)]⟩


private def e124 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,true,true,true]⟩, ⟨[true,false,true,false,true,true],[],[false,true,true,true]⟩,
  777778706645992457096940978757630504099765190044912624393352, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e125 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,true,true,true]⟩, ⟨[false,true,false,false,false,false],[],[true,true,false,true,true]⟩,
  1075178779576332771752701951090943848716545371876722606955096, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e126 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,false,false,false,true]⟩, ⟨[false,true,false,false,false,false],[],[false,true,true,false]⟩,
  7083031423799277637427188660006912271260988988523374955912768, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,12)]⟩


private def e127 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,true,false,false,true]⟩, ⟨[true,false,true,false,true,true],[],[false,false,true,true,false]⟩,
  13325157626955767556296226868648628827205792131510720725494312, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e128 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,true]⟩, ⟨[true,false,true,true,false,false],[],[true]⟩,
  32469074255128847759341289441685678675408582590370263742736928, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9)]⟩


private def e129 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,true]⟩, ⟨[true,false,true,true,false,false],[],[false,true,false]⟩,
  11614556697470745923548097912267541632179785116335741413898520, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e130 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,true,false]⟩, ⟨[true,false,true,true,false,false],[],[true,false]⟩,
  238400228305307574908733958115695931882667648187947904692076360, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e131 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[true,true,true]⟩, ⟨[true,true,true,false,true,false],[],[true,false,true,false]⟩,
  10398696937693717694200801562010840323373379707237726924712064, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),
  (.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e132 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,false,true]⟩, ⟨[true,false,true,true,false,false],[],[false,false,true,false]⟩,
  8448122794519908119938143279540231435778234639140286030088772, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e133 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,false,true]⟩, ⟨[true,false,true,true,false,false],[],[false,false,true]⟩,
  19765790380571678273240324452494525644585164959397808554761764, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def e134 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,true,false]⟩, ⟨[true,false,true,true,false,false],[],[false,true,false]⟩,
  19151873874021954956366721673534071132964227645660121000264616, [
  (.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e135 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,true,true]⟩, ⟨[true,false,true,true,false,false],[],[false,true,false,true]⟩,
  37703640671749238648113863266677113566939840418621887823335072, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e136 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,true,false,false]⟩, ⟨[false,false,true,false,false,false],[],[false,true]⟩,
  95949083693274973104755587275130476328279615343797449083553730, [
  (.fR,11),(.fR,10)]⟩


private def e137 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,true,true,true]⟩, ⟨[true,false,true,true,false,false],[],[true,false,true,true]⟩,
  8172395399157140529117137129812717120015392738739395832690144, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e138 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[true,false,false,true]⟩, ⟨[true,false,true,true,false,false],[],[true,true,true,false]⟩,
  347820905447817085578443186408623328141917595883903416854536, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e139 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[true,true,true,false]⟩, ⟨[true,true,true,false,true,false],[],[true,false,true,false]⟩,
  13541857359286997553326274540849960103475215838322070832825640, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),
  (.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),
  (.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e140 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[true,true,true,true]⟩, ⟨[true,false,false,true,true,true],[],[true,true]⟩,
  16487505002437516309909129827917431009224641903094229177285632, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),(.t2,11),
  (.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),
  (.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,13),(.fR,12),
  (.fR,11),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def chunk6 : List PadEdge := [
  e121,e122,e123,e124,e125,e126,e127,e128,e129,e130,e131,e132,e133,e134,e135,e136,e137,e138,e139,e140]

private theorem valid_chunk6 : chunk6.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk6 : chunk6.all (goodShape 6 0) = true := by decide

private def e141 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,false,false,true]⟩, ⟨[true,false,true,true,false,false],[],[false,false,false,true,false]⟩,
  4845000564886876408741970252278058666380918026693898655338384, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e142 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,false,false,true]⟩, ⟨[true,false,true,true,false,false],[],[false,false,false,true]⟩,
  29942009488907177244285613750377771713457920084844813789379120, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e143 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,false,true,false]⟩, ⟨[false,false,true,false,false,false],[],[false,false,false,true]⟩,
  4156773852495419840719030933817065691762420933970490645791384, [
  (.fR,12)]⟩


private def e144 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,true,false,true]⟩, ⟨[true,false,true,true,false,false],[],[false,true,false,false]⟩,
  16765841492548455966573957121368146647472205648182341883537888, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e145 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,true,true,true]⟩, ⟨[true,false,true,true,false,false],[],[false,true,false,true,true]⟩,
  4664041170289836488034954198432514416674628224836452818690712, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e146 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,true,false,false,false]⟩, ⟨[false,false,true,false,false,false],[],[false,true,false,false]⟩,
  100239911444385882802491749561425320654078822104325964496844058, [
  (.fR,12)]⟩


private def e147 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,true,false,false,false]⟩, ⟨[false,false,true,false,false,false],[],[false,true,false]⟩,
  289351230840854946540755973970227535160546488361243088201575798, [
  (.fR,12),(.fR,11)]⟩


private def e148 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,true,false,false,true]⟩, ⟨[true,false,true,true,false,false],[],[false,true,true,true,false]⟩,
  1708320816574398079366348061564826227044393292746564165510208, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e149 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[true,false,false,true,true]⟩, ⟨[true,false,true,true,false,false],[],[true,true,true,false,true]⟩,
  23003066178717751736169581887986117033956172801649489313296032, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e150 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[true,true,true,false,true]⟩, ⟨[true,true,true,false,true,false],[],[true,false,true]⟩,
  5750766544679437934042395471996529258489043200412372328324008, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11)]⟩


private def e151 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[true,true,true,true,true]⟩, ⟨[false,false,true,true,false,true],[],[true,true,false,true,true]⟩,
  7394350819825456306976109097495464839521678241382700899524152, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),
  (.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,15),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),
  (.t0,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,14),(.fR,13)]⟩


private def e152 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[true,true,true,true,true]⟩, ⟨[true,true,false,true,false,false],[],[false,true,false,false,true]⟩,
  10147893385827663113187393541632664309934775196580066241613008, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),
  (.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,15),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),
  (.t0,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,14),(.fR,13),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e153 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[]⟩, ⟨[false,true,true,true,true,false],[],[]⟩,
  58533920452646439549251595499300877043322085470589816779968936, [
  (.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5),(.t1,4),(.t2,3),
  (.t2,2),(.t2,1),(.l2,0)]⟩


private def e154 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false]⟩, ⟨[false,true,true,true,true,false],[],[]⟩,
  31183423670019163254031148063427437483859703699651743157690608, [
  (.fR,8),(.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,6),(.tR,5),(.t2,4),(.t2,3),
  (.f2,2),(.t1,1),(.l2,0),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5),(.t1,4),
  (.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e155 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true]⟩, ⟨[true,false,true,true,true,false],[],[false]⟩,
  188842470557961463409963085331973361904893095821177815350632, [
  (.tR,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e156 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,false]⟩, ⟨[false,false,true,false,false,true],[],[false]⟩,
  15505321338201819337114891943984973249349350855554777878969864, [
  (.fR,9)]⟩


private def e157 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,true]⟩, ⟨[true,false,true,true,true,false],[],[false,true]⟩,
  145455796044495759848211682372692063965583943288155257249463384, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e158 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,true,false]⟩, ⟨[false,true,false,false,true,false],[],[true,true]⟩,
  45380154968890593169936989831145574900990208587717886191148704, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),
  (.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e159 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,true,true]⟩, ⟨[false,true,false,false,true,false],[],[true,true,false,false]⟩,
  4099039188608769417558603239982158146607227983818200357359416, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),
  (.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e160 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,false,false]⟩, ⟨[false,false,true,false,false,true],[],[true,false]⟩,
  18302458668544459053127707291335311983433659689189870986715712, [
  (.fR,10)]⟩


private def chunk7 : List PadEdge := [
  e141,e142,e143,e144,e145,e146,e147,e148,e149,e150,e151,e152,e153,e154,e155,e156,e157,e158,e159,e160]

private theorem valid_chunk7 : chunk7.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk7 : chunk7.all (goodShape 6 0) = true := by decide

private def e161 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,true,true]⟩, ⟨[true,false,true,true,true,false],[],[false,true,true]⟩,
  14467422291638017043655028043007027793586526203032686886850336, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e162 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,true,false,false]⟩, ⟨[false,false,true,false,false,true],[],[false,true,false]⟩,
  3483081210696670549480451989198919725425847691772659728988184, [
  (.fR,11)]⟩


private def e163 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,true,false,true]⟩, ⟨[false,true,false,false,true,false],[],[true,true]⟩,
  17307715683810276768581217331343145517485938116418791451652200, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11),
  (.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e164 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,true,true,true]⟩, ⟨[false,true,false,false,true,false],[],[true,true,false,false,true]⟩,
  4290827751110909697736162286294844325799206760528515413290328, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e165 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,false,false,false]⟩, ⟨[false,false,true,false,false,true],[],[true,false,false]⟩,
  18302458668544459053127707291335311983433659689189870986715712, [
  (.fR,11)]⟩


private def e166 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,true,false,false]⟩, ⟨[false,false,true,false,false,true],[],[true,true,false]⟩,
  5939554582378981948959898537441294422766618487208087176781401, [
  (.fR,11)]⟩


private def e167 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,true,false,false]⟩, ⟨[false,false,true,false,false,true],[],[true,true]⟩,
  209695948782600652023066798076287237308702743750175368360767823, [
  (.fR,11),(.fR,10)]⟩


private def e168 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,false,false,false,true]⟩, ⟨[false,true,false,false,true,false],[],[false,true,false,true]⟩,
  87317121714417340496120966026906653299498119603733921363608, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,12)]⟩


private def e169 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,false,true,true,true]⟩, ⟨[true,true,true,false,true,true],[],[true,true,false,false,true]⟩,
  13860208431838696277358690066598808898047810931945544128102520, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e170 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,true,false,false,true]⟩, ⟨[false,true,false,false,true,false],[],[true,false,false,true,true]⟩,
  2404078260952568963196330563975460376175189482923530681728696, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e171 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,true,false,true,false]⟩, ⟨[false,false,true,false,false,true],[],[false,true,false,true]⟩,
  2370808347045205706834750586247456208116668207149814113521824, [
  (.fR,12)]⟩


private def e172 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,false,false,true,false]⟩, ⟨[false,false,true,false,false,true],[],[true,false,false,true]⟩,
  307816244622048081075390271432268185032688872908056293908336, [
  (.fR,12)]⟩


private def e173 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,false,false,true,true]⟩, ⟨[false,true,false,false,true,false],[],[true,true,true,true]⟩,
  1041646256641033209194859625433772672614042340137589966600336, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,13),(.fR,12)]⟩


private def e174 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,true,false,true,true]⟩, ⟨[true,false,true,true,true,false],[],[false,true,false,false,true]⟩,
  11546310142845242110783142891141473499901906686417261722208000, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e175 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,true,true,true,false]⟩, ⟨[false,false,true,false,false,true],[],[true,true,true,true]⟩,
  6978225360521592401495323316888218178388306314979550812839656, [
  (.fR,12)]⟩


private def e176 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,true,true,true,false]⟩, ⟨[true,false,true,true,true,false],[],[false,true,true,true]⟩,
  34864405869890890830338068444771699229903407710759767211752488, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e177 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,true]⟩, ⟨[true,false,true,true,true,true],[],[true,false]⟩,
  34292817707489241804704834917231766270067344448393326402923632, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e178 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,true]⟩, ⟨[true,false,true,true,true,true],[],[true]⟩,
  915115335220358884279434276298012440522465602901519414747563304, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9)]⟩


private def e179 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,false,true]⟩, ⟨[true,false,true,true,true,true],[],[false,true,false]⟩,
  27134287605286227451595351719484627160640163958189898072905712, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e180 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,true,true]⟩, ⟨[false,true,true,true,true,false],[],[true,false,false,true]⟩,
  11982762552315669646618169484433420724265269942739223336340184, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),
  (.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),
  (.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def chunk8 : List PadEdge := [
  e161,e162,e163,e164,e165,e166,e167,e168,e169,e170,e171,e172,e173,e174,e175,e176,e177,e178,e179,e180]

private theorem valid_chunk8 : chunk8.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk8 : chunk8.all (goodShape 6 0) = true := by decide

private def e181 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,true,true]⟩, ⟨[true,false,true,false,true,false],[],[false,false,true,true]⟩,
  11925719001144505361464955515794474696322030257628639607295680, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),
  (.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),
  (.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),
  (.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),
  (.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),
  (.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e182 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,false,false,true]⟩, ⟨[true,false,true,true,true,true],[],[false,false,true,false]⟩,
  16474663313216438542043863951194781063801006665504925641413712, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e183 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,true,true,true]⟩, ⟨[true,true,true,true,false,true],[],[true,false,false,true,false]⟩,
  47275469193589828199943012198930634653668582314280946840970816, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),(.f2,11),
  (.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e184 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,false,false,true]⟩, ⟨[true,false,true,true,true,true],[],[true,true,true,false]⟩,
  11443354661007682157266046437063186805957421784775257308170136, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e185 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,false,false,true]⟩, ⟨[true,false,true,true,true,true],[],[true,true,true]⟩,
  23658895712145621164737879345840701082494753662692585425696432, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def e186 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,true,false,false]⟩, ⟨[false,false,true,false,true,false],[],[true,true]⟩,
  20890778653969902917463445452401326483919531850962067413919865, [
  (.fR,11),(.fR,10)]⟩


private def e187 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,false,false,false,true]⟩, ⟨[true,false,true,true,true,true],[],[false,false,false,true]⟩,
  10478321083002259506735063832872142004691080842502501226343336, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e188 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,false,false,true,false]⟩, ⟨[true,false,true,true,true,true],[],[false,false,true,false]⟩,
  4895748376074944466446974442877137856149327345378686456956056, [
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e189 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,false,true,true,true]⟩, ⟨[true,false,true,true,true,true],[],[false,true,false,true,true]⟩,
  3361754151706451068026969895177900580446893094887990124639472, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e190 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,true,true,true,true]⟩, ⟨[true,false,true,true,true,true],[],[true,false,true,true,true]⟩,
  3299904772387362499933979356616723312683261433798520876480280, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e191 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,false,false,true,true]⟩, ⟨[true,false,true,true,true,true],[],[true,true,true,false,true]⟩,
  23003066178717751736169581887986117033956172801649489313296032, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e192 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,true,false,false,false]⟩, ⟨[false,false,true,false,true,false],[],[true,true,false,false]⟩,
  20890778653969902917463445452401326483919531850962067413919865, [
  (.fR,12)]⟩


private def e193 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,true,false,false,false]⟩, ⟨[false,false,true,false,true,false],[],[true,true,false]⟩,
  10030350522738038344743059712651751936019149736893525739432223, [
  (.fR,12),(.fR,11)]⟩


private def e194 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,true,true,true,false]⟩, ⟨[false,false,true,false,true,false],[],[true,true,true,true]⟩,
  11025148281729256126564998312910759681830104352393606317830224, [
  (.fR,12)]⟩


private def e195 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true]⟩, ⟨[true,true,false,false,false,true],[],[false]⟩,
  41360550169497139739027414248820249494701835012777381271032776, [
  (.tR,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e196 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true]⟩, ⟨[true,true,true,true,true,true],[],[true,true]⟩,
  80243568688742819008666388600693560113081268943060300705455408, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),
  (.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e197 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,false]⟩, ⟨[false,false,true,false,true,true],[],[true,true]⟩,
  5293560264136013835215322436360551792338496623914501969052232, [
  (.fR,10)]⟩


private def e198 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,true]⟩, ⟨[true,true,false,false,false,true],[],[false,true,true]⟩,
  8954627481177500779168681330666535481480133673138640733804992, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e199 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,false,false,true]⟩, ⟨[false,true,false,true,false,false],[],[true,true,true,false]⟩,
  37959675501047824559471885654855607552068568550914779264997696, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e200 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,true,true,true]⟩, ⟨[false,true,true,true,true,true],[],[false,true,true,true,true]⟩,
  11896350814464185925943185196669443956452513469005819774069768, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),(.f2,11),
  (.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def chunk9 : List PadEdge := [
  e181,e182,e183,e184,e185,e186,e187,e188,e189,e190,e191,e192,e193,e194,e195,e196,e197,e198,e199,e200]

private theorem valid_chunk9 : chunk9.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk9 : chunk9.all (goodShape 6 0) = true := by decide

private def e201 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,false,true]⟩, ⟨[true,true,false,false,false,true],[],[false,true,false]⟩,
  18138665057078957767760173473222147934987500250463937489272544, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11)]⟩


private def e202 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,false,false,true,false]⟩, ⟨[false,true,false,true,false,false],[],[true,true,true,false]⟩,
  50747811188068057705004190599079189768409318684787801617672, [
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e203 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,true,false,false,false]⟩, ⟨[false,false,true,false,true,true],[],[false,true,false]⟩,
  50902993796276769728113688533023249388705141481509523846205216, [
  (.fR,12),(.fR,11)]⟩


private def e204 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,false,true,false]⟩, ⟨[false,false,true,false,true,true],[],[true,true,false,true]⟩,
  18138665057078957767760173473222147934987500250463937489272544, [
  (.fR,12)]⟩


private def e205 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,false,true,true]⟩, ⟨[true,true,false,false,false,true],[],[false,true,false,false,true]⟩,
  11286859712742444146682741978804009532378697602400185104632328, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e206 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,true,true,false]⟩, ⟨[true,true,false,false,false,true],[],[false,true,true,true]⟩,
  2998417646793323625919647890167640403893110323704667389278672, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e207 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[false,true]⟩, ⟨[true,true,false,false,true,false],[],[true]⟩,
  81536118994817328039802671528910069330658909734466493360165416, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,9)]⟩


private def e208 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,false]⟩, ⟨[false,false,true,true,false,false],[],[true]⟩,
  5421132483326114381829320711004300738917705992641265596226856, [
  (.fR,9)]⟩


private def e209 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,false]⟩, ⟨[false,true,false,true,true,false],[],[false]⟩,
  52793714568711027715182158065717304514125386899143677434098496, [
  (.fR,9),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),(.f2,6),
  (.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e210 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[false,true,false]⟩, ⟨[false,false,true,true,false,false],[],[false,true]⟩,
  46452245794193621789199013632577146117023097177738150343140568, [
  (.fR,10)]⟩


private def e211 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[false,true,false,false]⟩, ⟨[false,false,true,true,false,false],[],[false,true]⟩,
  5098574291525148845991872583390768926172565829284371097592472, [
  (.fR,11),(.fR,10)]⟩


private def e212 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,false,false,true]⟩, ⟨[true,true,false,false,true,false],[],[true,true,true,false]⟩,
  38530940241420975151933991456774064638327554963419169335089368, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e213 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,false,true,true]⟩, ⟨[false,false,false,false,false,false],[],[true,true,true,false]⟩,
  1418333015785311535374682023866838090036729118183929080202592, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),
  (.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12),(.tR,11),
  (.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12)]⟩


private def e214 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,true,true,false]⟩, ⟨[false,false,true,true,false,false],[],[true,true,true]⟩,
  4334559060873962148716736580373066888423695967915093941953792, [
  (.fR,11)]⟩


private def e215 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[false,false,false,true,false]⟩, ⟨[false,false,true,true,false,false],[],[false,false,false,true]⟩,
  4946496187263012524151978633476217045917736664063474258573728, [
  (.fR,12)]⟩


private def e216 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[false,true,false,false,true]⟩, ⟨[true,true,false,false,true,false],[],[false,true,true,true,false]⟩,
  24668534462651443509020452803401980720681404199390629958282512, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e217 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[false,true,false,true,true]⟩, ⟨[true,true,false,false,true,false],[],[true,false,false,false,true]⟩,
  1266455772933490853730439750774712828812557211527966098864392, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e218 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[false,true,false,true,true]⟩, ⟨[false,false,false,false,false,false],[],[true,false,false,true,false]⟩,
  37860013763384430111086568931051475894727944733235503170691440, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,13)]⟩


private def e219 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[false,true,true,true,false]⟩, ⟨[false,false,true,true,false,false],[],[false,true,true,true]⟩,
  6049268215781912741979996760337390988086427506393080904892240, [
  (.fR,12)]⟩


private def e220 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,false,false,true,true]⟩, ⟨[true,true,false,false,true,false],[],[true,true,true,false,true]⟩,
  11501533089358875868084790943993058516978086400824744656648016, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def chunk10 : List PadEdge := [
  e201,e202,e203,e204,e205,e206,e207,e208,e209,e210,e211,e212,e213,e214,e215,e216,e217,e218,e219,e220]

private theorem valid_chunk10 : chunk10.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk10 : chunk10.all (goodShape 6 0) = true := by decide

private def e221 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,false,true,true,false]⟩, ⟨[false,false,true,true,false,false],[],[true,false,true,true]⟩,
  217963807301315505633231817622984221885004675702452782839424, [
  (.fR,12)]⟩


private def e222 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,false,true,true,true]⟩, ⟨[false,false,false,false,false,false],[],[true,true,true,false,false]⟩,
  1556961473718691057603361626140288047374248219209011575092888, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13)]⟩


private def e223 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,false,true]⟩, ⟨[false,false,false,false,false,true],[],[false,true]⟩,
  38004507510548526254941233779750655382411890885382633331132192, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),
  (.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),
  (.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e224 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,true,false]⟩, ⟨[false,false,true,true,false,true],[],[false,true]⟩,
  7052347370565939327066508081391318565546952070895578107969088, [
  (.fR,10)]⟩


private def e225 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,true,true]⟩, ⟨[false,false,true,false,false,true],[],[true,true,false,false]⟩,
  215635503364979633972026696613728531731469362237383455537549224, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),
  (.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),
  (.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e226 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,false]⟩, ⟨[true,true,false,true,false,false],[],[false,true]⟩,
  69915215056211025040022304892505015290630471646930315598215536, [
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e227 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,true]⟩, ⟨[true,true,false,true,false,false],[],[false,true,true]⟩,
  14659617983106035826000145565825177121922596253933100074482904, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e228 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,false,true,true]⟩, ⟨[false,false,false,false,false,true],[],[false,true]⟩,
  13974213460822948042639481234094304626415283545941193708788400, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),
  (.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12),(.fR,11),
  (.fR,10),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e229 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,true,true,true]⟩, ⟨[false,false,false,false,false,true],[],[false,true,false,true,true]⟩,
  3361754151706451068026969895177900580446893094887990124639472, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),(.f2,11),
  (.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,13)]⟩


private def e230 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,false,true]⟩, ⟨[true,true,false,true,false,false],[],[false,true,false]⟩,
  19859332378752755343511950741368378143115793393811705723182248, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11)]⟩


private def e231 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,true,false]⟩, ⟨[false,false,true,true,false,true],[],[true,true,true]⟩,
  933657436771906829014334182223795153280840447836947259141648, [
  (.fR,11)]⟩


private def e232 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,false,false,true,true]⟩, ⟨[false,false,false,false,false,true],[],[false,false,false,true]⟩,
  8894699150670826130712988736391932746050397519876446306304496, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0)]⟩


private def e233 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,false,true,true,true]⟩, ⟨[false,false,false,false,false,true],[],[true,false,false,true,false]⟩,
  3263869693642814915015056396159949291244463477260113277765720, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13)]⟩


private def e234 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,false,false,true]⟩, ⟨[true,true,false,true,false,false],[],[false,false,true,true,false]⟩,
  4290827751110909697736162286294844325799206760528515413290328, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e235 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,true,true,false]⟩, ⟨[false,false,true,true,false,true],[],[true,true,true,true]⟩,
  8144111334798561208521359957652080256029309744901473962416048, [
  (.fR,12)]⟩


private def e236 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,true,true,true]⟩, ⟨[true,true,false,true,false,false],[],[false,true,true,true,true]⟩,
  22593586035046624054689671677932933439188065425497716592136, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e237 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[true]⟩, ⟨[false,false,false,false,true,false],[],[true,false]⟩,
  75431785144310348595937168885589612533119862904101928897151872, [
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6),(.f2,5),
  (.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0)]⟩


private def e238 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,false,true]⟩, ⟨[true,true,false,true,false,true],[],[false,true]⟩,
  4509645499909900462948337063604099396609136726051445095931008, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10)]⟩


private def e239 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,false,false,true]⟩, ⟨[true,true,false,true,false,true],[],[false,false,true]⟩,
  18345184680813631187131260365636307489092348351804779700667664, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11)]⟩


private def e240 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,false,true,true]⟩, ⟨[true,true,false,true,false,true],[],[false,true,false,true]⟩,
  8913526841955166406491782815440892194690409750300776812446976, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def chunk11 : List PadEdge := [
  e221,e222,e223,e224,e225,e226,e227,e228,e229,e230,e231,e232,e233,e234,e235,e236,e237,e238,e239,e240]

private theorem valid_chunk11 : chunk11.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk11 : chunk11.all (goodShape 6 0) = true := by decide

def chunks1 : List (List PadEdge) := [
  chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11]

theorem valid1 : chunks1.flatten.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by
  simp only [
    chunks1,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,valid_chunk0,
    valid_chunk1,valid_chunk2,valid_chunk3,valid_chunk4,valid_chunk5,valid_chunk6,valid_chunk7,valid_chunk8,
    valid_chunk9,valid_chunk10,valid_chunk11]

theorem shape1 : chunks1.flatten.all (goodShape 6 0) = true := by
  simp only [
    chunks1,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,shape_chunk0,
    shape_chunk1,shape_chunk2,shape_chunk3,shape_chunk4,shape_chunk5,shape_chunk6,shape_chunk7,shape_chunk8,
    shape_chunk9,shape_chunk10,shape_chunk11]

end LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes
