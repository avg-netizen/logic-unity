import LogicUnity.Lanes.AstraC4.PaddedBitModel

/-! Group 1 of the fixed binary-one pad certificate. -/

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def e0 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[]⟩, ⟨[false,false,false,true,false,false],[],[]⟩,
  14974486132108319652115433801120990004200728947981661292536870053048252, [
  (.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),
  (.t1,2),(.t2,1),(.l2,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


def pos : Rule → ℕ
  | .f0 => 3
  | .f1 => 4
  | .f2 => 1
  | .fR => 7
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
  | .t0 => 3
  | .t1 => 3
  | .t2 => 2
  | .tR => 6

theorem uses (r : Rule) : (r, pos r) ∈ e0.path := by cases r <;> decide

theorem positive : 0 < e0.weight := by decide

theorem valid0 : (goodPadEdgeFor fixedBinaryOnePadWord) e0 = true := by decide

theorem shape0 : (goodShape 6 0) e0 = true := by decide

private def e1 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[false,false,false,true]⟩, ⟨[true,false,false,false,false,false],[],[true,false,true]⟩,
  68937976316594149875846907432234521609478845780235213752473043788808, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def e2 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[false,false,true,true]⟩, ⟨[true,false,false,false,false,false],[],[true,true,false,true]⟩,
  267317900211435193592809972037256159356864162517959337399727935153894, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e3 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[false,true,true,false]⟩, ⟨[false,false,false,false,false,false],[],[false,true,true]⟩,
  826872441314029360756347251608721950555776448943970171694028927689068, [
  (.fR,11)]⟩


private def e4 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,true,true,false]⟩, ⟨[false,false,false,false,false,false],[],[true,true,true]⟩,
  450446145801519340461733460694864280125819967793496238646509759233132, [
  (.fR,11)]⟩


private def e5 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[false,false,false,true,false]⟩, ⟨[false,false,false,false,false,false],[],[false,false,false,true]⟩,
  130992091885627454040681665862152046780275523638198220631375044408564, [
  (.fR,12)]⟩


private def e6 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[false,false,true,true,true]⟩, ⟨[true,false,false,false,false,false],[],[true,true,false,true,true]⟩,
  758556011699502071673029579711694118699463509973326547624951091511740, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e7 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[false,true,false,true,true]⟩, ⟨[false,true,false,false,false,true],[],[true,true,false,false,false]⟩,
  765939533751038043361444200761379528121551396567391941123795353453400, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),
  (.l2,0)]⟩


private def e8 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[false,true,true,true,true]⟩, ⟨[true,true,true,false,true,false],[],[true,true,false,true,true]⟩,
  722211931735718296979013212170059989996760464766642311678123485664502, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,13)]⟩


private def e9 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,false,false,false,false]⟩, ⟨[false,false,false,false,false,false],[],[true,false,false]⟩,
  36539609809732236002134861119018126989488287986461043485323361118670, [
  (.fR,12),(.fR,11)]⟩


private def e10 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,false,true,true,false]⟩, ⟨[false,false,true,false,false,false],[],[true,true,true,true,false]⟩,
  16666299461219181073570120219894710328551843702387233040748124799462, [
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e11 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,true,false,true,true]⟩, ⟨[true,false,true,true,false,true],[],[false,false,true,false,true]⟩,
  400281194555130600023596134428618274267283696516628600128156433993658, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0)]⟩


private def e12 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,true,true,false,true]⟩, ⟨[true,true,true,false,true,true],[],[false]⟩,
  356179224776314175964679766011096416675950249233363010535200749090650, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),(.fR,11),
  (.fR,10),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e13 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true]⟩, ⟨[true,false,false,false,true,false],[],[true]⟩,
  16364922611878530083145634418141632300670253632740347028181342456539272, [
  (.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e14 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true]⟩, ⟨[true,false,false,false,true,false],[],[true,true]⟩,
  1580873693239603837457296450931684696142663342827869902667323566660418, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e15 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,false,false]⟩, ⟨[false,false,false,false,false,true],[],[false]⟩,
  160322689661501925177629177346962644796649883024474731230388506119224, [
  (.fR,10),(.fR,9)]⟩


private def e16 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,true,true]⟩, ⟨[false,false,true,false,false,true],[],[true,true,true,false]⟩,
  182842824384858888764128084885322424982156982169233417419744174474170, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),
  (.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e17 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,false,false]⟩, ⟨[false,false,false,false,false,true],[],[true,false]⟩,
  264374847993978910013263203092461185268958983423808759210781178962792, [
  (.fR,10)]⟩


private def e18 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,false,false]⟩, ⟨[false,false,false,false,false,true],[],[true]⟩,
  1438311657973541270540266416977938392129599866567835250793138544175024, [
  (.fR,10),(.fR,9)]⟩


private def e19 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true,false]⟩, ⟨[true,false,false,false,true,false],[],[true,true]⟩,
  14258225462209705504760312396901073351604081914795656232099334323734, [
  (.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e20 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true,true]⟩, ⟨[true,false,false,false,true,false],[],[true,true,true]⟩,
  4219130201770472069330685943370205644284463794702535256948378642377190, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def chunk0 : List PadEdge := [
  e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]

private theorem valid_chunk0 : chunk0.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk0 : chunk0.all (goodShape 6 0) = true := by decide

private def e21 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,false,false,false]⟩, ⟨[false,false,false,false,false,true],[],[false,false]⟩,
  140694808849179203226387295186684049594537695923336981896643647332206, [
  (.fR,11),(.fR,10)]⟩


private def e22 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,false,false,true]⟩, ⟨[false,false,true,false,false,true],[],[true,false,false]⟩,
  45602112225882259268860875498548732470187881561581282324319539904920, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),
  (.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,11)]⟩


private def e23 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,true,true,true]⟩, ⟨[true,false,false,false,true,false],[],[false,false,true,true]⟩,
  163574811493607044726615584483905412637107825284535678760570094633448, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e24 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,false,true,true]⟩, ⟨[true,false,false,false,true,false],[],[true,false,false,true]⟩,
  598615219233942263274294420138686639973211459296060447770016674934048, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e25 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,false,true,true,true]⟩, ⟨[true,false,true,true,true,false],[],[false,true,true,true,true]⟩,
  43657539438478188852090408625766903332996702726462643922677235929562, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e26 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,true,true,false,true]⟩, ⟨[true,false,false,false,true,false],[],[false,false,true,false]⟩,
  462393966031654284516318690570056550360578570707880100948959247811578, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e27 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[false,true,true,true,true]⟩, ⟨[true,false,false,false,true,false],[],[false,false,true,true,true]⟩,
  373687393811157032633475701475868491227190512004575758430630946498168, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e28 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,false,true,true,true]⟩, ⟨[true,false,false,false,true,false],[],[true,false,false,true,true]⟩,
  384241165394470155619287025417046529509731423272213783656133132098832, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e29 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true,false,true,true]⟩, ⟨[true,false,false,false,true,false],[],[true,true,false,false,true]⟩,
  422647169730377171466395401999127952157726522370147818716100480704054, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e30 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true,false,true,true]⟩, ⟨[false,true,true,true,false,true],[],[true,true,false,true]⟩,
  103073643544159236117857530435520556486509460892683538236124201368180, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),
  (.l2,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),
  (.f1,1),(.l0,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),
  (.t2,1),(.l2,0)]⟩


private def e31 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true,true,false,true]⟩, ⟨[true,false,false,false,true,false],[],[true,true,true,false]⟩,
  112603880740598382980259304616714479129041083422970853126672223770564, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e32 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true,true,true,true]⟩, ⟨[true,false,false,false,true,false],[],[true,true,true,true,true]⟩,
  26627817214223345706894286358358650455184075750115648847140473287428, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e33 : PadEdge :=
  ⟨⟨[false,false,false,false,false,true],[],[true,true,true,true,true]⟩, ⟨[true,false,true,false,false,true],[],[false,true,true,true,false]⟩,
  1105557930644955768841887863637889799158282913058519351613530577814724, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,14),(.t2,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),
  (.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),
  (.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,15),(.f2,14),(.f1,13),(.f0,12),
  (.t0,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,16),
  (.tR,15),(.f2,14),(.t1,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,15),(.fR,14),(.fR,13)]⟩


private def e34 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,true,true]⟩, ⟨[true,true,false,false,false,false],[],[false,true,false]⟩,
  1053486353187464427441619638878261150624148734349709783218055016867556, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),
  (.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),
  (.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e35 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,false,true,false]⟩, ⟨[false,false,false,false,true,false],[],[false,false,true]⟩,
  533947165029101224142994251646067416314219898700404758389650209924274, [
  (.fR,11)]⟩


private def e36 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[true,false,true,true]⟩, ⟨[true,true,false,false,false,false],[],[true,false,true,true]⟩,
  304523507298461937669602449159585200573930029501401615427317615834494, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e37 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[true,false,true,true]⟩, ⟨[false,true,false,true,false,false],[],[false,true,false,false,true]⟩,
  24251619543261249593605995424451758231419988268688392863666903617042, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e38 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[true,true,true,false]⟩, ⟨[false,false,false,false,true,false],[],[true,true,true]⟩,
  301079180316421318967425238012031137951027229418204266209323676745774, [
  (.fR,11)]⟩


private def e39 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[true,true,true,false]⟩, ⟨[false,true,false,true,false,false],[],[true,false,false,true,false]⟩,
  485138478539044447670995078787310974859587560503993183110857520771154, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),
  (.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e40 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,false,true,false,true]⟩, ⟨[true,false,false,false,true,true],[],[true,true,false,false,false]⟩,
  389967328809441168224109152660715895074604820650077969276285517752306, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def chunk1 : List PadEdge := [
  e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40]

private theorem valid_chunk1 : chunk1.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk1 : chunk1.all (goodShape 6 0) = true := by decide

private def e41 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,false,true,true,true]⟩, ⟨[true,false,false,false,true,true],[],[true,true,false,true,true]⟩,
  1181308037137243444027098932600188923843093188289478534176221631798006, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e42 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,true,false,false,true]⟩, ⟨[true,false,false,false,true,true],[],[true,true,true,true,false]⟩,
  492100581318975441823566990173090695610306192481073971397863864836556, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e43 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,true,false,true,true]⟩, ⟨[true,true,false,false,false,false],[],[false,false,false,true,false]⟩,
  37112642579164489387560309858887132339802515763216327907891774313022, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0)]⟩


private def e44 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[false,true,true,true,true]⟩, ⟨[true,true,true,true,true,false],[],[false,true,true,true,false]⟩,
  1312940086591138910119788803033375546913203197068608228067828824766006, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),
  (.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,13)]⟩


private def e45 : PadEdge :=
  ⟨⟨[false,false,false,false,true,false],[],[true,false,true,true,true]⟩, ⟨[true,true,false,false,false,false],[],[true,false,true,true]⟩,
  734428268740016068504669229155734387929710921566831749053794813198882, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13),(.fR,12)]⟩


private def e46 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[false]⟩, ⟨[true,false,false,true,false,true],[],[]⟩,
  2294793740532678501317580609691949933530909866557494385048484516333978, [
  (.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e47 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true]⟩, ⟨[true,false,false,true,false,true],[],[true]⟩,
  1358739165408491925910690391194539049094221233821832433358463305423172, [
  (.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e48 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[false,false]⟩, ⟨[false,false,false,false,true,true],[],[false]⟩,
  338452364250960165420018060062785880121453029911287926708422958886126, [
  (.fR,9)]⟩


private def e49 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,false]⟩, ⟨[false,false,false,false,true,true],[],[true]⟩,
  43807687405125680043506181220846543916929181006938144241120971274472, [
  (.fR,9)]⟩


private def e50 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,true]⟩, ⟨[true,false,false,true,false,true],[],[true,true]⟩,
  801041692597676306843776644903643507963602885664488472294249069464550, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e51 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,false,false]⟩, ⟨[false,false,false,false,true,true],[],[true]⟩,
  61270987070566912851186104436628987658410859942705588978458085211792, [
  (.fR,10),(.fR,9)]⟩


private def e52 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,false,true]⟩, ⟨[true,false,false,true,false,true],[],[true,false]⟩,
  68937976316594149875846907432234521609478845780235213752473043788808, [
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10)]⟩


private def e53 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,true,false]⟩, ⟨[true,false,false,true,false,true],[],[true,true]⟩,
  143380820909711707455981152965534324501359369159401409675503369097248, [
  (.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e54 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,false,false,true]⟩, ⟨[true,false,false,true,false,true],[],[false,true,true,false]⟩,
  797188181922899326676576418597120319439852447454663994138067890277952, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e55 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,false,true,true]⟩, ⟨[true,false,false,true,false,true],[],[true,false,false,true]⟩,
  70659913115090487132264307307964028542314738033616941503492930566564, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e56 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,true,true,false]⟩, ⟨[false,false,false,false,true,true],[],[true,true,true]⟩,
  175092737711149426371484314347508325671532064740864681107175755807636, [
  (.fR,11)]⟩


private def e57 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,true,true,true]⟩, ⟨[true,false,false,true,false,true],[],[true,true,true,true]⟩,
  122667139340924485848771258105357625623021649313941123423526928675084, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e58 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,false,false,true,true]⟩, ⟨[true,false,false,true,false,true],[],[false,true,true,false,true]⟩,
  14408554514418972231094128179853908635924544579435204023667016756072, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e59 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,false,true,true,true]⟩, ⟨[true,false,false,true,false,true],[],[true,false,false,true,true]⟩,
  151302098499878567948900783724214553174242296505093131358847057217726, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e60 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,true,false,true,true]⟩, ⟨[true,false,false,true,false,true],[],[true,true,false,false,true]⟩,
  1569722796871000641382578232644038320257802925014911230643565397770818, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def chunk2 : List PadEdge := [
  e41,e42,e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59,e60]

private theorem valid_chunk2 : chunk2.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk2 : chunk2.all (goodShape 6 0) = true := by decide

private def e61 : PadEdge :=
  ⟨⟨[false,false,false,false,true,true],[],[true,true,true,true,false]⟩, ⟨[true,false,false,true,false,true],[],[true,true,true,true]⟩,
  64552758224509755612468491664962599418456805443433739627376154194382, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e62 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[]⟩, ⟨[true,true,false,true,false,false],[],[]⟩,
  15636819568897112894398625056277700152532424455765158176069785896438670, [
  (.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),
  (.f1,2),(.t0,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e63 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false]⟩, ⟨[false,false,true,true,false,true],[],[]⟩,
  750069855532862519054971944243187844564571030108239566879074286562166, [
  (.fR,8),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e64 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,false]⟩, ⟨[false,false,false,true,false,false],[],[false]⟩,
  246639037996165023485379288900768217580559210927455243627558473817778, [
  (.fR,9)]⟩


private def e65 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,true]⟩, ⟨[false,false,true,true,false,true],[],[]⟩,
  66684297561815132963993974773034000067704095988953979761901734015708, [
  (.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,9),(.fR,8),(.fR,7),
  (.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e66 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,false,true]⟩, ⟨[true,false,false,true,true,false],[],[true,true,false]⟩,
  437073407758163650726661678997036413927459283421202664566395130834728, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e67 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,false,true]⟩, ⟨[true,false,false,true,true,false],[],[true,true]⟩,
  433953323780746314286075437787153212126051531872272863394095694035008, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10)]⟩


private def e68 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,false,false,true]⟩, ⟨[true,false,false,true,true,false],[],[true,false,true]⟩,
  263965172009981660152520452029678830425566522483331909695567708569700, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def e69 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,false,true,false]⟩, ⟨[true,false,false,true,true,false],[],[true,true,false]⟩,
  40190052460204025647072420824585840912080685789953916731069544514380, [
  (.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e70 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[true,true,false,false]⟩, ⟨[false,false,false,true,false,false],[],[true,true,false]⟩,
  43623729350668280378845170538861831222644203303730766314775540630926, [
  (.fR,11)]⟩


private def e71 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[true,true,true,false]⟩, ⟨[false,false,false,true,false,false],[],[true,true,true]⟩,
  339436014428116043913975776258800614952637169012363684293398886125608, [
  (.fR,11)]⟩


private def e72 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,false,true,false,true]⟩, ⟨[true,false,false,true,true,false],[],[true,true,false,false]⟩,
  128774528765989785029482717001706382872663529533094415424824468177724, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e73 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,false,true,true,true]⟩, ⟨[true,false,false,true,true,false],[],[true,true,false,true,true]⟩,
  31534448616906784150370255042075589900702351074328285078283420666296, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e74 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,false,true,true,true]⟩, ⟨[true,true,false,false,true,true],[],[true,false,false,true,true]⟩,
  608886118345885723038656161991548029637168001098577884446559854645036, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e75 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,true,false,true,true]⟩, ⟨[true,true,false,false,true,true],[],[true,true,false,true]⟩,
  558188496403775550184945401034278971166380465865161172287983980251106, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,12)]⟩


private def e76 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[false,true,true,true,true]⟩, ⟨[true,false,false,false,false,true],[],[true,true,false,false,true]⟩,
  340986468507708133356450380646231300517659939907998248923288385720814, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),
  (.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),
  (.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13)]⟩


private def e77 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[true,false,false,true,false]⟩, ⟨[false,false,false,true,false,false],[],[true,false,false,true]⟩,
  4979905854697817833309631675891561669391685798199103738561566602578, [
  (.fR,12)]⟩


private def e78 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[true,true,false,false,true]⟩, ⟨[false,false,true,false,false,true],[],[false,false,true,true,true]⟩,
  290926153041964218660791225437654941038177870662854156770642863170552, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13)]⟩


private def e79 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[true,true,true,false,false]⟩, ⟨[false,false,false,true,false,false],[],[true,true,true]⟩,
  122496626303100533497950015499254005688997218373297896971782307194218, [
  (.fR,12),(.fR,11)]⟩


private def e80 : PadEdge :=
  ⟨⟨[false,false,false,true,false,false],[],[true,true,true,true,true]⟩, ⟨[true,false,true,false,false,false],[],[true,true,false,true,true]⟩,
  137422731883552755506887360496354811842564038161517095970595856291156, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),
  (.t1,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),
  (.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,15),(.f2,14),(.t1,13),(.t2,12),(.t2,11),(.t2,10),(.t2,9),
  (.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,15),(.fR,14),(.tR,13),(.t2,12),
  (.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),
  (.t2,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,14),(.t2,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),
  (.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,15),(.t2,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),
  (.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,15),(.f2,14),(.f1,13),(.f0,12),
  (.t0,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,16),
  (.tR,15),(.f2,14),(.t1,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),
  (.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,16),(.fR,15),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),
  (.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13)]⟩


private def chunk3 : List PadEdge := [
  e61,e62,e63,e64,e65,e66,e67,e68,e69,e70,e71,e72,e73,e74,e75,e76,e77,e78,e79,e80]

private theorem valid_chunk3 : chunk3.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk3 : chunk3.all (goodShape 6 0) = true := by decide

private def e81 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[false,true]⟩, ⟨[true,false,true,false,false,false],[],[false,false]⟩,
  33151076438714948436013094883665507148933737761896774238707914765772, [
  (.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e82 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true]⟩, ⟨[false,false,true,true,true,false],[],[false,true,true]⟩,
  1119781112968901929705628405669507970338011057842678339130590390680202, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),
  (.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e83 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[false,true,false]⟩, ⟨[true,false,true,false,false,false],[],[false,false]⟩,
  34694058011246459561579860704127317548231203551176330021601326849940, [
  (.fR,10),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e84 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[false,true,true]⟩, ⟨[true,false,true,false,false,false],[],[false,false,true]⟩,
  4472481146235737810237157396118148631563351653763423367955068271000452, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e85 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,false,false]⟩, ⟨[false,false,false,true,false,true],[],[true,false]⟩,
  61270987070566912851186104436628987658410859942705588978458085211792, [
  (.fR,10)]⟩


private def e86 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,false,true,true]⟩, ⟨[true,false,true,false,false,false],[],[true,false,false,true]⟩,
  234172991028346518580526174938123002510789467845890633907918750237368, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e87 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,false,false]⟩, ⟨[false,false,false,true,false,true],[],[true,true,false]⟩,
  65724049220607493563368016466993648433874732033703672734809263317024, [
  (.fR,11)]⟩


private def e88 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,true,false]⟩, ⟨[false,false,false,true,false,true],[],[true,true,true]⟩,
  63085037357552966596104972987529742163715952694754940238224735036232, [
  (.fR,11)]⟩


private def e89 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,true,false]⟩, ⟨[true,false,true,false,false,false],[],[true,true,true]⟩,
  387361108443966373865628487707334537962104015098741298408285024196900, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e90 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,true,true]⟩, ⟨[true,false,true,false,false,false],[],[true,true,true,true]⟩,
  1437572904480420437102280860798442769681719189986277253278965411116014, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e91 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,false,false,true,true]⟩, ⟨[true,false,true,false,false,false],[],[false,true,true,false,true]⟩,
  45012340773177935060141739580266657145050843484066978170673803963132, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e92 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,false,true,true,false]⟩, ⟨[true,false,true,false,false,false],[],[true,false,false,true]⟩,
  148370278717079093692837864867942385964197599323537614034141330316002, [
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e93 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,false,true,true,true]⟩, ⟨[true,false,true,false,false,false],[],[true,false,false,true,true]⟩,
  7717695640763232952835794678585336914802772521109848285619296914036, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e94 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,false,false,true]⟩, ⟨[true,false,true,false,false,false],[],[true,false,true,true,false]⟩,
  35188494112526505260130896679903617567521106561452918174309356492732, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e95 : PadEdge :=
  ⟨⟨[false,false,false,true,false,true],[],[true,true,true,true,true]⟩, ⟨[true,false,true,false,false,false],[],[true,true,true,true,true]⟩,
  300820322023841215060186842619893913654689722903259759312844215940452, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e96 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true]⟩, ⟨[false,false,true,true,true,true],[],[true,false]⟩,
  7245863548408779885310534518039398436549379436268268807903638205510050, [
  (.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),
  (.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e97 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,false]⟩, ⟨[false,false,false,true,true,false],[],[true]⟩,
  6779079556835897263868849269708361730918293813211050987344783135519086, [
  (.fR,9)]⟩


private def e98 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true]⟩, ⟨[true,true,false,true,true,true],[],[true,false,false]⟩,
  857444534206614298614593728472298518909345883142833352579738375690130, [
  (.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e99 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,true,true]⟩, ⟨[false,false,true,true,true,true],[],[false,false,true]⟩,
  336662760311965845389141329281361666730481624139162754773505274948390, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),
  (.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,11)]⟩


private def e100 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,false]⟩, ⟨[false,false,true,true,true,true],[],[true,false,true]⟩,
  1653879801917506410443270381398313283162972100268047366536784233856300, [
  (.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),
  (.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def chunk4 : List PadEdge := [
  e81,e82,e83,e84,e85,e86,e87,e88,e89,e90,e91,e92,e93,e94,e95,e96,e97,e98,e99,e100]

private theorem valid_chunk4 : chunk4.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk4 : chunk4.all (goodShape 6 0) = true := by decide

private def e101 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,true]⟩, ⟨[false,false,true,true,true,true],[],[true,false,true,true]⟩,
  792270253244161531969308060698674063519132574133117344638973076460062, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e102 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,true]⟩, ⟨[true,true,false,true,true,true],[],[true,false,false,true]⟩,
  83171902747108721901506316487809220296583004618311520819810714024136, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e103 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,false,true,false]⟩, ⟨[false,false,false,true,true,false],[],[false,false,true]⟩,
  264470817448463774414924084950448285887568326392040051479926993835192, [
  (.fR,11)]⟩


private def e104 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,true,true,true]⟩, ⟨[false,false,true,true,true,true],[],[false,false,true,false,true]⟩,
  159513877254627554538363138986062398981231352165668108024733306323144, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e105 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,true,true,true]⟩, ⟨[false,true,true,false,false,true],[],[false,false,true]⟩,
  1118814861886570453521673000324799934283696124408257349896732920327840, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),(.f2,11),
  (.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,12),(.fR,11),
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e106 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,false,false]⟩, ⟨[false,false,false,true,true,false],[],[true,true,false]⟩,
  27489798802120677360966895677698694880475128563681498954139684530660, [
  (.fR,11)]⟩


private def e107 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,true,true]⟩, ⟨[false,false,true,true,true,true],[],[true,false,true,true,true]⟩,
  571379161398902346157062964338038758452963925896099798099663517155852, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e108 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[false,true,false,false,true]⟩, ⟨[true,false,true,false,false,true],[],[true,true,true,true,false]⟩,
  240101556603685420627241571471968449237359480866244852849831435020742, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e109 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,false,true,true]⟩, ⟨[false,false,true,true,true,true],[],[true,false,false,true,true]⟩,
  152580023032126488364606990268963980109807472310560040034789229564360, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.fR,13)]⟩


private def e110 : PadEdge :=
  ⟨⟨[false,false,false,true,true,false],[],[true,true,true,true,true]⟩, ⟨[true,true,true,true,true,true],[],[true,true,true,false,true]⟩,
  424526257101015441269216317759602230981324225316286623297375517986294, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,15),(.f2,14),(.f1,13),(.t0,12),(.f1,11),(.f0,10),(.t0,9),
  (.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,15),(.tR,14),(.t2,13),(.t2,12),
  (.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,15),
  (.t2,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,15),(.f2,14),(.t1,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),
  (.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,16),(.fR,15),(.fR,14),(.fR,13),(.tR,12),
  (.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e111 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[]⟩, ⟨[true,false,true,false,true,true],[],[]⟩,
  1585959602046202594227249030821399853853804150218012475527157265179212, [
  (.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e112 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[]⟩, ⟨[false,true,false,false,false,false],[],[true]⟩,
  1911608396743395744947887992327268178348890039616365405380780720519306, [
  (.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.t1,1),(.l2,0)]⟩


private def e113 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true]⟩, ⟨[true,false,true,false,true,true],[],[true]⟩,
  2416198293820641481707185806202816306671954674368299678217951717357202, [
  (.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e114 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true]⟩, ⟨[false,true,false,false,false,false],[],[true,true]⟩,
  2810040538976032963121121211428865295026605680084822844727311187820928, [
  (.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e115 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[false,true]⟩, ⟨[true,false,true,false,true,true],[],[false,false]⟩,
  56410237105758154431384995289755623603916074451930449625470325242926, [
  (.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e116 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,false]⟩, ⟨[false,false,false,true,true,true],[],[true]⟩,
  1690727256417110524076087324819768049371078719264726671924532886817240, [
  (.fR,9)]⟩


private def e117 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[false,false,true]⟩, ⟨[false,true,false,false,false,false],[],[false,false,true]⟩,
  870964563021608612297565296312334910133933444063605533220755064915380, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),
  (.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e118 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[false,false,true]⟩, ⟨[true,true,true,false,false,false],[],[true,true,false]⟩,
  2308312608035826896681906914390134987614735095468996521168993932127798, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),
  (.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e119 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,false,false]⟩, ⟨[false,false,false,true,true,true],[],[true,false]⟩,
  320200990009110816178704378563021761043437263989737601276128300770354, [
  (.fR,10)]⟩


private def e120 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,true,true]⟩, ⟨[true,false,true,false,true,true],[],[true,true,true]⟩,
  1481051207169927398635129185735893606568534667621370383540915705637520, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def chunk5 : List PadEdge := [
  e101,e102,e103,e104,e105,e106,e107,e108,e109,e110,e111,e112,e113,e114,e115,e116,e117,e118,e119,e120]

private theorem valid_chunk5 : chunk5.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk5 : chunk5.all (goodShape 6 0) = true := by decide

private def e121 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[false,false,true,false]⟩, ⟨[false,true,false,false,false,false],[],[false,false,true]⟩,
  390840767034207344889643129494045684406937242715355443508268285698882, [
  (.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e122 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[false,true,false,true]⟩, ⟨[true,false,true,false,true,true],[],[false,false,false,false]⟩,
  45602112225882259268860875498548732470187881561581282324319539904920, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e123 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,false,true,true]⟩, ⟨[true,false,true,false,true,true],[],[true,false,false,true]⟩,
  1185073386074009001449509166501923597384762071726046434528498809602932, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e124 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,true,false,true]⟩, ⟨[true,false,true,false,true,true],[],[true,true,false,false]⟩,
  1038375259791848448513732180914868681963627659354489501221599099006, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e125 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[false,false,true,true,true]⟩, ⟨[true,true,true,false,false,false],[],[true,false,true,true,true]⟩,
  6637369677456338893380471471373278260981472285783092398408312881822, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e126 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[false,true,false,true,true]⟩, ⟨[true,false,true,false,true,true],[],[false,false,false,false,true]⟩,
  193680229058375196310093993537453838099160824695736241747953878779708, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e127 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,false,false,true,false]⟩, ⟨[false,false,false,true,true,true],[],[true,false,false,true]⟩,
  54189664615981684347416899258015770224057335669647919763175547994532, [
  (.fR,12)]⟩


private def e128 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,false,false,true,true]⟩, ⟨[true,false,true,false,true,true],[],[false,true,true,false,true]⟩,
  56748933851447818446136386104528657247465682243079262007396227223572, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e129 : PadEdge :=
  ⟨⟨[false,false,false,true,true,true],[],[true,false,true,true,true]⟩, ⟨[true,false,true,false,true,true],[],[true,false,false,true,true]⟩,
  49922655510833942536395384927004917767397900450125606702353303798038, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e130 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false]⟩, ⟨[false,false,true,false,false,false],[],[]⟩,
  1643179660848149427159217642649571903069354173054585925186560408892168, [
  (.fR,8)]⟩


private def e131 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[true]⟩, ⟨[false,true,false,false,false,false],[],[]⟩,
  883508841435542182339869647529398700595009831718194876043659312135242, [
  (.tR,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.f2,5),
  (.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.fR,7),(.fR,6),(.tR,5),(.f2,4),(.f1,3),(.t0,2),
  (.f1,1),(.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0)]⟩


private def e132 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false]⟩, ⟨[false,false,true,false,false,false],[],[false]⟩,
  246639037996165023485379288900768217580559210927455243627558473817778, [
  (.fR,9)]⟩


private def e133 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,true]⟩, ⟨[true,false,true,true,false,false],[],[true,true,false]⟩,
  2103721525694924076139585155126182558918098273780947938947661815053492, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e134 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,true,true]⟩, ⟨[false,true,false,false,false,true],[],[true,false,true]⟩,
  492498317817065192935080273528277263663589246946474820969811872196098, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),
  (.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,11)]⟩


private def e135 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[true,false,true]⟩, ⟨[false,true,false,false,false,false],[],[]⟩,
  68937976316594149875846907432234521609478845780235213752473043788808, [
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),(.fR,9),
  (.tR,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.fR,7),(.fR,6),
  (.tR,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,5),
  (.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e136 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,true,false]⟩, ⟨[true,false,true,true,false,false],[],[true,true,false]⟩,
  111305409169883723853586758388308496398788930471411531642611288873320, [
  (.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e137 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,false,true,true,false]⟩, ⟨[false,false,true,false,false,false],[],[false,false,true,true]⟩,
  498579279675789561975382868003953940612019312534926854845439913945304, [
  (.fR,12)]⟩


private def e138 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,true,false,false,true]⟩, ⟨[true,false,true,true,false,false],[],[true,true,true,true,false]⟩,
  183139203835093851626329043405487308495816024754775853685380774849094, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e139 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[false,true,true,false,true]⟩, ⟨[false,true,false,false,false,true],[],[true,false,true]⟩,
  44081116805456173323629499742903175383363312256303003071779617172570, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,11)]⟩


private def e140 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[true,false,false,false,true]⟩, ⟨[false,true,false,false,false,true],[],[true,true,false,false,false]⟩,
  1309141231677752409878927024578885110735874140051794058219034834068198, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def chunk6 : List PadEdge := [
  e121,e122,e123,e124,e125,e126,e127,e128,e129,e130,e131,e132,e133,e134,e135,e136,e137,e138,e139,e140]

private theorem valid_chunk6 : chunk6.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk6 : chunk6.all (goodShape 6 0) = true := by decide

private def e141 : PadEdge :=
  ⟨⟨[false,false,true,false,false,false],[],[true,false,true,true,true]⟩, ⟨[true,true,true,false,true,false],[],[true,true,true,true,false]⟩,
  134885150152608240690952419459716826942436037786614647426121919283570, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e142 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[]⟩, ⟨[true,false,true,true,true,false],[],[]⟩,
  5184421074055585324379161884479752877136336729818107664475046410693270, [
  (.tR,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e143 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true]⟩, ⟨[true,false,true,true,true,false],[],[true]⟩,
  2351660720000868758477099459550544705995141860773757612809263399598674, [
  (.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e144 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,false]⟩, ⟨[true,false,true,true,true,false],[],[true]⟩,
  945731443793381898523877666184154729612042194876025171116581068547940, [
  (.fR,9),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e145 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,true,true]⟩, ⟨[true,true,true,true,false,false],[],[true,false,true,true]⟩,
  61796094473628496229360835533260686265530447887144255796450236316768, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),
  (.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e146 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,true,true,true]⟩, ⟨[true,false,true,true,true,false],[],[false,false,true,true]⟩,
  659555167980939621208672569486833336275874460869693732627500591507446, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e147 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,true,true,true]⟩, ⟨[false,true,false,false,true,false],[],[true,true,true,false,true]⟩,
  2173474145629814990736309597617640339805541273849799568697775337554, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e148 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,false,false,true]⟩, ⟨[true,false,true,true,true,false],[],[false,true,true,false]⟩,
  465715172492534334174870356293874608771570071787739768761870794577506, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e149 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,true,true,false]⟩, ⟨[false,false,true,false,false,true],[],[true,true,true]⟩,
  3491652496999597791721276560937729364478461238361411678443216988572480, [
  (.fR,11)]⟩


private def e150 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,true,false,false,true]⟩, ⟨[false,true,false,false,true,false],[],[true,false,true,true,true]⟩,
  134154775025227716272441057571886741981602566147653717845725410338414, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e151 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[false,true,true,true,true]⟩, ⟨[true,false,true,true,true,false],[],[false,false,true,true,true]⟩,
  2872059752842762662142169898319421234687662398494594577408347045826, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e152 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,true,false,true,false]⟩, ⟨[false,false,true,false,false,true],[],[true,true,false,true]⟩,
  2076750519583696897027464361829737363927255318708979002443198198012, [
  (.fR,12)]⟩


private def e153 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,true,false,true,true]⟩, ⟨[true,false,true,true,true,false],[],[true,true,false,false,true]⟩,
  26985712498309030031835087921356151639041146402047377766199146691140, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e154 : PadEdge :=
  ⟨⟨[false,false,true,false,false,true],[],[true,true,true,false,false]⟩, ⟨[false,false,true,false,false,true],[],[true,true,true]⟩,
  866543351068699276371998199729139866704381032145173374264248770691358, [
  (.fR,12),(.fR,11)]⟩


private def e155 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,true,true]⟩, ⟨[true,true,true,true,true,false],[],[false,false,false,true]⟩,
  29150108882731214372886992567179939769579085265199557769737079190084, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e156 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,true,true]⟩, ⟨[false,true,true,true,true,false],[],[true,true,false,true,false]⟩,
  270433025990810738938351168580000765402755045496022805903392732450912, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e157 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,false,false,true]⟩, ⟨[true,false,true,true,true,true],[],[true,false,true,false]⟩,
  47678862745465956165888339860378469834115136880290261326762738102932, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e158 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,false,true,true]⟩, ⟨[true,false,true,true,true,true],[],[true,true,false,true]⟩,
  270433025990810738938351168580000765402755045496022805903392732450912, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e159 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,false,true,true]⟩, ⟨[false,true,false,false,true,true],[],[true,true,true,false,false]⟩,
  118174139349688416951883027729598803598934789240780878127074928532362, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e160 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,true,true,false]⟩, ⟨[false,false,true,false,true,false],[],[false,true,true]⟩,
  212542106380042981788428553643517704975161124023061229659412403573336, [
  (.fR,11)]⟩


private def chunk7 : List PadEdge := [
  e141,e142,e143,e144,e145,e146,e147,e148,e149,e150,e151,e152,e153,e154,e155,e156,e157,e158,e159,e160]

private theorem valid_chunk7 : chunk7.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk7 : chunk7.all (goodShape 6 0) = true := by decide

private def e161 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,false,false,true]⟩, ⟨[false,true,true,true,true,false],[],[true,false]⟩,
  487559115158276131405585223616689649505570899728760944605198408144692, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),
  (.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.fR,9),
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e162 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[true,true,true,true]⟩, ⟨[true,false,true,false,true,false],[],[true,false,true]⟩,
  68937976316594149875846907432234521609478845780235213752473043788808, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),(.t2,11),
  (.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),
  (.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,13),(.f2,12),
  (.t1,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,14),
  (.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0)]⟩


private def e163 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,false,false,false,true]⟩, ⟨[true,false,true,true,true,true],[],[true,false,false,true,false]⟩,
  542831200443109793502877179474935309258136755150193908689953973458468, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e164 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,false,true,false,false]⟩, ⟨[false,false,true,false,true,false],[],[false,false,true,false]⟩,
  121183867440958477422180799518244356717036926097374207410831564062330, [
  (.fR,12)]⟩


private def e165 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,false,true,false,false]⟩, ⟨[false,false,true,false,true,false],[],[false,false,true]⟩,
  65504964291652424416005594969157405354386605716606370591015170919544, [
  (.fR,12),(.fR,11)]⟩


private def e166 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,false,true,false,true]⟩, ⟨[true,false,true,true,true,true],[],[true,true,false,false]⟩,
  41738048649081407037445514002874772591814470213208642905887499838194, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e167 : PadEdge :=
  ⟨⟨[false,false,true,false,true,false],[],[false,true,true,true,true]⟩, ⟨[false,false,false,true,true,false],[],[true,true,true,false,true]⟩,
  150295617680505823660737512228843335297150797837537506068623720407076, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),
  (.t2,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),
  (.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,14),(.fR,13)]⟩


private def e168 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false]⟩, ⟨[false,false,true,false,true,true],[],[]⟩,
  925399646210601572490192697666905345693830693473029919998085696938270, [
  (.fR,8)]⟩


private def e169 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,false]⟩, ⟨[false,false,true,false,true,true],[],[]⟩,
  1052326020237898067119038786233148196617293503672975119667422043354218, [
  (.fR,9),(.fR,8)]⟩


private def e170 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true]⟩, ⟨[true,true,false,false,false,true],[],[true,true]⟩,
  887879145280806031975298425356452221338536990914570476383047562017686, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e171 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,true,true]⟩, ⟨[true,true,false,false,false,true],[],[false,false,true]⟩,
  800035260869386847650236385126182333071071329487691298168259598302794, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e172 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,false,false]⟩, ⟨[false,false,true,false,true,true],[],[true]⟩,
  45602112225882259268860875498548732470187881561581282324319539904920, [
  (.fR,10),(.fR,9)]⟩


private def e173 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,true]⟩, ⟨[true,true,false,false,false,true],[],[true,true,true]⟩,
  1823945702715978046940622730209739842600563893803840370655928075348888, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e174 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,true,false,false]⟩, ⟨[false,false,true,false,true,true],[],[false,true,false]⟩,
  34694058011246459561579860704127317548231203551176330021601326849940, [
  (.fR,11)]⟩


private def e175 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,true,true,true]⟩, ⟨[true,true,false,false,false,true],[],[false,false,true,true]⟩,
  298455844093460512922898526306405307175546023765762257769512235066574, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e176 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,false,false,true]⟩, ⟨[true,true,false,false,false,true],[],[false,true,true]⟩,
  810667218994458418945386876699123131054402080540579106684706102853764, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11)]⟩


private def e177 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,false,true,true]⟩, ⟨[true,true,false,false,false,true],[],[true,false,false,true]⟩,
  505483504777437905706168840299094296337845083081350719473082827704756, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e178 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,false,true]⟩, ⟨[true,true,false,false,false,true],[],[true,true,false,false]⟩,
  2012159013755462706021750631744050135334071463024934339915896884393192, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e179 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,true,false]⟩, ⟨[true,true,false,false,false,true],[],[true,true,true]⟩,
  2036809618641260059653318123886220643851174285718872228732285568437016, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e180 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,true,true]⟩, ⟨[true,true,false,false,false,true],[],[true,true,true,true]⟩,
  540744712983966250351667965305048048271358085445366699940464787758536, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def chunk8 : List PadEdge := [
  e161,e162,e163,e164,e165,e166,e167,e168,e169,e170,e171,e172,e173,e174,e175,e176,e177,e178,e179,e180]

private theorem valid_chunk8 : chunk8.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk8 : chunk8.all (goodShape 6 0) = true := by decide

private def e181 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,false,false,false,true]⟩, ⟨[false,true,false,true,false,false],[],[true,true,true,true,false]⟩,
  215783348500646164285640902931012532183057169022921877355271274066636, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e182 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,false,true,false,true]⟩, ⟨[true,true,true,true,true,true],[],[false,true,false]⟩,
  34694058011246459561579860704127317548231203551176330021601326849940, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e183 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,false,true,false,true]⟩, ⟨[true,true,true,true,true,true],[],[false,true]⟩,
  822589984492408101872980204891955005057122761672375151285891491672376, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10)]⟩


private def e184 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,true,true,false,true]⟩, ⟨[true,true,false,false,false,true],[],[false,false,true,false]⟩,
  96501144023884602673047583416826287692613284721966136209316553984196, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12)]⟩


private def e185 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[false,true,true,true,true]⟩, ⟨[true,true,false,false,false,true],[],[false,false,true,true,true]⟩,
  28482513099538469220934114153107980054546360611336592149966861991778, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e186 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,false,false,true,false]⟩, ⟨[false,false,true,false,true,true],[],[true,false,false,true]⟩,
  2367230567989734917265226156845902173485897664605836944766581716283458, [
  (.fR,12)]⟩


private def e187 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,false,false,true,false]⟩, ⟨[true,true,false,false,false,true],[],[false,true,true,false]⟩,
  1451592789400589780226797306474246185014107275538886527496227183066760, [
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e188 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,false,false,true,true]⟩, ⟨[true,true,false,false,false,true],[],[false,true,true,false,true]⟩,
  8099527276344361046608521566171015900474902193288563807195574681052, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e189 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,true,false,false]⟩, ⟨[false,false,true,false,true,true],[],[true,true,true,false]⟩,
  108127640500812019830321956233989459142995041182756838806889112948168, [
  (.fR,12)]⟩


private def e190 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,true,false,true]⟩, ⟨[true,true,false,false,false,true],[],[true,true,true,false]⟩,
  1548485374769694225291691107765536241533506181774559690022535715258, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12)]⟩


private def e191 : PadEdge :=
  ⟨⟨[false,false,true,false,true,true],[],[true,true,true,true,true]⟩, ⟨[true,true,false,false,false,true],[],[true,true,true,true,true]⟩,
  462683794322303004012773380397174319601020844869311912880649382550462, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e192 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,true]⟩, ⟨[false,true,false,true,true,false],[],[false,false,true]⟩,
  464211253535357651110796805426987509934391502967516545134120870235490, [
  (.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),
  (.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e193 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,true,true]⟩, ⟨[false,true,false,true,true,false],[],[false,false,true,true]⟩,
  183248188154803283321517792719398675262593885316316428013913246931052, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e194 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[false,false,true,false]⟩, ⟨[false,false,true,true,false,false],[],[false,false,true]⟩,
  1455400609097743256975283829084385082603573833916443002764185065496376, [
  (.fR,11)]⟩


private def e195 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[false,true,true,true]⟩, ⟨[false,false,false,false,false,false],[],[true,false,false,false,false]⟩,
  36539609809732236002134861119018126989488287986461043485323361118670, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),(.f2,11),
  (.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,13)]⟩


private def e196 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,false,true,true]⟩, ⟨[false,false,false,false,false,false],[],[true,false,true,true,true]⟩,
  898739766126261919673755810695023333084246195464353317263998363102906, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e197 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[false,true,true,false,true]⟩, ⟨[false,false,false,false,false,false],[],[true,false,false]⟩,
  87533933296949701482695231605612426913669212248790093110639473578812, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,11),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,11)]⟩


private def e198 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,false,true,true,true]⟩, ⟨[false,false,false,false,false,false],[],[true,false,true,true,true]⟩,
  122510111892240156476804811236839986561982906173395328366093129392604, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13)]⟩


private def e199 : PadEdge :=
  ⟨⟨[false,false,true,true,false,false],[],[true,true,false,true,true]⟩, ⟨[true,false,true,true,false,true],[],[false,true,false]⟩,
  888967406489537887235066289002092299398390468524094581105512137625876, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,13),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),
  (.f0,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0)]⟩


private def e200 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[]⟩, ⟨[true,true,false,true,false,false],[],[]⟩,
  3946872818735372938125324786096091143125063677153219577467245358474530, [
  (.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def chunk9 : List PadEdge := [
  e181,e182,e183,e184,e185,e186,e187,e188,e189,e190,e191,e192,e193,e194,e195,e196,e197,e198,e199,e200]

private theorem valid_chunk9 : chunk9.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk9 : chunk9.all (goodShape 6 0) = true := by decide

private def e201 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true]⟩, ⟨[true,true,false,true,false,false],[],[true]⟩,
  1129858146988243831895596038706754278460983760023481895654413411826072, [
  (.tR,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e202 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,true]⟩, ⟨[true,true,false,true,false,false],[],[false,false]⟩,
  1238962747001307119981093694176012230480385434406393480669417185965180, [
  (.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e203 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true]⟩, ⟨[false,true,false,true,true,true],[],[false,true,true]⟩,
  2047506742924102980941748888042361972784264362941622571212658913791034, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),
  (.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e204 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,false,true]⟩, ⟨[false,false,false,false,false,true],[],[false,false,false,false]⟩,
  38402261363094494090831312126317167532328545298238631856043847074090, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),
  (.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),
  (.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e205 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,true,true]⟩, ⟨[true,true,false,true,false,false],[],[false,false,true]⟩,
  454263075610477780171174195919994539505534020694025625630203214055582, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e206 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,true,true]⟩, ⟨[false,false,false,false,false,true],[],[false,false,true,true]⟩,
  197148877124866102987075822026214199326309891057156187778462328533240, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),
  (.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),
  (.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e207 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,true]⟩, ⟨[true,true,false,true,false,false],[],[true,true,true]⟩,
  299260524599143413765796778741604393913097604058585815466561601049840, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e208 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,true]⟩, ⟨[false,true,false,true,true,true],[],[false,true,true,true]⟩,
  795065418461294559547218416759311651317309529096650353747741731460562, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e209 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,false,false,true]⟩, ⟨[false,false,false,false,false,true],[],[false,false]⟩,
  197757555401780962193630764876101830526915333987950944811779311553920, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),
  (.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,11),(.fR,10),
  (.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e210 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,false,true,false]⟩, ⟨[false,false,false,false,false,true],[],[false,false,false,false]⟩,
  71553198997446939626675561076010865953641327992524657440690962112696, [
  (.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10),
  (.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),
  (.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e211 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,false,true,true]⟩, ⟨[false,false,false,false,false,true],[],[false,false,false]⟩,
  160322689661501925177629177346962644796649883024474731230388506119224, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),
  (.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12),(.fR,11),
  (.tR,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,11)]⟩


private def e212 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,true,true,true]⟩, ⟨[true,true,false,true,false,false],[],[false,false,true,true]⟩,
  482941034002560373637264463853072425175135063576336859116213401499194, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e213 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,true,true]⟩, ⟨[true,true,false,true,false,false],[],[true,true,true,true]⟩,
  513022157832315026120802889944981208093679242312665347960779781119854, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e214 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,false,false,false,true]⟩, ⟨[false,false,true,false,false,true],[],[false,false,true,true,true]⟩,
  525362387398257291240229793664206855217040747427847938649260428027374, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13)]⟩


private def e215 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,false,true,false,true]⟩, ⟨[false,false,false,false,false,true],[],[false,false,false,false]⟩,
  30739348488637769508880421984356016108567822632573692599908838145420, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e216 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,false,true,true,true]⟩, ⟨[true,false,true,false,false,false],[],[true,true,false,true,true]⟩,
  354530676265448057758349393718104077403140397890213765189661940346668, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),
  (.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.t2,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),
  (.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,14),(.t2,13),(.t2,12),(.f2,11),
  (.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,15),(.t2,14),
  (.f2,13),(.t1,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,15),(.f2,14),(.f1,13),(.f0,12),(.t0,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),
  (.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,16),(.tR,15),(.f2,14),(.t1,13),(.f2,12),(.f1,11),(.f0,10),
  (.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,16),(.fR,15),(.fR,14),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e217 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,true,false,false,true]⟩, ⟨[false,false,true,false,false,true],[],[false,true,true,true]⟩,
  635933268948102840898231643467992701936497909274103571030505814872700, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),
  (.t0,1),(.l1,0),(.fR,14),(.fR,13),(.fR,12)]⟩


private def e218 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,true,false,true,true]⟩, ⟨[true,true,false,true,false,false],[],[false,false,false,false,true]⟩,
  113433572565284582900338326836496524040978467414857291146728481374496, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e219 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,true,true,true,true]⟩, ⟨[true,true,false,true,false,false],[],[false,false,true,true,true]⟩,
  144596328415718303535232887920035502930315907169914764610298628462130, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e220 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[false,true,true,true,true]⟩, ⟨[true,false,true,true,true,false],[],[false,true,true,false,true]⟩,
  79695547102176408796591529268271961148749574182412927169550651745702, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),
  (.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),
  (.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13)]⟩


private def chunk10 : List PadEdge := [
  e201,e202,e203,e204,e205,e206,e207,e208,e209,e210,e211,e212,e213,e214,e215,e216,e217,e218,e219,e220]

private theorem valid_chunk10 : chunk10.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk10 : chunk10.all (goodShape 6 0) = true := by decide

private def e221 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,false,false,true,true]⟩, ⟨[true,true,false,true,false,false],[],[false,true,true,false,true]⟩,
  15479351494604298843090037424992713609876439997321897333386612646130, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e222 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,false,true,true,true]⟩, ⟨[true,true,false,true,false,false],[],[true,false,false,true,true]⟩,
  1169084606872721644460977267350065146978881301650122550675395982416028, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e223 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,false,true,true]⟩, ⟨[true,true,false,true,false,false],[],[true,true,false,false,true]⟩,
  133519095883427432708147185478917962827777495118166592747130271962750, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e224 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,true,false,true]⟩, ⟨[true,true,false,true,false,false],[],[true,true,true,false,false]⟩,
  108127640500812019830321956233989459142995041182756838806889112948168, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e225 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,true,true,false]⟩, ⟨[true,true,false,true,false,false],[],[true,true,true,true]⟩,
  69326534011505040792129204498344972665687961202235776808940857968822, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e226 : PadEdge :=
  ⟨⟨[false,false,true,true,false,true],[],[true,true,true,true,true]⟩, ⟨[true,true,false,true,false,false],[],[true,true,true,true,true]⟩,
  66972431234825220711646458073363795426297687248721529680345500820170, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e227 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[true]⟩, ⟨[false,true,true,false,false,false],[],[true,false]⟩,
  4810203553013507637559492913168587939956113837068189652258333180988798, [
  (.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),
  (.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e228 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[true,false]⟩, ⟨[false,false,true,true,true,false],[],[true]⟩,
  869069355730410563037039751360243873662194024623952637403914652966782, [
  (.fR,9)]⟩


private def e229 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[true,false,true]⟩, ⟨[false,true,true,false,false,false],[],[true,false]⟩,
  34468988158297074937923453716117260804739422890117606876236521894404, [
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10),(.fR,9),
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e230 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[true,true,true]⟩, ⟨[false,true,true,false,false,false],[],[true,false,true,true]⟩,
  164761160847339471081184736172626595174046580044091152394141033823618, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e231 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,false,true,false]⟩, ⟨[false,false,true,true,true,false],[],[false,false,true]⟩,
  223048660627534689127334740288905203264510944253890105814371795500396, [
  (.fR,11)]⟩


private def e232 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,false,true,true,true]⟩, ⟨[true,true,false,true,false,true],[],[true,true,false,true,true]⟩,
  100589818231869055490941760194280363187956350024491472642171097622768, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e233 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[true,true,false,false,true]⟩, ⟨[false,false,false,false,true,false],[],[false,false,true,false,true]⟩,
  319288067158886561901593372498370995354525140542438334371422537756820, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13)]⟩


private def e234 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[true,true,false,true,true]⟩, ⟨[true,false,false,false,true,true],[],[true,true,false,true,false]⟩,
  72151903412580806188325798397475394785082959526766754770136824260592, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,13)]⟩


private def e235 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,false]⟩, ⟨[false,false,true,true,true,true],[],[true]⟩,
  4986590656837479421786151586431225185936828002505311717469609161462474, [
  (.fR,9)]⟩


private def e236 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,false]⟩, ⟨[true,true,false,true,true,true],[],[true]⟩,
  680814218302373275436132949960501045012462314553499617901879589164164, [
  (.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e237 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,true]⟩, ⟨[true,true,false,true,true,true],[],[true,true]⟩,
  1700084383445130289229687352667580969962138831550946149776892925633084, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e238 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,true]⟩, ⟨[false,true,true,false,false,true],[],[true,true,true]⟩,
  2515863315531141569936359421131096608334748965234818334685582829403128, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),
  (.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e239 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,false,true]⟩, ⟨[false,true,true,false,false,true],[],[false,false,true]⟩,
  117054570971173797616206366658206421419751816939294368315401209177116, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),
  (.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e240 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,true,true]⟩, ⟨[true,true,false,true,true,true],[],[false,false,true]⟩,
  1098315451653214018548011626357266207218972499356781479403447070443228, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def chunk11 : List PadEdge := [
  e221,e222,e223,e224,e225,e226,e227,e228,e229,e230,e231,e232,e233,e234,e235,e236,e237,e238,e239,e240]

private theorem valid_chunk11 : chunk11.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk11 : chunk11.all (goodShape 6 0) = true := by decide

private def e241 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,true,true]⟩, ⟨[false,true,true,false,false,true],[],[false,true,true,false]⟩,
  1242128440850452508558433986413430302712035097614903226255955611099538, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),
  (.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e242 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,false,true]⟩, ⟨[true,true,false,true,true,true],[],[true,false]⟩,
  1591659297820971393493234120532214394439927001813427841582256700649524, [
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10)]⟩


private def e243 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,true,true]⟩, ⟨[false,true,true,false,false,true],[],[true,true,true,true]⟩,
  11846458184447229665904547683067031503076870733301201635471964047120, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),
  (.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e244 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,true,true,false]⟩, ⟨[false,false,true,true,true,true],[],[false,true,true]⟩,
  1085853623676922425654216586202326770375289862967598019664316385268822, [
  (.fR,11)]⟩


private def e245 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,true,true,true]⟩, ⟨[true,true,false,true,true,true],[],[false,false,true,true]⟩,
  322446270076927345901260591800394489583585040608474662520245692495726, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e246 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,false,false,true]⟩, ⟨[true,true,false,true,true,true],[],[false,true,true,false]⟩,
  751363974841462492571778441285152112063561114905195662535128322007528, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e247 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,true,false,false]⟩, ⟨[false,false,true,true,true,true],[],[true,true,false]⟩,
  152124202480149029428172433189645120930297033209997571456693902885150, [
  (.fR,11)]⟩


private def e248 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,false,false,false,true]⟩, ⟨[true,false,false,true,false,false],[],[false,true,false,true,true]⟩,
  495336485528911791102827250628074017974853340663013528636462739690382, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e249 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,true,false,true,true]⟩, ⟨[true,true,false,true,true,true],[],[false,false,false,false,true]⟩,
  288833713095321541990598220818166556909124373174937232712158549177790, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e250 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,true,true,true,false]⟩, ⟨[true,true,false,true,true,true],[],[false,false,true,true]⟩,
  105150394063742933014884994797350293850436716211392517238567399566192, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e251 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,true,true,true,true]⟩, ⟨[true,true,false,true,true,true],[],[false,false,true,true,true]⟩,
  6637369677456338893380471471373278260981472285783092398408312881822, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e252 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,false,false,true,true]⟩, ⟨[true,true,false,true,true,true],[],[false,true,true,false,true]⟩,
  186641495412775003964139610883390505281656803091185033882179642949252, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e253 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,true,false,true,true]⟩, ⟨[true,true,false,true,true,true],[],[true,true,false,false,true]⟩,
  117638836084641320556278709492266128734571781963673890657658467263410, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e254 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,true,true,true,true]⟩, ⟨[true,true,false,true,true,true],[],[true,true,true,true,true]⟩,
  21827270346535418180721151125358915768668260982209233101303484366656, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e255 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true,false,false]⟩, ⟨[false,false,false,false,false,false],[],[true,false]⟩,
  124073543106681937484830092724630553903157500235251136595962834697482, [
  (.fR,10)]⟩


private def e256 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true]⟩, ⟨[false,false,true,true,false,true],[],[]⟩,
  5472672374512845956452696070842055040719240477732468767767623773524522, [
  (.tR,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,9),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),
  (.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6),(.t2,5),
  (.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e257 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true]⟩, ⟨[false,false,false,true,false,false],[],[]⟩,
  882498383595138179878149392592287442193756219977428881848620777706738, [
  (.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,9),(.fR,8),(.fR,7),
  (.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),
  (.f2,1),(.l1,0)]⟩


private def e258 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,true]⟩, ⟨[true,false,false,true,true,false],[],[false,false]⟩,
  2291068047411952889694856689764745202425839676316865873181285522816382, [
  (.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),
  (.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),
  (.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10)]⟩


private def e259 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true,false]⟩, ⟨[false,false,false,true,false,false],[],[]⟩,
  69388116022492919123159721408254635096462407102352660043202653699880, [
  (.fR,10),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,9),(.fR,8),
  (.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),
  (.t2,2),(.f2,1),(.l1,0)]⟩


private def e260 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true,true]⟩, ⟨[false,true,true,false,true,false],[],[true,false,true]⟩,
  179062413011544507615427915146721936910130861776203723179128120054052, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),
  (.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,11)]⟩


private def chunk12 : List PadEdge := [
  e241,e242,e243,e244,e245,e246,e247,e248,e249,e250,e251,e252,e253,e254,e255,e256,e257,e258,e259,e260]

private theorem valid_chunk12 : chunk12.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk12 : chunk12.all (goodShape 6 0) = true := by decide

def chunks1 : List (List PadEdge) := [
  chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12]

theorem valid1 : chunks1.flatten.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by
  simp only [
    chunks1,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,valid_chunk0,
    valid_chunk1,valid_chunk2,valid_chunk3,valid_chunk4,valid_chunk5,valid_chunk6,valid_chunk7,valid_chunk8,
    valid_chunk9,valid_chunk10,valid_chunk11,valid_chunk12]

theorem shape1 : chunks1.flatten.all (goodShape 6 0) = true := by
  simp only [
    chunks1,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,shape_chunk0,
    shape_chunk1,shape_chunk2,shape_chunk3,shape_chunk4,shape_chunk5,shape_chunk6,shape_chunk7,shape_chunk8,
    shape_chunk9,shape_chunk10,shape_chunk11,shape_chunk12]

end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes
