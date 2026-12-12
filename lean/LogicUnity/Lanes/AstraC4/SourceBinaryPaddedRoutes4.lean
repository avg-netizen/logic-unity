import LogicUnity.Lanes.AstraC4.PaddedBitModel

/-! Group 4 of the fixed binary-zero pad certificate. -/

namespace LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def e721 : PadEdge :=
  ⟨⟨[true,true,false,false,false,true],[],[false,false,false,true,false]⟩, ⟨[true,true,false,false,false,true],[],[false,false,false,true]⟩,
  4743504942510740293331961871079900286844099389324323052103040, [
  (.fR,12)]⟩


private def e722 : PadEdge :=
  ⟨⟨[true,true,false,false,false,true],[],[false,true,false,false,true]⟩, ⟨[true,false,true,false,true,true],[],[true,true,false,true,true]⟩,
  5014101407229827200391291253310659550966363297804118495615928, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),
  (.l2,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),
  (.f2,1),(.l1,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),
  (.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e723 : PadEdge :=
  ⟨⟨[true,true,false,false,false,true],[],[true,true,true,true,false]⟩, ⟨[true,true,false,false,false,true],[],[true,true,true,true]⟩,
  9589675529222610701369078870034175855962404051464091204472160, [
  (.fR,12)]⟩


private def e724 : PadEdge :=
  ⟨⟨[true,true,false,false,false,true],[],[true,true,true,true,true]⟩, ⟨[false,true,true,true,false,false],[],[false,true,false,true,true]⟩,
  10368694873747741886714278088649075305296337192099098565820856, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),
  (.t2,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),
  (.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,15),(.f2,14),(.t1,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),
  (.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,15),(.fR,14),(.fR,13),(.tR,12),
  (.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),
  (.t2,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),
  (.l2,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,15),(.tR,14),(.t2,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),
  (.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),(.t2,13),(.t2,12),(.f2,11),
  (.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,15),(.t2,14),
  (.f2,13),(.t1,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,15),(.f2,14),(.f1,13),(.f0,12),(.f0,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),
  (.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,16),(.tR,15),(.f2,14),(.f1,13),(.t0,12),(.t1,11),(.f2,10),
  (.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,16),(.tR,15),(.t2,14),
  (.f2,13),(.f1,12),(.t0,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,15),(.f2,14),(.t1,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),
  (.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,16),(.fR,15),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),
  (.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),
  (.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,14),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),
  (.l2,0),(.fR,13)]⟩


private def e725 : PadEdge :=
  ⟨⟨[true,true,false,false,true,false],[],[true]⟩, ⟨[true,false,true,true,false,true],[],[]⟩,
  71718977038049455876495310132332713411505161429938257122967896, [
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),
  (.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,10),(.fR,9),(.fR,8),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e726 : PadEdge :=
  ⟨⟨[true,true,false,false,true,false],[],[true,false]⟩, ⟨[true,true,false,false,true,false],[],[true]⟩,
  5328212423949394875923570467138927367844156960072741690207424, [
  (.fR,9)]⟩


private def e727 : PadEdge :=
  ⟨⟨[true,true,false,false,true,false],[],[false,true,true]⟩, ⟨[false,false,false,false,false,false],[],[true,false,false,false,false]⟩,
  20795525273761589428832454535886454122751008031539551504792672, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),
  (.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e728 : PadEdge :=
  ⟨⟨[true,true,false,false,true,false],[],[false,true,true,true]⟩, ⟨[false,false,true,false,false,false],[],[true,false,false,true,true]⟩,
  24284652684606719322268436187331778774362573965539987489886768, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,13),
  (.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),
  (.l1,0),(.fR,13)]⟩


private def e729 : PadEdge :=
  ⟨⟨[true,true,false,false,true,false],[],[true,false,false,true]⟩, ⟨[false,false,false,false,false,false],[],[true,false,false,true,true]⟩,
  28401185940689518206266075579156249536886821345508302000538232, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12),
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e730 : PadEdge :=
  ⟨⟨[true,true,false,false,true,false],[],[true,true,true,false]⟩, ⟨[true,true,false,false,true,false],[],[true,true,true]⟩,
  12780895946252356173490598783536919518543034888420822425303456, [
  (.fR,11)]⟩


private def e731 : PadEdge :=
  ⟨⟨[true,true,false,false,true,false],[],[false,false,false,false,true]⟩, ⟨[false,false,false,false,false,false],[],[false,true,false,false,true]⟩,
  5034311878427980733920357417552067587370089406523348337394320, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,13)]⟩


private def e732 : PadEdge :=
  ⟨⟨[true,true,false,false,true,false],[],[false,false,false,false,true]⟩, ⟨[true,false,false,false,false,false],[],[false,true,true,true,false]⟩,
  15666742800228210448218351840693065700723937875134562843686872, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),
  (.f0,1),(.l0,0)]⟩


private def e733 : PadEdge :=
  ⟨⟨[true,true,false,false,true,false],[],[false,true,true,true,false]⟩, ⟨[true,true,false,false,true,false],[],[false,true,true,true]⟩,
  9654488990346121306032554382429351586046533072970365556494944, [
  (.fR,12)]⟩


private def e734 : PadEdge :=
  ⟨⟨[true,true,false,false,true,false],[],[true,false,false,true,false]⟩, ⟨[false,false,false,false,false,false],[],[true,false,false,true,true]⟩,
  307816244622048081075390271432268185032688872908056293908336, [
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e735 : PadEdge :=
  ⟨⟨[true,true,false,false,true,false],[],[true,true,true,true,false]⟩, ⟨[true,true,false,false,true,false],[],[true,true,true,true]⟩,
  6978761215885319519406058822442107855896572210154633123653296, [
  (.fR,12)]⟩


private def e736 : PadEdge :=
  ⟨⟨[true,true,false,false,true,false],[],[true,true,true,true,true]⟩, ⟨[false,false,true,false,false,true],[],[true,true,true,true]⟩,
  950455083798144455655752499511763369558085609850222329658128, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.t2,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,15),(.f2,14),(.f1,13),(.t0,12),(.f1,11),
  (.t0,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,15),(.tR,14),
  (.t2,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),
  (.l2,0),(.tR,15),(.t2,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),
  (.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,15),(.t2,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.f0,9),
  (.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,16),(.f2,15),(.f1,14),(.f0,13),
  (.t0,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,17),(.tR,16),(.f2,15),(.t1,14),(.t2,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,16),(.fR,15),(.tR,14),(.t2,13),(.f2,12),(.t1,11),
  (.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,15),(.f2,14),
  (.f1,13),(.f0,12),(.f0,11),(.f0,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,15),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),
  (.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,15),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),(.f1,9),
  (.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,15),(.fR,14),(.tR,13),(.f2,12),
  (.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e737 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[]⟩, ⟨[false,false,false,false,false,true],[],[false]⟩,
  188842470557961463409963085331973361904893095821177815350632, [
  (.fR,7),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0)]⟩


private def e738 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[]⟩, ⟨[false,false,false,false,false,true],[],[]⟩,
  6451673605669932178939114495797503308655309333218495893969312, [
  (.fR,7),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.fR,8)]⟩


private def e739 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true]⟩, ⟨[false,false,false,false,false,true],[],[]⟩,
  39638995640823405152227230513689675274475702831758990818631928, [
  (.tR,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.f2,6),
  (.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,8)]⟩


private def e740 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,false]⟩, ⟨[true,true,false,false,true,true],[],[true]⟩,
  5593062698282576938255210289268083288082538926687559764892920, [
  (.fR,9)]⟩


private def chunk0 : List PadEdge := [
  e721,e722,e723,e724,e725,e726,e727,e728,e729,e730,e731,e732,e733,e734,e735,e736,e737,e738,e739,e740]

private theorem valid_chunk0 : chunk0.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk0 : chunk0.all (goodShape 6 0) = true := by decide

private def e741 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true]⟩, ⟨[true,false,false,false,false,true],[],[true,true,true]⟩,
  38956289456848017571807212004032546646995439731195923491349240, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),
  (.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),
  (.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e742 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true]⟩, ⟨[false,false,true,false,false,true],[],[false,false,true,true]⟩,
  18543374574790835928529350146549554707815570299332429175154280, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),
  (.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),
  (.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),
  (.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e743 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[false,false,true]⟩, ⟨[false,true,false,true,true,false],[],[true,false,true]⟩,
  15505321338201819337114891943984973249349350855554777878969864, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,11)]⟩


private def e744 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,false,false]⟩, ⟨[true,true,false,false,true,true],[],[true]⟩,
  25807851237128822236804241501394618755440902345509146161675472, [
  (.fR,10),(.fR,9)]⟩


private def e745 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true,false]⟩, ⟨[true,false,false,false,false,true],[],[true,true,true]⟩,
  7332240958006410057894082031558592254932300093204055880265200, [
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),
  (.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),
  (.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e746 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true,true]⟩, ⟨[true,false,false,false,false,true],[],[true,true,true,false]⟩,
  31432752416911555104406905784658497200970696593499906609358896, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),
  (.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.f2,11),(.t1,10),
  (.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12)]⟩


private def e747 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[false,false,false,true]⟩, ⟨[false,true,false,true,true,false],[],[true,false,false,true,false]⟩,
  153908122311024040537695135716134092516344436454028146954168, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e748 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[false,false,false,true]⟩, ⟨[false,true,false,true,true,false],[],[true,false,false,true]⟩,
  13323414494906746889776669448431256911856734748241498962526304, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12)]⟩


private def e749 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,false,true,true]⟩, ⟨[true,false,false,false,false,true],[],[true,false,true,true,false]⟩,
  435927614602631011266463635245968443770009351404905565678848, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,13),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e750 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,false,true,true]⟩, ⟨[true,false,false,false,false,true],[],[true,false,true,true]⟩,
  10215133411723140344332893499078302439577694345723155735144728, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,13),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e751 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true,false,false]⟩, ⟨[true,true,false,false,true,true],[],[true,true,false]⟩,
  1183228657403064749831949522854774472642560825293197104223840, [
  (.fR,11)]⟩


private def e752 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true,true,true]⟩, ⟨[true,true,true,false,true,true],[],[true,false,true,true]⟩,
  6136416331047778185378243781797419029275995871691723622628848, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,13),
  (.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),
  (.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,13),(.fR,12)]⟩


private def e753 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[false,false,true,true,false]⟩, ⟨[true,true,false,false,true,true],[],[false,false,true,true]⟩,
  445557384231404923693675281177596106046750187008076659492504, [
  (.fR,12)]⟩


private def e754 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[false,false,true,true,true]⟩, ⟨[true,false,true,true,false,true],[],[true,false,false,true]⟩,
  19210997380697150190046001196230601373490589258344717638758416, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12)]⟩


private def e755 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,false,false,false,true]⟩, ⟨[true,false,false,false,false,true],[],[true,false,false,true]⟩,
  25516279094750653304887821845258631983803631139653941049110496, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),
  (.f0,1),(.l0,0)]⟩


private def e756 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true,false,false,false]⟩, ⟨[true,true,false,false,true,true],[],[true,true,false]⟩,
  4954491225076100890405413312325424136558470627814557164348544, [
  (.fR,12),(.fR,11)]⟩


private def e757 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true,true,false,true]⟩, ⟨[true,false,false,false,false,true],[],[true,true,true,false,false]⟩,
  11501533089358875868084790943993058516978086400824744656648016, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0)]⟩


private def e758 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true,true,true,true]⟩, ⟨[true,true,true,false,true,true],[],[true,false,true,true,false]⟩,
  435927614602631011266463635245968443770009351404905565678848, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.t2,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),(.f2,7),
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,15),(.f2,14),(.t1,13),(.t2,12),(.f2,11),
  (.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,15),(.fR,14),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),
  (.l2,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),
  (.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,13)]⟩


private def e759 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false]⟩, ⟨[true,true,false,true,false,false],[],[]⟩,
  4813040850246343076043642107885162569864352863283104139961184, [
  (.fR,8)]⟩


private def e760 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false,true]⟩, ⟨[false,true,false,true,true,true],[],[false,true,false]⟩,
  39511188116195720714912763582186290946681402406034413751333462, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def chunk1 : List PadEdge := [
  e741,e742,e743,e744,e745,e746,e747,e748,e749,e750,e751,e752,e753,e754,e755,e756,e757,e758,e759,e760]

private theorem valid_chunk1 : chunk1.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk1 : chunk1.all (goodShape 6 0) = true := by decide

private def e761 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false,true,false]⟩, ⟨[false,true,false,true,true,true],[],[false,true,false]⟩,
  3533177846052119721818459860900919138337563637905090597182642, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e762 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,true,true]⟩, ⟨[false,true,false,true,true,true],[],[true,false,true,true]⟩,
  5081852356053116501135720905164608255314090851343496272620832, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e763 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,true,true]⟩, ⟨[true,false,false,false,true,false],[],[true,false,false,true,false]⟩,
  8698308199853713165236813410830444428365856468248941513316416, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.f2,11),(.f1,10),
  (.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e764 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false,true,false,false]⟩, ⟨[true,true,false,true,false,false],[],[false,true,false]⟩,
  807746540414239148255710297095924600373359068755855684302144, [
  (.fR,11)]⟩


private def e765 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false,true,true,true]⟩, ⟨[false,true,false,true,true,true],[],[false,true,false,true,true]⟩,
  883921101735494414886290960320951088241939394039101505527776, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e766 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,false,false,true]⟩, ⟨[false,true,false,true,true,true],[],[false,true,true,true,false]⟩,
  38504295836894427742558858813615555523581093074121989629715624, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e767 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,false,false,true]⟩, ⟨[false,true,false,true,true,true],[],[false,true,true,true]⟩,
  81483976377187834457061076394098602365425730427138188119473128, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12)]⟩


private def e768 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,true,true,false]⟩, ⟨[false,true,false,true,true,true],[],[true,false,true,true]⟩,
  27522357821711285721554280277306443912554584309301317954273944, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e769 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,true,true,true]⟩, ⟨[false,true,false,true,true,true],[],[true,false,true,true,true]⟩,
  4856866246106053557537340982757011360057509653007532451573168, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e770 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false,false,false,false,true]⟩, ⟨[false,true,false,true,true,true],[],[false,false,false,false,true]⟩,
  1307898084767042411071166815620968993096170266267215858317416, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13)]⟩


private def e771 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false,false,true,true,false]⟩, ⟨[true,true,false,true,false,false],[],[false,false,true,true]⟩,
  4290827751110909697736162286294844325799206760528515413290328, [
  (.fR,12)]⟩


private def e772 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false,false,true,true,true]⟩, ⟨[false,false,true,false,false,true],[],[true,true,true,true,true]⟩,
  2122782731838415781138642435071446099593904128506778019287624, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,14),(.fR,13)]⟩


private def e773 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false,true,false,false,true]⟩, ⟨[false,true,false,true,true,true],[],[false,false,true,true,true]⟩,
  23087007249169661050277423208768516044776411311930552509102096, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13)]⟩


private def e774 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false,true,true,true,false]⟩, ⟨[true,true,false,true,false,false],[],[false,true,true,true]⟩,
  13928075275378856315628888745003646612690852133113096980468160, [
  (.fR,12)]⟩


private def e775 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,false,false,true,true]⟩, ⟨[true,false,false,false,true,false],[],[false,true,false,false,true]⟩,
  8310439350013138422934716727713705773806514640923634510662640, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e776 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,true,true,true,true]⟩, ⟨[true,true,true,true,false,false],[],[true,true,true]⟩,
  973048669833191079710442171189696302997273675275720046250264, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.t2,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),
  (.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,15),(.f2,14),(.f1,13),(.f0,12),(.t0,11),
  (.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,15),(.tR,14),
  (.f2,13),(.t1,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),
  (.l2,0),(.fR,15),(.fR,14),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e777 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[false]⟩, ⟨[true,true,false,true,false,true],[],[]⟩,
  9007469422452321242537094261438758264729101558091646159151168, [
  (.fR,8)]⟩


private def e778 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[false,true]⟩, ⟨[false,false,true,false,true,false],[],[false,true,true,true]⟩,
  19521636332661229508345945040190904264459757578730795921225422, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e779 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[false,true]⟩, ⟨[true,false,true,true,true,true],[],[true,false,true,true]⟩,
  10331564797225664360958059854373560596676661855617384975160496, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),
  (.f1,2),(.f0,1),(.l0,0)]⟩


private def e780 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[false,true,false]⟩, ⟨[false,false,true,false,true,false],[],[false,true,true,true]⟩,
  53962986816122585480728875310018129141979438447362678698818314, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),
  (.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def chunk2 : List PadEdge := [
  e761,e762,e763,e764,e765,e766,e767,e768,e769,e770,e771,e772,e773,e774,e775,e776,e777,e778,e779,e780]

private theorem valid_chunk2 : chunk2.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk2 : chunk2.all (goodShape 6 0) = true := by decide

private def e781 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[false,true,true]⟩, ⟨[true,false,true,true,true,true],[],[true,false,true,true]⟩,
  35159731106916853661762766432834879153791149591539990576785848, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12),(.fR,11),(.tR,10),
  (.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),
  (.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),
  (.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e782 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[false,false,true,false]⟩, ⟨[true,true,false,true,false,true],[],[false,false,true]⟩,
  26312845435547472735259330821689675139576243309987730358697928, [
  (.fR,11)]⟩


private def e783 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[true,false,true,true]⟩, ⟨[false,true,true,false,false,false],[],[false,false,false,false,true]⟩,
  3524988087672358832003855492267475264956896572808367125879672, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e784 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[true,true,true,true]⟩, ⟨[false,true,true,false,false,false],[],[false,false,true,true,true]⟩,
  3335032168213861237038877188635148337513426722378936757800808, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e785 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[false,true,false,false,false]⟩, ⟨[true,true,false,true,false,true],[],[false,true,false]⟩,
  13735013375236721509512385687239510155363249859157262876730248, [
  (.fR,12),(.fR,11)]⟩


private def e786 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[false,true,true,true,false]⟩, ⟨[true,true,false,true,false,true],[],[false,true,true,true]⟩,
  3003072797430361368751560725858294945329167048876549698399280, [
  (.fR,12)]⟩


private def e787 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[true,false,false,true,false]⟩, ⟨[true,true,false,true,false,true],[],[true,false,false,true]⟩,
  153908122311024040537695135716134092516344436454028146954168, [
  (.fR,12)]⟩


private def e788 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[true,true,true,true,false]⟩, ⟨[true,true,false,true,false,true],[],[true,true,true,true]⟩,
  1475513152324686698309251392295267706661865776886071490171328, [
  (.fR,12)]⟩


private def e789 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[]⟩, ⟨[false,false,false,false,true,true],[],[]⟩,
  25834555613366693649122179052169587541389898833049717062526896, [
  (.fR,7),(.fR,6),(.tR,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),
  (.f2,1),(.l1,0)]⟩


private def e790 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[true,false,true,true]⟩, ⟨[true,true,false,false,false,false],[],[true,true,true]⟩,
  562347098557994762192351224374668363609940523875386113065648, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,13),
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e791 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[true,true,true,false]⟩, ⟨[true,true,false,false,false,false],[],[true,true,true,true,true]⟩,
  1203901749532476712113858155155235544413573240251942304704048, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.f2,11),
  (.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,12),(.t2,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e792 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[true,true,true,true]⟩, ⟨[true,true,false,false,false,false],[],[true,true,true,true,true]⟩,
  5340379202987640727922720263768853349211233447020769225892160, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,13),
  (.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),
  (.l1,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e793 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[true,false,true,true,true]⟩, ⟨[true,true,false,false,false,false],[],[true,true,true]⟩,
  2116676114984297750102029833761948840040700608505323772256440, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),
  (.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e794 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[true,true,false,false,true]⟩, ⟨[true,true,false,false,false,false],[],[true,true,true]⟩,
  11987049278604925024977930150697919054182253611077722103715824, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),
  (.f0,2),(.t0,1),(.l1,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0)]⟩


private def e795 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[true,true,false,true,true]⟩, ⟨[true,true,true,true,true,false],[],[true,true,true,true,true]⟩,
  1746818361459301913648436578009406178956002507170604449121296, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),
  (.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),
  (.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),
  (.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,15),(.fR,14),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e796 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[]⟩, ⟨[false,false,false,false,true,true],[],[true]⟩,
  156240313302222908896253819697798273469582389081932191085688, [
  (.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),
  (.t1,2),(.f2,1),(.l1,0)]⟩


private def e797 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true]⟩, ⟨[false,true,true,false,false,true],[],[true,true,false]⟩,
  429773603835571307241117420432005979942614755807238577530160, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e798 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,false,false,true]⟩, ⟨[false,true,true,false,false,true],[],[true,false,false,true,false]⟩,
  47088248464223227264825164407246907221959297690595999014521656, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e799 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true,true,true]⟩, ⟨[false,true,true,false,false,true],[],[true,true,false,true,true]⟩,
  64014688881536865448289399932360612212278358121763072496201720, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e800 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[true,false,false,true]⟩, ⟨[false,true,true,false,false,true],[],[true,true,true,true,false]⟩,
  1043692818633186425330824584662819925608306198083666372404464, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def chunk3 : List PadEdge := [
  e781,e782,e783,e784,e785,e786,e787,e788,e789,e790,e791,e792,e793,e794,e795,e796,e797,e798,e799,e800]

private theorem valid_chunk3 : chunk3.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk3 : chunk3.all (goodShape 6 0) = true := by decide

private def e801 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[true,true,true,true]⟩, ⟨[true,true,false,false,true,true],[],[false,false,false,false,true]⟩,
  12066699070499548858861579752518766271145400034078919422969224, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,13),
  (.t2,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),
  (.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),
  (.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),
  (.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,15),(.fR,14),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),
  (.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),
  (.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),
  (.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,15),
  (.fR,14),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),
  (.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),
  (.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e802 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,false,false,true,false]⟩, ⟨[false,true,true,false,false,true],[],[true,false,false,true,false]⟩,
  1634369743519501433727079287079288448409092641310842721656512, [
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e803 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true,false,true,true]⟩, ⟨[false,false,true,false,true,true],[],[true,true,true,false]⟩,
  883921101735494414886290960320951088241939394039101505527776, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),
  (.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e804 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true,true,false,false]⟩, ⟨[true,true,false,true,true,true],[],[false,true,true]⟩,
  11501533089358875868084790943993058516978086400824744656648016, [
  (.fR,12),(.fR,11)]⟩


private def e805 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true,true,true,true]⟩, ⟨[true,false,true,false,true,true],[],[true,true,true,true,false]⟩,
  5011517641421319667827468040112731797961080622700679287182392, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,15),(.fR,14),(.tR,13),(.t2,12),(.f2,11),
  (.t1,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),
  (.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,14),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),
  (.t2,1),(.l2,0),(.fR,14),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),
  (.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e806 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[true,false,false,false,true]⟩, ⟨[false,true,true,false,false,true],[],[true,true,true,false,true]⟩,
  5750766544679437934042395471996529258489043200412372328324008, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def e807 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[true,false,false,true,false]⟩, ⟨[true,true,false,true,true,true],[],[true,false,false,true]⟩,
  11229664138994896202174804401083514835315256906430528443260952, [
  (.fR,12)]⟩


private def e808 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[true,true,true,true,true]⟩, ⟨[true,true,false,false,true,true],[],[false,false,false,false,true]⟩,
  2697273445257446369304189077521169548514088117020826778779424, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.t2,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),
  (.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,15),(.f2,14),(.t1,13),(.t2,12),(.t2,11),
  (.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,15),(.fR,14),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),
  (.l2,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),
  (.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,15),(.fR,14),(.tR,13),(.t2,12),(.f2,11),
  (.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,14),(.f2,13),
  (.f1,12),(.t0,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,14),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.t1,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.t0,9),
  (.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,15),(.fR,14),(.fR,13),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),
  (.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e809 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true]⟩, ⟨[false,true,true,false,true,false],[],[true,false]⟩,
  28082948084629706853908566432348318054089157395025480084195296, [
  (.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e810 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,false,false,true]⟩, ⟨[false,true,true,false,true,false],[],[false,true,true,true]⟩,
  24793974156061961330684341872938753415278416380492209015434320, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,12)]⟩


private def e811 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[false,false,false,false,true]⟩, ⟨[false,true,true,false,true,false],[],[false,false,false,false,true]⟩,
  9649558761024675594942905457953699219388306311861747749255784, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def e812 : PadEdge :=
  ⟨⟨[false,false,false,false,false,false],[],[true]⟩, ⟨[false,true,false,false,true,false],[],[]⟩,
  45647923443657654574841175300463086456126177806410882112662744, [
  (.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,8),(.tR,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,8),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,7),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e813 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false]⟩, ⟨[true,true,true,false,false,true],[],[]⟩,
  14009352743256625781990699454655894196498347517195928114462984, [
  (.fR,8)]⟩


private def e814 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true]⟩, ⟨[false,true,true,false,true,true],[],[false]⟩,
  13820510272698664318580736369323920834593454421374750299112352, [
  (.tR,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,9)]⟩


private def e815 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,false]⟩, ⟨[true,true,true,false,false,true],[],[true]⟩,
  9442474355520683029325198761082827898312324194226468423394568, [
  (.fR,9)]⟩


private def e816 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,true,false]⟩, ⟨[true,true,true,false,false,true],[],[false,true]⟩,
  32180728057088496358865350725500210314405990445023333131292426, [
  (.fR,10)]⟩


private def e817 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,true,true]⟩, ⟨[false,false,false,true,false,false],[],[false,true,true,false]⟩,
  10488209869294700875425306731525430834789831343924266949156728, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12)]⟩


private def e818 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,false,true,true]⟩, ⟨[false,false,false,true,false,false],[],[false,true,false,false]⟩,
  73691884871950139861674200197052373936240415997201582021616, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.f2,11),(.t1,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13),
  (.fR,12)]⟩


private def e819 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,true,true,true]⟩, ⟨[true,false,false,true,true,false],[],[true,false,false,true,true]⟩,
  32268979097263796933026663862523248821609574697931212040032560, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),
  (.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,13)]⟩


private def e820 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,false,false,true]⟩, ⟨[true,false,false,true,true,false],[],[true,false,true,true,true]⟩,
  320381182070947290670437006516927551646290253683401842298160, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,12),
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def chunk4 : List PadEdge := [
  e801,e802,e803,e804,e805,e806,e807,e808,e809,e810,e811,e812,e813,e814,e815,e816,e817,e818,e819,e820]

private theorem valid_chunk4 : chunk4.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk4 : chunk4.all (goodShape 6 0) = true := by decide

private def e821 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,false,true,true]⟩, ⟨[false,true,true,false,true,true],[],[false,false,false,false,true]⟩,
  2131115259424311752776927147217957210409836231248105085073792, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e822 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,true,true,false]⟩, ⟨[true,true,true,false,false,true],[],[true,true,true]⟩,
  1836244358288017306789987770225605666110649201996157156369720, [
  (.fR,11)]⟩


private def e823 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,true,true,true]⟩, ⟨[false,true,true,false,true,true],[],[false,false,true,true,true]⟩,
  30692534632611215614226761430886062381560643378878655012598856, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e824 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,false,false,true,false]⟩, ⟨[true,true,true,false,false,true],[],[false,false,false,true]⟩,
  152243433564204173115012571797237569305227956054363404853016, [
  (.fR,12)]⟩


private def e825 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,false,true,true,true]⟩, ⟨[false,true,false,true,true,false],[],[false,true,true,true,true]⟩,
  3442719251577974310699434700844600680858556601590239445054016, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),
  (.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,14),(.fR,13)]⟩


private def e826 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,true,true,true,true]⟩, ⟨[true,true,false,false,true,true],[],[false,false,true,true,false]⟩,
  445557384231404923693675281177596106046750187008076659492504, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),
  (.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,15),(.fR,14),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,13)]⟩


private def e827 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,false,false,false,true]⟩, ⟨[false,false,false,true,false,false],[],[false,true,true,true,false]⟩,
  2919044636304621684050560145462031245264088064765686248871032, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,13)]⟩


private def e828 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,false,true,true,false]⟩, ⟨[false,true,true,false,true,true],[],[false,false,false,false,true]⟩,
  435927614602631011266463635245968443770009351404905565678848, [
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e829 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,true,false,false,true]⟩, ⟨[true,false,false,true,true,false],[],[true,true,true,false,false]⟩,
  124597486287169233270172806648482909586647742019395593184854936, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,13)]⟩


private def e830 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,true,false,true,true]⟩, ⟨[true,false,false,false,false,true],[],[true,false,false,true]⟩,
  10389309627696744064972616836325536139551283854651031352754464, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),
  (.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.t1,10),(.f2,9),(.t1,8),
  (.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),
  (.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,14),(.f2,13),
  (.t1,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,15),(.fR,14),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e831 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,true,true,false,false]⟩, ⟨[true,true,true,false,false,true],[],[true,true,true]⟩,
  11501533089358875868084790943993058516978086400824744656648016, [
  (.fR,12),(.fR,11)]⟩


private def e832 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true]⟩, ⟨[true,false,false,true,true,true],[],[true,true]⟩,
  19199213020164991752051636995924703013084811708795165740862632, [
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0)]⟩


private def e833 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,false,true]⟩, ⟨[true,false,false,true,true,true],[],[false,false,true]⟩,
  9062039301069631436811746058500685947399171952877973584585920, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,11),(.tR,10),
  (.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),
  (.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e834 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,false,true]⟩, ⟨[true,false,false,true,true,true],[],[true,true]⟩,
  33982148592771062879305633861152174011136845506500685499152040, [
  (.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,11),(.fR,10),
  (.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),
  (.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e835 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,true,true]⟩, ⟨[true,false,false,true,true,true],[],[true,false,true,true]⟩,
  26830491466283745082094752475214031675722755893430191867284184, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),(.f2,11),(.f1,10),
  (.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12)]⟩


private def e836 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,false,true,true]⟩, ⟨[true,false,false,true,true,true],[],[false,false,true]⟩,
  2825203908168529763880224672976725075724566676237887719648440, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e837 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,false,true,false]⟩, ⟨[true,true,true,false,true,false],[],[true,false,true]⟩,
  28231382048091624945263238389155644752647802306088313170828032, [
  (.fR,11)]⟩


private def e838 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,true,true,false]⟩, ⟨[true,false,false,true,true,true],[],[true,false,true,true,false]⟩,
  18822093566894191751637003650341288119509263527992461173545624, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),(.f2,11),
  (.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e839 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,true,true,true]⟩, ⟨[true,true,false,true,false,false],[],[true,false,false,true]⟩,
  29967168458566013263858878632831665745801495433847624242583440, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),
  (.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.fR,14),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,12)]⟩


private def e840 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,false,true,true,true]⟩, ⟨[false,false,true,true,false,true],[],[true,false,false,true,false]⟩,
  307816244622048081075390271432268185032688872908056293908336, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),
  (.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,14),(.fR,13)]⟩


private def chunk5 : List PadEdge := [
  e821,e822,e823,e824,e825,e826,e827,e828,e829,e830,e831,e832,e833,e834,e835,e836,e837,e838,e839,e840]

private theorem valid_chunk5 : chunk5.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk5 : chunk5.all (goodShape 6 0) = true := by decide

private def e841 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,true,true,true,true]⟩, ⟨[false,false,true,true,false,true],[],[true,false,true,true,true]⟩,
  2080641036239750165183106873305174818601902651966916173541880, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),
  (.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,15),(.fR,14),(.fR,13)]⟩


private def e842 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,true,false,false,true]⟩, ⟨[true,false,false,true,true,true],[],[true,false,false,true]⟩,
  17615985378066677254032389154943473153004998892039236138784640, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,13),(.fR,12)]⟩


private def e843 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[]⟩, ⟨[false,false,false,false,true,true],[],[]⟩,
  37516247082519822471586989806588669471134241210108024993510768, [
  (.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),
  (.t2,2),(.f2,1),(.l1,0),(.fR,8),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),
  (.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,8),(.tR,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),
  (.f2,2),(.f1,1),(.l0,0),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e844 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[false,true]⟩, ⟨[false,true,true,true,false,false],[],[true,true]⟩,
  5036877704627820062488034326053763455695825596368706905395849, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,10)]⟩


private def e845 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[false,false,true]⟩, ⟨[false,true,true,true,false,false],[],[true,false,true]⟩,
  20090669477089653148463953184840323431920068853359758595809808, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,11)]⟩


private def e846 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[false,true,false]⟩, ⟨[false,true,true,true,false,false],[],[true,true,false]⟩,
  6057363425078814885760916480914551411349293040337513750041359, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e847 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[false,false,true,true]⟩, ⟨[false,true,true,true,false,false],[],[true,false,true,false,true]⟩,
  13937939032561599215529870804843415283698212512664153991403768, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e848 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[false,true,true,true]⟩, ⟨[false,true,true,true,false,false],[],[true,true,false,true,true]⟩,
  5512672201936560327619467411644843558597730309833511724251680, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e849 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,false,false,true]⟩, ⟨[false,true,true,true,false,false],[],[true,true,true,true,false]⟩,
  6407150253723085448984991563817744415077413263832820243346824, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e850 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,false,true,true]⟩, ⟨[true,false,true,false,false,false],[],[false,false,true,true,false]⟩,
  11790396934343430195057592915096018823638802774613817003199640, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e851 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,true,true,true]⟩, ⟨[true,true,true,true,false,true],[],[false,true,true,true,false]⟩,
  24405440853533588537383960595010488866702189889581927598354520, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),
  (.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),
  (.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),
  (.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.f2,12),(.f1,11),
  (.t0,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),
  (.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),
  (.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,13)]⟩


private def e852 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[false,false,false,false,true]⟩, ⟨[false,true,true,true,false,false],[],[true,false,false,false,true]⟩,
  138448277558314216215497824967832280842338236257252489521136, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def e853 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[false,true,false,false,true]⟩, ⟨[false,true,true,true,false,false],[],[true,false,true,true,true]⟩,
  5239335906021347515691192461345018781381203007185200096535360, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def e854 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,false,false,true,true]⟩, ⟨[true,false,true,false,false,false],[],[false,false,false,true,true]⟩,
  7924920593262849439482859024361932370266343327048743675656280, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e855 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,false,true,true,true]⟩, ⟨[true,false,true,false,false,false],[],[false,false,true,true]⟩,
  2116676114984297750102029833761948840040700608505323772256440, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13),(.fR,12)]⟩


private def e856 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,true,true,true,false]⟩, ⟨[true,false,true,true,true,true],[],[true,false,false,true,true]⟩,
  7450843072356271874315816148480564340685719461916486615751288, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),
  (.t0,1),(.l1,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),
  (.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.t2,11),
  (.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.f2,12),
  (.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13)]⟩


private def e857 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[false,true]⟩, ⟨[false,true,true,true,false,true],[],[false,true,false]⟩,
  61224207189997527366679658231555532467558855759130204630730129, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e858 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true,false]⟩, ⟨[true,true,true,true,false,false],[],[true]⟩,
  22391045985949926379439169484732774253048836097599190543780064, [
  (.fR,9)]⟩


private def e859 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[false,true,false]⟩, ⟨[false,true,true,true,false,true],[],[false,true,false]⟩,
  19828861173799874222942571445391843594159031074114240353256767, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e860 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[false,true,true]⟩, ⟨[false,true,true,true,false,true],[],[false,true,false,true]⟩,
  4993084866666754895055938374945259872067693287853338427704512, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def chunk6 : List PadEdge := [
  e841,e842,e843,e844,e845,e846,e847,e848,e849,e850,e851,e852,e853,e854,e855,e856,e857,e858,e859,e860]

private theorem valid_chunk6 : chunk6.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk6 : chunk6.all (goodShape 6 0) = true := by decide

private def e861 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true,true,true]⟩, ⟨[false,false,false,true,true,false],[],[false,false,false,false,true]⟩,
  13827594719365426902222930982665309560085607490502605201528920, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e862 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[false,true,false,true]⟩, ⟨[false,true,true,true,false,true],[],[false,true,false,false]⟩,
  7268115947115878573540517585189364868115075215291092578404312, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12)]⟩


private def e863 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true,false,true,true]⟩, ⟨[true,true,false,true,true,false],[],[false,false,true,true]⟩,
  388940438819123548917245461334400509996988827609415369792216, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13),
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e864 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[false,true,false,false,true]⟩, ⟨[false,true,true,true,false,true],[],[false,false,true,true,true]⟩,
  2249175401917979920406526560798670806678606519192679762697440, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def e865 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[false,true,false,true,true]⟩, ⟨[false,true,true,false,false,false],[],[true,true,true,false]⟩,
  33286882334640513243649359851791338650888655149026590525804664, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),
  (.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),
  (.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),
  (.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,12)]⟩


private def e866 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true,false,true,true,true]⟩, ⟨[true,true,false,true,true,false],[],[false,false,true,true]⟩,
  3058860416165198400754549519971617054030846351979303614382184, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),
  (.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),
  (.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e867 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true,true,false,false,true]⟩, ⟨[false,true,true,true,false,true],[],[true,false,false,true,true]⟩,
  13325157626955767556296226868648628827205792131510720725494312, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def e868 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true,true,true,false,false]⟩, ⟨[true,true,true,true,false,false],[],[true,true,true,false]⟩,
  18550704062047181961768379581255353944010676844332622214734584, [
  (.fR,12)]⟩


private def e869 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true,true,true,false,true]⟩, ⟨[false,true,true,true,false,true],[],[true,false,true,true,false]⟩,
  1714996879326504774205435008028782034837695033632424090620624, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def e870 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true,true,true,false,true]⟩, ⟨[false,true,true,true,false,true],[],[true,false,true,true]⟩,
  4035769665352933159836960463967747223651348166779948237703384, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12)]⟩


private def e871 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[]⟩, ⟨[false,true,true,true,true,false],[],[]⟩,
  100995819604969237545821832110152027169537333356376024240581000, [
  (.fR,7),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e872 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[false]⟩, ⟨[true,true,true,true,false,true],[],[]⟩,
  89638210909591326088077142121728070837443301320164119294013792, [
  (.fR,8)]⟩


private def e873 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true]⟩, ⟨[false,true,true,true,true,false],[],[false,false]⟩,
  68945755903801014288603417869376505608107967884114483453872880, [
  (.tR,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e874 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[false,true]⟩, ⟨[false,false,true,true,true,true],[],[true,false,false,true]⟩,
  105526657270547276432497018719499096989922141111352076564085352, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),
  (.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),
  (.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),
  (.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e875 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true,false]⟩, ⟨[true,true,true,true,false,true],[],[true]⟩,
  4607728725688756942969628136369722142318063513285784332181512, [
  (.fR,9)]⟩


private def e876 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true,true]⟩, ⟨[false,true,true,true,true,false],[],[false,false,true]⟩,
  43830985692372867242282774446502110741472944771113989771605080, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e877 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[false,true,true]⟩, ⟨[false,false,false,true,true,false],[],[true,true,true,false,false]⟩,
  21919057781766545248271079916839197418960317848868559519411592, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e878 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true,true,true]⟩, ⟨[false,true,true,true,true,false],[],[false,false,true,true]⟩,
  403819097427701455748693739635703722041475927174994246333296, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e879 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[false,false,false,true]⟩, ⟨[false,false,false,true,true,false],[],[true,false,true,true,false]⟩,
  11492934151076156385527512453211995948511923227676203598514408, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e880 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true,false,false,true]⟩, ⟨[false,false,false,true,true,false],[],[true,true,true,true,true]⟩,
  7608697677512833892350027267457577229945890437448276913409672, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def chunk7 : List PadEdge := [
  e861,e862,e863,e864,e865,e866,e867,e868,e869,e870,e871,e872,e873,e874,e875,e876,e877,e878,e879,e880]

private theorem valid_chunk7 : chunk7.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk7 : chunk7.all (goodShape 6 0) = true := by decide

private def e881 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true,true,true,false]⟩, ⟨[false,true,true,true,true,false],[],[false,false,true,true]⟩,
  8588113433313174263608649106238678874205675268706172494926080, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e882 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true,true,true,true]⟩, ⟨[false,true,true,true,true,false],[],[false,false,true,true,true]⟩,
  5728708940465409754536315374332589521364274789725268426988472, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e883 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[false,false,false,true,false]⟩, ⟨[true,true,true,true,false,true],[],[false,false,false,true]⟩,
  1482126309955297260612066715282050879103864685256479316803496, [
  (.fR,12)]⟩


private def e884 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[false,true,true,true,false]⟩, ⟨[true,true,true,true,false,true],[],[false,true,true,true]⟩,
  29714316117181101420012771292497695714571872145947106420270768, [
  (.fR,12)]⟩


private def e885 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true,false,false,true,false]⟩, ⟨[false,false,false,true,true,false],[],[true,true,true,true,true]⟩,
  47275469193589828199943012198930634653668582314280946840970816, [
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e886 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false]⟩, ⟨[true,true,true,true,true,false],[],[]⟩,
  377684941115922926819926170663946723809786191642355630701264, [
  (.fR,8)]⟩


private def e887 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[true]⟩, ⟨[false,true,false,false,false,false],[],[false,true]⟩,
  9225154205633249957896105264228143750497977521344052841948376, [
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),
  (.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e888 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[true,true]⟩, ⟨[false,false,false,true,true,true],[],[false,true,false]⟩,
  41135607026848642484484201893732101159617715431956559594367736, [
  (.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),
  (.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,11)]⟩


private def e889 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[true,true,true,false]⟩, ⟨[true,true,true,true,true,false],[],[true,true,true]⟩,
  5168137770587217215726220369992940486807938257233793037914064, [
  (.fR,11)]⟩


private def e890 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false,true,false,true,true]⟩, ⟨[true,false,true,false,true,false],[],[true,true,true,true]⟩,
  3516402087204885590564561887475782575501714603439182659947120, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12)]⟩


private def e891 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[true,true,false,true,false]⟩, ⟨[false,false,false,true,true,true],[],[false,true,false,false]⟩,
  6340973632214905697209790999902039420323168372287115655942328, [
  (.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,12),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e892 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[true,true,false,true,true]⟩, ⟨[false,true,true,false,true,false],[],[false,false,false,false,true]⟩,
  4918214904331165112016250651734574822556168375782160581367568, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),
  (.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),
  (.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,15),(.fR,14),
  (.fR,13)]⟩


private def e893 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[]⟩, ⟨[true,true,true,false,false,true],[],[true,true]⟩,
  31867274409668087440336286856694096778439550855638461812075840, [
  (.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e894 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[]⟩, ⟨[false,true,true,false,true,true],[],[false,false,true]⟩,
  20363355988857068425607826004050192822864022366139878486145648, [
  (.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0)]⟩


private def e895 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false]⟩, ⟨[true,true,true,false,false,true],[],[true,true]⟩,
  2731876763115453623133458472551946232007780133391569897283160, [
  (.fR,8),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e896 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,false]⟩, ⟨[true,true,true,true,true,true],[],[false]⟩,
  2731876763115453623133458472551946232007780133391569897283160, [
  (.fR,9)]⟩


private def e897 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,true]⟩, ⟨[false,true,true,true,true,true],[],[true,true]⟩,
  25546821011997144268436490127569286752491252668511032249222280, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,10)]⟩


private def e898 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false]⟩, ⟨[true,true,true,true,true,true],[],[true]⟩,
  1867674257085653066430393015374498265189636239926521279981776, [
  (.fR,9)]⟩


private def e899 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,true,true]⟩, ⟨[true,false,true,false,true,true],[],[true,true,false]⟩,
  9562677233930018564879609247639644734464847379776306829097032, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),
  (.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12),(.fR,11),(.tR,10),
  (.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e900 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,true,false,true]⟩, ⟨[false,true,true,true,true,true],[],[true,true,false,false,false]⟩,
  2564044044287843804369566112144184883080945729369544279757016, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def chunk8 : List PadEdge := [
  e881,e882,e883,e884,e885,e886,e887,e888,e889,e890,e891,e892,e893,e894,e895,e896,e897,e898,e899,e900]

private theorem valid_chunk8 : chunk8.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk8 : chunk8.all (goodShape 6 0) = true := by decide

private def e901 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,true,true,true]⟩, ⟨[false,true,true,true,true,true],[],[true,true,false,true,true]⟩,
  7268311531852093083651925486431653495506907118795359141987608, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e902 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false,true,true]⟩, ⟨[true,false,true,false,true,true],[],[true,true,true,true]⟩,
  15954785256886299600852175508096497348433228712421726215274184, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12)]⟩


private def e903 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,false,false,false,true]⟩, ⟨[false,true,true,true,true,true],[],[true,false,false,false,true]⟩,
  12382039158501562024517686429065763648758245253318256446139592, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def e904 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,false,false,true,false]⟩, ⟨[true,true,true,true,true,true],[],[false,false,false,true]⟩,
  3261378632555443032719895155797849407740234704067843735299544, [
  (.fR,12)]⟩


private def e905 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,true,true,true,false]⟩, ⟨[false,true,true,true,true,true],[],[true,true,false,true,true]⟩,
  5961704459093048092256340934776943201219276571150633798496048, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e906 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false,false,true,true]⟩, ⟨[true,false,true,false,true,true],[],[true,true,false,true,true]⟩,
  4442714980705934701215984533998520985736908981297948352696784, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e907 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false,true,true,false]⟩, ⟨[true,false,true,false,true,true],[],[true,true,true,true,false]⟩,
  217963807301315505633231817622984221885004675702452782839424, [
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0)]⟩


private def e908 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,true,false,true,true]⟩, ⟨[false,true,false,true,true,false],[],[false,true,false,false,true]⟩,
  11991832961038303562879397236455837223966336936027986098074888, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),
  (.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,14),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),(.t2,11),
  (.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),
  (.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),
  (.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),
  (.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,14),(.fR,13)]⟩


private def e909 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,true,true,false,false]⟩, ⟨[true,true,true,true,true,true],[],[true,true,true,false]⟩,
  2922975438574694631720791428189599271926879577705742949958872, [
  (.fR,12)]⟩


private def chunk9 : List PadEdge := [
  e901,e902,e903,e904,e905,e906,e907,e908,e909]

private theorem valid_chunk9 : chunk9.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk9 : chunk9.all (goodShape 6 0) = true := by decide

def chunks4 : List (List PadEdge) := [
  chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9]

theorem valid4 : chunks4.flatten.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by
  simp only [
    chunks4,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,valid_chunk0,
    valid_chunk1,valid_chunk2,valid_chunk3,valid_chunk4,valid_chunk5,valid_chunk6,valid_chunk7,valid_chunk8,
    valid_chunk9]

theorem shape4 : chunks4.flatten.all (goodShape 6 0) = true := by
  simp only [
    chunks4,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,shape_chunk0,
    shape_chunk1,shape_chunk2,shape_chunk3,shape_chunk4,shape_chunk5,shape_chunk6,shape_chunk7,shape_chunk8,
    shape_chunk9]

end LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes
