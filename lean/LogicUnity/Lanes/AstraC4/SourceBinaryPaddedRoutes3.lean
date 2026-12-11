import LogicUnity.Lanes.AstraC4.PaddedBitModel

/-! Group 3 of the fixed binary-zero pad certificate. -/

namespace LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def e481 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,false,true,true]⟩, ⟨[false,false,true,false,false,false],[],[false,false,true,false,true]⟩,
  16765841492548455966573957121368146647472205648182341883537888, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e482 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,true,false,true]⟩, ⟨[false,false,true,false,false,false],[],[false,true,false,false,false]⟩,
  389591142285240829343247723531652855814625310465569052698419856, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e483 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,false,true,true]⟩, ⟨[false,false,true,false,false,false],[],[true,false,false,false,true]⟩,
  3282731753817887620410468759916782103154906738161423794545608, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e484 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,false,false,false,true]⟩, ⟨[false,false,true,false,false,false],[],[false,false,false,false,true]⟩,
  15128944127750478116475534131258029608993798201820591475007456, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13)]⟩


private def e485 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,false,false,true,false]⟩, ⟨[true,false,false,false,false,false],[],[false,false,false,true]⟩,
  972801946017368264177722419503589870671847497975323232035800, [
  (.fR,12)]⟩


private def e486 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,true,false,false,true]⟩, ⟨[true,false,true,true,false,false],[],[false,true,false,true,true]⟩,
  31542634765189380616198230068376249270539950322058577078989536, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0)]⟩


private def e487 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,true,false,true,true]⟩, ⟨[false,true,false,false,false,true],[],[false,true,false,true,false]⟩,
  3803714702574198275470115375338376124567862791907540877403360, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,13)]⟩


private def e488 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,true,true,true,false]⟩, ⟨[true,false,false,false,false,false],[],[false,true,true,true]⟩,
  249574837879123900708263733461184241532283176100392417356600, [
  (.fR,12)]⟩


private def e489 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,true,true,true,false]⟩, ⟨[false,false,true,false,false,false],[],[false,true,false,true,true]⟩,
  3361754151706451068026969895177900580446893094887990124639472, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e490 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,true,true,true,true]⟩, ⟨[false,true,true,false,true,true],[],[true,true,false,false]⟩,
  417403159078383490043360762256449849717528933748786574466968, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,14),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.f2,9),(.t1,8),
  (.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e491 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,false,false,true,false]⟩, ⟨[true,false,false,false,false,false],[],[true,false,false,true]⟩,
  153908122311024040537695135716134092516344436454028146954168, [
  (.fR,12)]⟩


private def e492 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,false,false,true,true]⟩, ⟨[true,false,true,true,false,false],[],[true,false,true,true,false]⟩,
  435927614602631011266463635245968443770009351404905565678848, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e493 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,false,false,true,true]⟩, ⟨[true,false,true,true,false,false],[],[true,false,true,true]⟩,
  23700973466297918402340332726219217295687126653662186321181760, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13),(.fR,12)]⟩


private def e494 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,true,false,false,true]⟩, ⟨[false,false,true,false,false,false],[],[true,false,false,true,true]⟩,
  13325157626955767556296226868648628827205792131510720725494312, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13)]⟩


private def e495 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,true,false,true,true]⟩, ⟨[true,false,true,true,false,false],[],[true,true,true,true,true]⟩,
  1923503753631335535366194670701459672555359285125942375908392, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e496 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,true,true,true,true]⟩, ⟨[false,false,false,false,false,true],[],[false,true,true,true,true]⟩,
  5571232282686926360326136247734392590627533011996991484345944, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),
  (.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.f0,10),(.t0,9),(.f1,8),
  (.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,15),(.tR,14),(.f2,13),(.f1,12),
  (.t0,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,15),
  (.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),
  (.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,15),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.f2,10),
  (.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,13),(.fR,12),(.fR,11),
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),
  (.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e497 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[]⟩, ⟨[false,true,true,true,true,false],[],[]⟩,
  93116059311317416121896211637115491731756447282261301900673744, [
  (.fR,7),(.tR,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),
  (.f1,2),(.f0,1),(.l0,0),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,6),(.t2,5),(.f2,4),
  (.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e498 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true]⟩, ⟨[false,false,true,false,false,true],[],[false]⟩,
  15678102331817343916916256119442464234510352844096965278720744, [
  (.tR,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,9)]⟩


private def e499 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,false]⟩, ⟨[true,false,false,false,false,true],[],[]⟩,
  19990116076249579451468644655817129472203705217581977467991656, [
  (.fR,9),(.fR,8)]⟩


private def e500 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,true]⟩, ⟨[false,true,false,false,true,false],[],[false,false,true]⟩,
  75374306259136369558007241489400058768718322440205477281481056, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10),(.tR,9),(.t2,8),
  (.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),
  (.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def chunk0 : List PadEdge := [
  e481,e482,e483,e484,e485,e486,e487,e488,e489,e490,e491,e492,e493,e494,e495,e496,e497,e498,e499,e500]

private theorem valid_chunk0 : chunk0.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk0 : chunk0.all (goodShape 6 0) = true := by decide

private def e501 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,false,false]⟩, ⟨[true,false,false,false,false,true],[],[false]⟩,
  802975656659882814636430497588241746917617298488129491659248, [
  (.fR,10),(.fR,9)]⟩


private def e502 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,true,true]⟩, ⟨[true,false,true,true,false,true],[],[true,true,false,false]⟩,
  24613330161601577819147522305016225109709633705412844549982656, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e503 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true,false,false]⟩, ⟨[true,false,false,false,false,true],[],[true]⟩,
  6095328715756320705769306181969608839333221113684753809520648, [
  (.fR,10),(.fR,9)]⟩


private def e504 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true,true,false]⟩, ⟨[true,false,false,false,false,true],[],[true,true]⟩,
  7843382746202333678706264332913277187880947351056588146530959, [
  (.fR,10)]⟩


private def e505 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true,true,false]⟩, ⟨[false,false,true,false,false,true],[],[false,false,true]⟩,
  12024913908547506609138078631040047144793336507244470838363112, [
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e506 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,false,false,false]⟩, ⟨[true,false,false,false,false,true],[],[false,false,false]⟩,
  802975656659882814636430497588241746917617298488129491659248, [
  (.fR,11)]⟩


private def e507 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,true,false,true]⟩, ⟨[false,true,false,false,true,false],[],[false,false,true]⟩,
  19813146327047148544968888978862138645070893934260605915694848, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12),
  (.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),
  (.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e508 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true,true,true,true]⟩, ⟨[true,true,true,false,true,true],[],[true,true,false,false,true]⟩,
  8046604697338890674409861374639508580756394720622207423972448, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),
  (.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,13)]⟩


private def e509 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,false,false,true,false]⟩, ⟨[true,false,false,false,false,true],[],[false,false,false,true]⟩,
  1634369743519501433727079287079288448409092641310842721656512, [
  (.fR,12)]⟩


private def e510 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,false,true,false,false]⟩, ⟨[true,false,false,false,false,true],[],[false,false,true,false]⟩,
  16896245589039816239876286559080462871556469278280572060177544, [
  (.fR,12)]⟩


private def e511 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,true,false,false,true]⟩, ⟨[true,false,true,true,false,true],[],[true,false,false,true,true]⟩,
  5146459428874674614811843750543222644776101082277533581791904, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0)]⟩


private def e512 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true,false,true,true,true]⟩, ⟨[false,true,false,false,true,false],[],[false,true,false,true]⟩,
  2357720471206461849281459670407055098693115690324541034354536, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,14),(.fR,13),(.fR,12)]⟩


private def e513 : PadEdge :=
  ⟨⟨[true,false,false,false,true,false],[],[true]⟩, ⟨[false,true,false,false,true,true],[],[false,true]⟩,
  93451034243144484559386632237342540913870765439575958702092048, [
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0)]⟩


private def e514 : PadEdge :=
  ⟨⟨[true,false,false,false,true,false],[],[true,false]⟩, ⟨[false,true,false,false,true,true],[],[false,true]⟩,
  2046355701058448992025950439083207734039143211981362032517296, [
  (.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),
  (.f2,2),(.t1,1),(.l2,0)]⟩


private def e515 : PadEdge :=
  ⟨⟨[true,false,false,false,true,false],[],[true,true,false]⟩, ⟨[true,false,false,false,true,false],[],[true,true]⟩,
  20049846459058952238846402468179653599113155010669787623137305, [
  (.fR,10)]⟩


private def e516 : PadEdge :=
  ⟨⟨[true,false,false,false,true,false],[],[false,true,false,true]⟩, ⟨[false,true,false,false,true,true],[],[]⟩,
  19051408893085077331257523530457679311459858519273199504724688, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12),
  (.fR,11),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),
  (.fR,8),(.tR,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,8)]⟩


private def e517 : PadEdge :=
  ⟨⟨[true,false,false,false,true,false],[],[true,true,false,true]⟩, ⟨[false,true,false,false,true,true],[],[false,true]⟩,
  9055711548550956396444252402085050153405421738545442141311120, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12),
  (.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),
  (.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e518 : PadEdge :=
  ⟨⟨[true,false,false,false,true,false],[],[false,true,true,true,false]⟩, ⟨[true,false,false,false,true,false],[],[false,true,true,true]⟩,
  12055413810642635479483118212053980878744761604146180301690800, [
  (.fR,12)]⟩


private def e519 : PadEdge :=
  ⟨⟨[true,false,false,false,true,false],[],[true,false,false,false,true]⟩, ⟨[false,true,true,true,false,true],[],[true,false,true,true]⟩,
  12476786542664614781248222796408965838879565546040689623248600, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,12),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),
  (.l2,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e520 : PadEdge :=
  ⟨⟨[true,false,false,false,true,false],[],[true,false,false,true,false]⟩, ⟨[true,false,false,false,true,false],[],[true,false,false,true]⟩,
  8236583832920641043623728003682042150816823158886857072453912, [
  (.fR,12)]⟩


private def chunk1 : List PadEdge := [
  e501,e502,e503,e504,e505,e506,e507,e508,e509,e510,e511,e512,e513,e514,e515,e516,e517,e518,e519,e520]

private theorem valid_chunk1 : chunk1.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk1 : chunk1.all (goodShape 6 0) = true := by decide

private def e521 : PadEdge :=
  ⟨⟨[true,false,false,false,true,false],[],[true,false,false,true,true]⟩, ⟨[true,true,true,true,false,false],[],[true,true,true,false,false]⟩,
  30052237151406057829853170525248412460988763245157366871382600, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),
  (.f1,1),(.l0,0)]⟩


private def e522 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[true,false]⟩, ⟨[true,true,false,false,false,false],[],[]⟩,
  13141547106056593452439221039848846294562917170997695473207480, [
  (.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,9),(.fR,8),(.tR,7),
  (.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e523 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[false,true,false]⟩, ⟨[false,false,true,false,true,false],[],[true,true,false]⟩,
  15131506396147815778316605687662124188993630745322035214514080, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e524 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[true,true,true]⟩, ⟨[false,true,true,true,true,false],[],[true,true,true,true]⟩,
  8310830257806690712622981095163192489589909440883002491592120, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),
  (.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),
  (.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),
  (.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e525 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[true,true,true]⟩, ⟨[true,false,true,false,true,false],[],[true,false,false,true,true]⟩,
  32129359107414657223768842437339441189201230916130977810823112, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),
  (.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),
  (.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),
  (.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),
  (.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),
  (.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e526 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[false,false,true,false]⟩, ⟨[true,false,false,false,true,true],[],[false,false,true]⟩,
  8448122794519908119938143279540231435778234639140286030088772, [
  (.fR,11)]⟩


private def e527 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[true,false,false,true]⟩, ⟨[false,false,true,false,true,false],[],[true,true,true,true,false]⟩,
  13112533918995628977226647482236399533046716748560939062639152, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e528 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[true,true,false,true]⟩, ⟨[false,true,true,true,true,false],[],[true,true,true,true]⟩,
  1171708388770438096999903383431510638691236918805532921755384, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12),
  (.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e529 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[true,true,true,false]⟩, ⟨[false,true,true,true,true,false],[],[true,true,true,true]⟩,
  51291849629428607722492542420025093006418280793723709263446216, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),
  (.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),(.fR,11),(.tR,10),
  (.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),
  (.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e530 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[false,false,false,true,false]⟩, ⟨[true,false,false,false,true,true],[],[false,false,false,true]⟩,
  3373772516559372954931232167536001730364456124236662519660488, [
  (.fR,12)]⟩


private def e531 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[false,true,false,false,false]⟩, ⟨[true,false,false,false,true,true],[],[false,true,false,false]⟩,
  807746540414239148255710297095924600373359068755855684302144, [
  (.fR,12)]⟩


private def e532 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[false,true,true,true,false]⟩, ⟨[false,false,true,false,true,false],[],[true,true,false,true,true]⟩,
  5062671696520053443865960835457667285515533169979760501961576, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e533 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[true,false,true,true,false]⟩, ⟨[true,false,false,false,true,true],[],[true,false,true,true]⟩,
  435927614602631011266463635245968443770009351404905565678848, [
  (.fR,12)]⟩


private def e534 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[true,true,false,true,true]⟩, ⟨[false,true,true,true,true,false],[],[true,true,false,false,true]⟩,
  17615985378066677254032389154943473153004998892039236138784640, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),
  (.t0,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),
  (.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,14),(.fR,13)]⟩


private def e535 : PadEdge :=
  ⟨⟨[true,false,false,false,true,true],[],[true,true,true,true,false]⟩, ⟨[true,false,false,false,true,true],[],[true,true,true,true]⟩,
  13857993326079357323300807712298308755763132725749306859098112, [
  (.fR,12)]⟩


private def e536 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[false,true,true]⟩, ⟨[false,false,true,false,true,true],[],[false,true,false,true]⟩,
  27287358784701276118770788911456475135421475625077274864930520, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e537 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[false,true,true]⟩, ⟨[true,true,true,true,true,true],[],[false,false]⟩,
  2731876763115453623133458472551946232007780133391569897283160, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),
  (.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.fR,9),
  (.tR,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e538 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[true,true,true]⟩, ⟨[true,true,false,false,false,true],[],[false,false,false,true]⟩,
  8581574241142826463867390141270253148223751839316840652524416, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e539 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[false,false,false,true]⟩, ⟨[false,false,true,false,true,true],[],[false,false,false,true]⟩,
  32438748866936371383690129085999676536382627155274995478353688, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12)]⟩


private def e540 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[false,true,false,true]⟩, ⟨[false,false,true,false,true,true],[],[false,true,false,false,false]⟩,
  50902993796276769728113688533023249388705141481509523846205216, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def chunk2 : List PadEdge := [
  e521,e522,e523,e524,e525,e526,e527,e528,e529,e530,e531,e532,e533,e534,e535,e536,e537,e538,e539,e540]

private theorem valid_chunk2 : chunk2.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk2 : chunk2.all (goodShape 6 0) = true := by decide

private def e541 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[false,true,true,true]⟩, ⟨[false,false,true,false,true,true],[],[false,true,false,true,true]⟩,
  25679452929492116692709129101114586401752929565211508770997944, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e542 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[true,false,true,true]⟩, ⟨[false,false,true,false,true,true],[],[true,false,false,false,true]⟩,
  2032256799838530410526095653385513314482838713013443702476488, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e543 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[true,true,true,false]⟩, ⟨[false,false,true,false,true,true],[],[true,false,true,true]⟩,
  19033545890509920996160091935250543438884319046844673979608560, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e544 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[false,false,false,true,false]⟩, ⟨[true,false,false,true,false,false],[],[false,false,false,true]⟩,
  4794252753698808351036966061678979476612508708009110853720712, [
  (.fR,12)]⟩


private def e545 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[false,false,true,true,true]⟩, ⟨[false,true,true,true,true,true],[],[false,false,false,true,true]⟩,
  42743211125131000364089203884031624316796487135423950325015224, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),
  (.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),
  (.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e546 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[true,false,true,true,false]⟩, ⟨[false,false,true,false,true,true],[],[true,false,false,false,true]⟩,
  217963807301315505633231817622984221885004675702452782839424, [
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e547 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[true,true,false,false,true]⟩, ⟨[false,false,true,false,true,true],[],[true,false,false,true,true]⟩,
  9823487059264338786421218048777372542498193160260751212817680, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13)]⟩


private def e548 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[true,true,true,false,false]⟩, ⟨[true,false,false,true,false,false],[],[true,true,true,false]⟩,
  6075649659041594679163203454505917925294878522435622001726880, [
  (.fR,12)]⟩


private def e549 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[true,true,true,false,false]⟩, ⟨[true,false,false,true,false,false],[],[true,true,true]⟩,
  5425883430317281188921587489487140591683207878389122654921136, [
  (.fR,12),(.fR,11)]⟩


private def e550 : PadEdge :=
  ⟨⟨[true,false,false,true,false,false],[],[true,true,true,false,true]⟩, ⟨[false,false,true,false,true,true],[],[true,false,true,true]⟩,
  5750766544679437934042395471996529258489043200412372328324008, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.fR,12)]⟩


private def e551 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[]⟩, ⟨[false,false,true,true,false,false],[],[]⟩,
  36663135179989516558152470663628643739477016937986062998661208, [
  (.fR,7),(.tR,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e552 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[true,true]⟩, ⟨[false,false,true,true,false,false],[],[false,false,true]⟩,
  40085374626508608898619242600725867047728399372477514895108592, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e553 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[false,false,true]⟩, ⟨[false,true,false,true,false,true],[],[true,true]⟩,
  66504687612892864839308924460795719938570265108285200178103756, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,11),(.tR,10),
  (.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10),(.fR,9),(.tR,8),
  (.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e554 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[false,true,true]⟩, ⟨[false,true,false,true,false,true],[],[true,true,true]⟩,
  616470542872749085297516927158217323848028910646838198284504960, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),
  (.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e555 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[true,true,true]⟩, ⟨[false,false,true,true,false,false],[],[false,false,true,true]⟩,
  30048867858979863037114234388834174415838327367389712397604432, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e556 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[false,false,false,true]⟩, ⟨[false,true,false,true,false,true],[],[true,false,false,true]⟩,
  42723649545757458451435761730504895047871075778765519101192056, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12),
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e557 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[false,false,true,false]⟩, ⟨[false,true,false,true,false,true],[],[true,true]⟩,
  8448122794519908119938143279540231435778234639140286030088772, [
  (.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,11),
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10),(.fR,9),
  (.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e558 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[false,true,true,true]⟩, ⟨[false,true,false,true,false,true],[],[true,true,false,true,true]⟩,
  33725398455949452552115493587339494814653046341671825874867912, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,13)]⟩


private def e559 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[true,false,false,true]⟩, ⟨[false,true,false,true,false,true],[],[true,true,true,true,true]⟩,
  7705845665630168306696443682536956057412143631980432197087200, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12),
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e560 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[true,false,true,true]⟩, ⟨[false,false,true,true,false,false],[],[false,false,false,false,true]⟩,
  9903653975056712504136281350932198981011094187712028184076544, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def chunk3 : List PadEdge := [
  e541,e542,e543,e544,e545,e546,e547,e548,e549,e550,e551,e552,e553,e554,e555,e556,e557,e558,e559,e560]

private theorem valid_chunk3 : chunk3.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk3 : chunk3.all (goodShape 6 0) = true := by decide

private def e561 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[true,true,true,true]⟩, ⟨[false,false,true,true,false,false],[],[false,false,true,true,true]⟩,
  19056972695749661169419023687194229599976348460004056902827096, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e562 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[true,true,true,true]⟩, ⟨[true,true,false,false,true,false],[],[false,true,false,true,true]⟩,
  7165468854280649343497085270516276705014755886795531002042832, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e563 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[false,true,false,false,true]⟩, ⟨[false,false,false,false,false,false],[],[false,false,false,false,true]⟩,
  15912901786623135022684552284632930160493676266431676749942392, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),
  (.l2,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),
  (.f2,1),(.l1,0),(.fR,14),(.fR,13)]⟩


private def e564 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[true,false,false,false,true]⟩, ⟨[false,true,false,true,false,true],[],[true,true,true,true]⟩,
  14102623292455783767325588185186868190603306608078981371254768, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),
  (.l2,0)]⟩


private def e565 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[true,false,false,true,true]⟩, ⟨[false,true,false,true,false,true],[],[true,true,true,true,true]⟩,
  11867849541956108670652160476345075971613623598217797296971344, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),
  (.t1,1),(.l2,0)]⟩


private def e566 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[true,false,true,true,false]⟩, ⟨[false,false,true,true,false,false],[],[false,false,false,false,true]⟩,
  435927614602631011266463635245968443770009351404905565678848, [
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e567 : PadEdge :=
  ⟨⟨[true,false,false,true,false,true],[],[true,true,false,true,true]⟩, ⟨[true,true,false,false,true,false],[],[false,false,true,true,true]⟩,
  2490615528720903786662696709526197947717098140517753511740688, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e568 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[true,false]⟩, ⟨[true,false,false,true,true,false],[],[true]⟩,
  36793684694985133911160372470012843840524971225814727826706384, [
  (.fR,9)]⟩


private def e569 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[true,true]⟩, ⟨[true,true,false,false,true,true],[],[true,false]⟩,
  83540524097289526820724806807931993331104470705738285919402416, [
  (.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),
  (.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10)]⟩


private def e570 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[true,true,false]⟩, ⟨[true,true,false,false,true,true],[],[true,false,false]⟩,
  25807851237128822236804241501394618755440902345509146161675472, [
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),
  (.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e571 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[true,true,true]⟩, ⟨[true,true,false,false,true,true],[],[true,false,false,true]⟩,
  51890895350634138122015846088288067446244715837539868465765824, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e572 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[false,false,true,false]⟩, ⟨[true,false,false,true,true,false],[],[false,false,true]⟩,
  16319988692645998056623907538654255111940525018518118976799276, [
  (.fR,11)]⟩


private def e573 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[false,true,true,true]⟩, ⟨[false,true,false,true,true,false],[],[true,false,false,false,true]⟩,
  35619258379756283961603763988048265940637882903885944162259464, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,13)]⟩


private def e574 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[true,true,true,true]⟩, ⟨[true,true,false,false,true,true],[],[true,false,false,true,true]⟩,
  9307255068568548249259064843753349875894851197415721130089504, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e575 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[false,true,false,false,true]⟩, ⟨[true,false,true,true,false,true],[],[false,false,true,true,true]⟩,
  33731970234980994079759145901267753641807917257445005081166792, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),
  (.l2,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),
  (.f2,1),(.l1,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),
  (.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.t2,9),
  (.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e576 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[false,true,false,true,true]⟩, ⟨[false,true,false,true,true,false],[],[false,true,true,true,false]⟩,
  3361754151706451068026969895177900580446893094887990124639472, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,13)]⟩


private def e577 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[false,true,true,true,false]⟩, ⟨[true,true,false,false,true,true],[],[false,false,false,false,true]⟩,
  1979477334840502788027116861534336468932343713493241507842872, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e578 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[true,false,false,true,false]⟩, ⟨[true,false,false,true,true,false],[],[true,false,false,true]⟩,
  307816244622048081075390271432268185032688872908056293908336, [
  (.fR,12)]⟩


private def e579 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[true,true,false,true,true]⟩, ⟨[true,true,false,false,true,true],[],[false,true,true,true,true]⟩,
  2753631623831256768299544437773903608016418935615118561439152, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e580 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[true,true,true,false,false]⟩, ⟨[true,false,false,true,true,false],[],[true,true,true,false]⟩,
  17603888881619595679078804638199403009878605036452264499873032, [
  (.fR,12)]⟩


private def chunk4 : List PadEdge := [
  e561,e562,e563,e564,e565,e566,e567,e568,e569,e570,e571,e572,e573,e574,e575,e576,e577,e578,e579,e580]

private theorem valid_chunk4 : chunk4.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk4 : chunk4.all (goodShape 6 0) = true := by decide

private def e581 : PadEdge :=
  ⟨⟨[true,false,false,true,true,false],[],[true,true,true,false,false]⟩, ⟨[true,false,false,true,true,false],[],[true,true,true]⟩,
  106993597405549637591094002010283506576769136982943328684981904, [
  (.fR,12),(.fR,11)]⟩


private def e582 : PadEdge :=
  ⟨⟨[true,false,false,true,true,true],[],[]⟩, ⟨[false,false,true,false,true,false],[],[false,true]⟩,
  927351002569469837161997913103785097346274222404161243504656448, [
  (.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8),(.tR,7),
  (.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e583 : PadEdge :=
  ⟨⟨[true,false,false,true,true,true],[],[false,true]⟩, ⟨[false,false,true,true,false,true],[],[true,true,false]⟩,
  45301884894609447220874782587488790180920837941517471048232880, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e584 : PadEdge :=
  ⟨⟨[true,false,false,true,true,true],[],[false,true]⟩, ⟨[false,false,true,true,false,true],[],[true,true]⟩,
  32679795511473301971684673791132542731697608795599477054908888, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,10)]⟩


private def e585 : PadEdge :=
  ⟨⟨[true,false,false,true,true,true],[],[false,true,true]⟩, ⟨[false,false,true,true,false,true],[],[true,true,false,true]⟩,
  19859332378752755343511950741368378143115793393811705723182248, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e586 : PadEdge :=
  ⟨⟨[true,false,false,true,true,true],[],[false,true,false,false]⟩, ⟨[true,false,false,true,true,true],[],[false,true,false]⟩,
  807746540414239148255710297095924600373359068755855684302144, [
  (.fR,11)]⟩


private def e587 : PadEdge :=
  ⟨⟨[true,false,false,true,true,true],[],[true,false,false,true]⟩, ⟨[false,false,true,true,false,true],[],[true,true,true,true,false]⟩,
  26594320714911600577660976379255228608350650976382007810526384, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e588 : PadEdge :=
  ⟨⟨[true,false,false,true,true,true],[],[true,false,true,true]⟩, ⟨[true,true,false,true,false,false],[],[true,false,false,true]⟩,
  82778579867800861436758192196973567564462976486965994454300936, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,12)]⟩


private def e589 : PadEdge :=
  ⟨⟨[true,false,false,true,true,true],[],[true,false,false,true,true]⟩, ⟨[true,true,false,true,false,false],[],[false,true,true,true,false]⟩,
  13928075275378856315628888745003646612690852133113096980468160, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e590 : PadEdge :=
  ⟨⟨[true,false,false,true,true,true],[],[true,false,true,true,false]⟩, ⟨[true,false,false,true,true,true],[],[true,false,true,true]⟩,
  18078349707669512659295149743663051490706565303679499313958440, [
  (.fR,12)]⟩


private def e591 : PadEdge :=
  ⟨⟨[true,false,false,true,true,true],[],[true,false,true,true,false]⟩, ⟨[true,true,false,true,false,false],[],[true,false,false,true,false]⟩,
  307816244622048081075390271432268185032688872908056293908336, [
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e592 : PadEdge :=
  ⟨⟨[true,false,false,true,true,true],[],[true,false,true,true,true]⟩, ⟨[false,true,false,true,true,true],[],[false,true,true,true]⟩,
  8156771018493416057471320339373734672740771086806053328053448, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,14),(.fR,13),(.fR,12)]⟩


private def e593 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[true]⟩, ⟨[false,false,true,true,true,false],[],[true]⟩,
  47392838147546071167347280403680436568174038122982768060652568, [
  (.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,9)]⟩


private def e594 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[false,true,false]⟩, ⟨[true,false,true,false,false,false],[],[false,true]⟩,
  48010587369105487452637795283259660857512994506947261757572783, [
  (.fR,10)]⟩


private def e595 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[false,false,false,true]⟩, ⟨[false,false,true,true,true,false],[],[false,false,false,true]⟩,
  972801946017368264177722419503589870671847497975323232035800, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,12)]⟩


private def e596 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[false,false,true,true]⟩, ⟨[true,true,false,true,false,true],[],[false,true,false,false,false]⟩,
  13735013375236721509512385687239510155363249859157262876730248, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),
  (.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e597 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[false,true,false,true]⟩, ⟨[false,false,true,true,true,false],[],[false,true,false,false,false]⟩,
  6999769064634241294748608116508524034922557913305746349061208, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e598 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[false,true,true,true]⟩, ⟨[false,false,true,true,true,false],[],[false,true,false,true,true]⟩,
  14482646269081505495017849441583994511677188269715508918945736, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e599 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[true,false,false,true]⟩, ⟨[false,false,true,true,true,false],[],[false,true,true,true,false]⟩,
  19846155010360440838015455224819967074544632156953274406158088, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e600 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[true,false,true,true]⟩, ⟨[false,false,true,true,true,false],[],[true,false,false,false,true]⟩,
  10365763177617165257837657419923694374415895726684798750458376, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def chunk5 : List PadEdge := [
  e581,e582,e583,e584,e585,e586,e587,e588,e589,e590,e591,e592,e593,e594,e595,e596,e597,e598,e599,e600]

private theorem valid_chunk5 : chunk5.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk5 : chunk5.all (goodShape 6 0) = true := by decide

private def e601 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[false,false,false,true,false]⟩, ⟨[false,false,true,true,true,false],[],[false,false,false,true,false]⟩,
  4895748376074944466446974442877137856149327345378686456956056, [
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e602 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[false,false,false,true,true]⟩, ⟨[true,true,false,true,false,true],[],[false,false,true,false]⟩,
  26312845435547472735259330821689675139576243309987730358697928, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13),(.fR,12)]⟩


private def e603 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[false,false,true,true,false]⟩, ⟨[true,false,true,false,false,false],[],[false,false,true,true]⟩,
  10982650393929191046801882618000094223265443705857961318897496, [
  (.fR,12)]⟩


private def e604 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[false,false,true,true,false]⟩, ⟨[false,false,true,true,true,false],[],[false,false,true,false,true]⟩,
  807746540414239148255710297095924600373359068755855684302144, [
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e605 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[false,false,true,true,true]⟩, ⟨[false,false,true,false,true,false],[],[false,true,false,false,true]⟩,
  12327444162672375773189076023671014551611410552417096988244688, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,14),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),
  (.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e606 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[false,true,true,true,true]⟩, ⟨[false,false,true,false,true,false],[],[false,true,true,true,true]⟩,
  11422029887633712924277410437818660169489251459499434791528808, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),
  (.t1,1),(.l2,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,15),(.fR,14),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),
  (.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),
  (.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e607 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[true,false,false,true,true]⟩, ⟨[true,true,false,true,false,true],[],[true,false,true,true,false]⟩,
  217963807301315505633231817622984221885004675702452782839424, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e608 : PadEdge :=
  ⟨⟨[true,false,true,false,false,false],[],[true,false,false,true,true]⟩, ⟨[true,true,false,true,false,true],[],[true,false,true,true]⟩,
  9637246884787610016681729947448760345868017035031251021145152, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13),(.fR,12)]⟩


private def e609 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[false]⟩, ⟨[true,false,true,false,false,true],[],[]⟩,
  9007469422452321242537094261438758264729101558091646159151168, [
  (.fR,8)]⟩


private def e610 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[true,false,false]⟩, ⟨[true,false,true,false,false,true],[],[true,false]⟩,
  7722067041902592946499330881960390989035695808567979426814624, [
  (.fR,10)]⟩


private def e611 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[true,true,false]⟩, ⟨[true,false,true,false,false,true],[],[true,true]⟩,
  5939554582378981948959898537441294422766618487208087176781401, [
  (.fR,10)]⟩


private def e612 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[true,true,true]⟩, ⟨[false,false,true,true,true,true],[],[false,false,true,true]⟩,
  167224021374426735539968655017190350445670194145356606416952, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e613 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[false,false,true,false]⟩, ⟨[true,false,true,false,false,true],[],[false,false,true]⟩,
  8448122794519908119938143279540231435778234639140286030088772, [
  (.fR,11)]⟩


private def e614 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[false,true,false,false]⟩, ⟨[true,false,true,false,false,true],[],[false,true]⟩,
  807746540414239148255710297095924600373359068755855684302144, [
  (.fR,11),(.fR,10)]⟩


private def e615 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[false,true,true,true]⟩, ⟨[true,true,false,true,true,false],[],[true,true,false,false,true]⟩,
  7696221527494015327241767864403074728383046850549206690425496, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e616 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[true,false,true,true]⟩, ⟨[false,false,true,true,true,true],[],[false,false,false,false,true]⟩,
  20281948326287282788156679886647297795755625851248271636833592, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e617 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[true,true,true,true]⟩, ⟨[true,false,false,true,false,false],[],[false,true,false,false,true]⟩,
  52466368268082961119344736821113429768681635386198329924695576, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,13),
  (.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0),(.fR,13)]⟩


private def e618 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[false,false,true,true,true]⟩, ⟨[false,true,false,true,false,false],[],[false,true,true,true,false]⟩,
  13157895776095515580617501995484646979310004903878968082247120, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),
  (.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),
  (.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,14),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),
  (.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e619 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[true,false,false,true,true]⟩, ⟨[true,true,false,true,true,false],[],[true,true,true,true,false]⟩,
  9066146853151692370067707991767747707113184606321965868462224, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e620 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[true,true,false,false,true]⟩, ⟨[false,false,true,true,true,true],[],[false,false,false,true,true]⟩,
  4290827751110909697736162286294844325799206760528515413290328, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.fR,13)]⟩


private def chunk6 : List PadEdge := [
  e601,e602,e603,e604,e605,e606,e607,e608,e609,e610,e611,e612,e613,e614,e615,e616,e617,e618,e619,e620]

private theorem valid_chunk6 : chunk6.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk6 : chunk6.all (goodShape 6 0) = true := by decide

private def e621 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[true,true,false,true,true]⟩, ⟨[false,true,false,true,false,false],[],[true,true,true,false,true]⟩,
  40139070385406844639149579678308127155421502342545281546016, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),
  (.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),
  (.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),
  (.t0,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,14),(.tR,13),
  (.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,14),(.fR,13)]⟩


private def e622 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[true,true,true,true,false]⟩, ⟨[true,false,true,false,false,true],[],[true,true,true,true]⟩,
  6267359625252351651542351112825828755311813896313412480807216, [
  (.fR,12)]⟩


private def e623 : PadEdge :=
  ⟨⟨[true,false,true,false,false,true],[],[true,true,true,true,true]⟩, ⟨[false,false,true,false,true,true],[],[false,false,true,true,true]⟩,
  3028050643566466988685015591227343602273613607506004915761480, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),
  (.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,15),(.f2,14),(.t1,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),
  (.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,15),(.fR,14),(.fR,13),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,13)]⟩


private def e624 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[true]⟩, ⟨[true,false,false,true,false,true],[],[false,true,true]⟩,
  692415041585917991172901759256721313615320470297598866157412952, [
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),
  (.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e625 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[false,true]⟩, ⟨[true,false,false,true,false,true],[],[false,true]⟩,
  128386079338833786493872354334975565234254405183107640113724864, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,10),(.tR,9),(.f2,8),
  (.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e626 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[true,false]⟩, ⟨[false,false,false,false,true,true],[],[true,true,true]⟩,
  62111556594280959217902390422032056769707438761049392671408872, [
  (.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),
  (.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),
  (.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e627 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[false,true,true]⟩, ⟨[true,false,false,true,false,true],[],[false,true]⟩,
  28713579435825919239977259869786999164713186628630990446128536, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),
  (.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.fR,9),
  (.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0)]⟩


private def e628 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[true,true,false]⟩, ⟨[true,false,true,false,true,false],[],[true,true]⟩,
  21062817730277084705501062160331717978405552498397360596586887, [
  (.fR,10)]⟩


private def e629 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[false,true,false,true]⟩, ⟨[false,false,false,false,true,true],[],[true,true]⟩,
  9329903576636033560513366780264793809259313808667799361775680, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,12),
  (.fR,11),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,9),
  (.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e630 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[false,true,false,true]⟩, ⟨[true,false,false,true,false,true],[],[false,true]⟩,
  16903106511362253551276465657805643160028354680228350428342448, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,12),
  (.fR,11),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,9),
  (.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0)]⟩


private def e631 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[true,false,true,true]⟩, ⟨[false,false,false,false,true,true],[],[true,true]⟩,
  12197930173988454196600713534786952566587767736773220986762656, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,12),
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,12),
  (.fR,11),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e632 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[false,false,true,false,false]⟩, ⟨[true,false,true,false,true,false],[],[false,false,true,false]⟩,
  8448122794519908119938143279540231435778234639140286030088772, [
  (.fR,12)]⟩


private def e633 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[false,false,true,false,false]⟩, ⟨[true,false,true,false,true,false],[],[false,false,true]⟩,
  22728664988049553445566657025033886841979329513764305808538956, [
  (.fR,12),(.fR,11)]⟩


private def e634 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[false,false,true,true,false]⟩, ⟨[true,false,true,false,true,false],[],[false,false,true,true]⟩,
  8541929172142089956999342369242106843313758221728125969905528, [
  (.fR,12)]⟩


private def e635 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[false,true,false,false,true]⟩, ⟨[true,true,false,true,true,true],[],[true,true,false,true,true]⟩,
  12122965700701478420272251515001757086199395384625589874475896, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0)]⟩


private def e636 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[true,false,true,true,true]⟩, ⟨[true,false,false,true,false,true],[],[false,true]⟩,
  559714641265606692498668207621660792666452389296312197163552, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.fR,14),(.fR,13),(.fR,12),(.fR,11),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0)]⟩


private def e637 : PadEdge :=
  ⟨⟨[true,false,true,false,true,false],[],[true,true,true,true,true]⟩, ⟨[false,true,false,true,false,true],[],[true,false,false,true,true]⟩,
  2719867031292492993358878749199102481953276182446324495371560, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,15),(.f2,14),(.f1,13),(.t0,12),(.f1,11),(.f0,10),(.t0,9),
  (.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,15),(.tR,14),(.t2,13),(.t2,12),
  (.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,15),
  (.t2,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,15),(.f2,14),(.t1,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),
  (.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,16),(.fR,15),(.fR,14),(.fR,13)]⟩


private def e638 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[]⟩, ⟨[true,true,true,false,false,true],[],[]⟩,
  36860632387737112659598226758642746652317325939772166928499304, [
  (.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0)]⟩


private def e639 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[true]⟩, ⟨[true,true,true,false,false,true],[],[]⟩,
  1095512769814982211596059221959881279883094375060950833840104, [
  (.tR,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.f2,6),
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e640 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[true,true]⟩, ⟨[false,false,false,true,false,false],[],[false,false,false,true]⟩,
  41530493435641377935532054066279807046945790701898817721009656, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),
  (.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),
  (.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),
  (.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def chunk7 : List PadEdge := [
  e621,e622,e623,e624,e625,e626,e627,e628,e629,e630,e631,e632,e633,e634,e635,e636,e637,e638,e639,e640]

private theorem valid_chunk7 : chunk7.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk7 : chunk7.all (goodShape 6 0) = true := by decide

private def e641 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[false,true,false]⟩, ⟨[true,false,true,false,true,true],[],[false,true]⟩,
  40224364336765307577256446230803046286941019540977649967011348, [
  (.fR,10)]⟩


private def e642 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[true,true,false]⟩, ⟨[true,false,true,false,true,true],[],[true,true]⟩,
  8368156158402774147222890051261251088733578739680005217404216, [
  (.fR,10)]⟩


private def e643 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[false,false,false,true]⟩, ⟨[false,true,false,false,false,false],[],[true,false,false,true]⟩,
  6541016381222239706975382360496420247645822769488772359738168, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12)]⟩


private def e644 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[false,true,true,true]⟩, ⟨[false,true,true,false,true,false],[],[true,true,true,true,true]⟩,
  973048669833191079710442171189696302997273675275720046250264, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,13)]⟩


private def e645 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[false,false,false,true,false]⟩, ⟨[true,false,true,false,true,true],[],[false,false,false,true]⟩,
  1532874121143365318317070905881130068872274003941267118421168, [
  (.fR,12)]⟩


private def e646 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[false,false,true,true,false]⟩, ⟨[true,false,true,false,true,true],[],[false,false,true,true]⟩,
  13325157626955767556296226868648628827205792131510720725494312, [
  (.fR,12)]⟩


private def e647 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[false,true,false,true,true]⟩, ⟨[false,true,true,false,true,false],[],[true,true,true,false]⟩,
  32402961232905018828763068891470387562646715754987489020276888, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0),(.fR,13),(.fR,12)]⟩


private def e648 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[true,false,false,false,true]⟩, ⟨[false,true,false,false,false,false],[],[true,true,true,false,true]⟩,
  15898715538574898794407453650848974013938645853562119030319896, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,13)]⟩


private def e649 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[true,false,false,true,true]⟩, ⟨[false,false,true,true,false,false],[],[true,true,true]⟩,
  1882186989403211102382634976122912065805155232610947161564472, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),
  (.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e650 : PadEdge :=
  ⟨⟨[true,false,true,false,true,true],[],[true,true,true,true,false]⟩, ⟨[true,false,true,false,true,true],[],[true,true,true,true]⟩,
  28889585705723169113210134120704144325342982651152017875323320, [
  (.fR,12)]⟩


private def e651 : PadEdge :=
  ⟨⟨[true,false,true,true,false,false],[],[]⟩, ⟨[true,true,true,false,false,true],[],[]⟩,
  98046296888262266533095831724175561560043726891346006876364016, [
  (.fR,7),(.fR,6),(.fR,5),(.tR,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),
  (.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e652 : PadEdge :=
  ⟨⟨[true,false,true,true,false,false],[],[false]⟩, ⟨[true,true,true,false,false,true],[],[]⟩,
  188842470557961463409963085331973361904893095821177815350632, [
  (.fR,8),(.fR,7),(.fR,6),(.fR,5),(.tR,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,5),(.f2,4),(.f1,3),(.t0,2),
  (.f1,1),(.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e653 : PadEdge :=
  ⟨⟨[true,false,true,true,false,false],[],[false,true]⟩, ⟨[false,true,false,false,false,true],[],[false,true]⟩,
  218163483869797225630029252565460034268247104251112851151190016, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,10)]⟩


private def e654 : PadEdge :=
  ⟨⟨[true,false,true,true,false,false],[],[true,false]⟩, ⟨[false,true,false,false,false,true],[],[true,false]⟩,
  123402037082938868469743659384081197227761273495186310680549560, [
  (.fR,9),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e655 : PadEdge :=
  ⟨⟨[true,false,true,true,false,false],[],[false,true,false,false]⟩, ⟨[true,false,true,true,false,false],[],[false,true,false]⟩,
  15958094952134216818318246824272222047098846579426486199235744, [
  (.fR,11)]⟩


private def e656 : PadEdge :=
  ⟨⟨[true,false,true,true,false,false],[],[false,true,false,true]⟩, ⟨[false,true,false,false,false,true],[],[false,true,false,false]⟩,
  26276357521265519012074068547421399398491387131065303314822032, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12)]⟩


private def e657 : PadEdge :=
  ⟨⟨[true,false,true,true,false,false],[],[true,false,true,true]⟩, ⟨[false,true,true,false,true,true],[],[true,true,true,false,false]⟩,
  22964863240633246331927355340723360275145317666257009487392392, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12),
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e658 : PadEdge :=
  ⟨⟨[true,false,true,true,false,false],[],[true,true,true,true]⟩, ⟨[false,true,false,false,false,true],[],[true,false,true,true,true]⟩,
  1556961473718691057603361626140288047374248219209011575092888, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e659 : PadEdge :=
  ⟨⟨[true,false,true,true,false,false],[],[false,false,true,true,true]⟩, ⟨[false,false,false,true,false,false],[],[true,true,false,true,true]⟩,
  3814532301220226417386202349009259444372472477880377072897248, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),
  (.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,14),(.fR,13)]⟩


private def e660 : PadEdge :=
  ⟨⟨[true,false,true,true,false,false],[],[false,true,false,false,true]⟩, ⟨[false,true,false,false,false,true],[],[false,false,true,true,true]⟩,
  10795801542712111970048094290864311220579990838601057980988216, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,13)]⟩


private def chunk8 : List PadEdge := [
  e641,e642,e643,e644,e645,e646,e647,e648,e649,e650,e651,e652,e653,e654,e655,e656,e657,e658,e659,e660]

private theorem valid_chunk8 : chunk8.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk8 : chunk8.all (goodShape 6 0) = true := by decide

private def e661 : PadEdge :=
  ⟨⟨[true,false,true,true,false,false],[],[false,true,false,false,true]⟩, ⟨[true,false,false,false,false,true],[],[true,true,true,true,true]⟩,
  9395646203914550807003835917459379002299063516823378519570592, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),
  (.l2,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),
  (.f2,1),(.l1,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),
  (.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),
  (.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),
  (.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),
  (.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),
  (.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e662 : PadEdge :=
  ⟨⟨[true,false,true,true,false,false],[],[false,true,true,true,false]⟩, ⟨[true,false,true,true,false,false],[],[false,true,true,true]⟩,
  4711393614004759448117908787423121172373560341623113863909488, [
  (.fR,12)]⟩


private def e663 : PadEdge :=
  ⟨⟨[true,false,true,true,false,true],[],[true,false]⟩, ⟨[false,true,false,false,true,false],[],[false,false]⟩,
  92679626937068469772403036959951366382671199406927084848396800, [
  (.fR,9),(.tR,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e664 : PadEdge :=
  ⟨⟨[true,false,true,true,false,true],[],[true,true]⟩, ⟨[true,true,true,false,true,true],[],[false,true,false]⟩,
  49670810863495574256544714099986097505773174691267447951145304, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),
  (.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e665 : PadEdge :=
  ⟨⟨[true,false,true,true,false,true],[],[false,true,true]⟩, ⟨[false,false,false,true,false,true],[],[false,true,false,true]⟩,
  25132815606645177658238190057892289698112422704007217870060656, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),
  (.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),
  (.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e666 : PadEdge :=
  ⟨⟨[true,false,true,true,false,true],[],[false,false,true,true]⟩, ⟨[false,false,false,true,false,true],[],[false,true,false]⟩,
  4049911844864532822334519431080601601417296150385957224851760, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),
  (.f2,11),(.t1,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12),
  (.fR,11),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,9),
  (.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e667 : PadEdge :=
  ⟨⟨[true,false,true,true,false,true],[],[false,true,true,true]⟩, ⟨[false,true,true,true,false,false],[],[false,true,false,true,true]⟩,
  9264883304786442579792339117049165747306200553175099029893864, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,13)]⟩


private def e668 : PadEdge :=
  ⟨⟨[true,false,true,true,false,true],[],[true,false,false,true]⟩, ⟨[false,true,true,true,false,false],[],[false,true,true,true,true]⟩,
  7672756007934218452212734157177127325036370783183098467247256, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e669 : PadEdge :=
  ⟨⟨[true,false,true,true,false,true],[],[true,false,true,true]⟩, ⟨[false,true,false,false,true,false],[],[false,false,false,false,true]⟩,
  6079458988993092091119057943675426401068214691395029342967832, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e670 : PadEdge :=
  ⟨⟨[true,false,true,true,false,true],[],[true,true,false,false]⟩, ⟨[true,false,true,true,false,true],[],[true,true,false]⟩,
  24613330161601577819147522305016225109709633705412844549982656, [
  (.fR,11)]⟩


private def e671 : PadEdge :=
  ⟨⟨[true,false,true,true,false,true],[],[true,true,false,true,true]⟩, ⟨[true,true,true,false,true,true],[],[false,false,true,true,true]⟩,
  2079642173389646001603791991292095391851233506368920084892760, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e672 : PadEdge :=
  ⟨⟨[true,false,true,true,false,true],[],[true,true,true,false,true]⟩, ⟨[false,true,false,false,true,false],[],[false,false,true,true]⟩,
  17252299634038313802127186415989587775467129601237116984972024, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,13),(.fR,12)]⟩


private def e673 : PadEdge :=
  ⟨⟨[true,false,true,true,false,true],[],[true,true,true,true,false]⟩, ⟨[true,false,true,true,false,true],[],[true,true,true,true]⟩,
  5503248063560632821096807430146840149234706433268561633481968, [
  (.fR,12)]⟩


private def e674 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[true]⟩, ⟨[true,true,true,true,false,false],[],[true]⟩,
  36797451009189343503678128428584670618869661988539513513997760, [
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),
  (.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e675 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[true]⟩, ⟨[false,true,true,true,false,true],[],[true,false]⟩,
  68628527883740305765305934773305675284762116579930114955434360, [
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),
  (.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),
  (.t2,1),(.l2,0)]⟩


private def e676 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[false,true]⟩, ⟨[true,true,true,true,false,false],[],[false]⟩,
  5001883320804304539453605193217135931769245959104281955311816, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.f2,8),
  (.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,9)]⟩


private def e677 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[false,false,true]⟩, ⟨[false,false,true,true,true,false],[],[true,true,true,false,true]⟩,
  55944899269735367742066851122768604825476323810562996845515776, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,11),(.tR,10),
  (.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),
  (.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),
  (.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),
  (.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e678 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[true,true,true]⟩, ⟨[true,true,true,true,false,false],[],[true,false,false,true]⟩,
  29721319816290944583846694885988598256591717645335304831911480, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e679 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[true,true,true]⟩, ⟨[false,true,true,true,false,true],[],[false,true,true,true,false]⟩,
  14106568092845648738885598889514968700701291737362769115277096, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),
  (.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e680 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[false,false,false,true]⟩, ⟨[false,false,true,true,true,false],[],[true,true,true]⟩,
  27892948402000050236809109889395254766109418100211757202428976, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12),
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,11),(.fR,10),
  (.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),
  (.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,11)]⟩


private def chunk9 : List PadEdge := [
  e661,e662,e663,e664,e665,e666,e667,e668,e669,e670,e671,e672,e673,e674,e675,e676,e677,e678,e679,e680]

private theorem valid_chunk9 : chunk9.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk9 : chunk9.all (goodShape 6 0) = true := by decide

private def e681 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[false,false,true,false]⟩, ⟨[true,false,true,true,true,false],[],[false,false,true]⟩,
  16896245589039816239876286559080462871556469278280572060177544, [
  (.fR,11)]⟩


private def e682 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[false,false,true,true]⟩, ⟨[false,true,true,false,false,false],[],[true,false,false,true]⟩,
  20923021098727960768715899538348683677493386788562240235310216, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),
  (.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12),
  (.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),
  (.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),
  (.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),
  (.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),
  (.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),
  (.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e683 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[false,true,true,true]⟩, ⟨[true,true,true,true,false,false],[],[false,false,false,false,true]⟩,
  16563751521438134920845080992780981680736683189783110146244856, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e684 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[true,true,true,true]⟩, ⟨[true,true,true,true,false,false],[],[true,false,false,true,true]⟩,
  2876283964423916014727854709177424987620890091854452420770448, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e685 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[false,false,true,true,true]⟩, ⟨[false,false,true,true,true,false],[],[true,true,true,false]⟩,
  2761204672182499918395332552118059192474017355139187283708144, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),
  (.t2,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),
  (.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,14),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),
  (.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e686 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[true,false,false,true,true]⟩, ⟨[true,true,true,true,false,false],[],[false,false,true,true]⟩,
  8652648835275442548170137129238734737485227477773932236116592, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.fR,13),(.fR,12)]⟩


private def e687 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[true,false,true,true,false]⟩, ⟨[true,false,true,true,true,false],[],[true,false,true,true]⟩,
  217963807301315505633231817622984221885004675702452782839424, [
  (.fR,12)]⟩


private def e688 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[true,true,false,true,true]⟩, ⟨[true,true,true,true,false,false],[],[false,true,true,true,true]⟩,
  3065420301754937508406583697733339191966533272149239194681864, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e689 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[true,true,true,false,true]⟩, ⟨[true,true,true,true,false,false],[],[true,false,false,true]⟩,
  23003066178717751736169581887986117033956172801649489313296032, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,13),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0)]⟩


private def e690 : PadEdge :=
  ⟨⟨[true,false,true,true,true,false],[],[true,true,true,true,false]⟩, ⟨[true,true,true,true,false,false],[],[true,false,false,true,true]⟩,
  8494535890989458299646640733143384266294025660000152988155752, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e691 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[true]⟩, ⟨[false,true,true,true,true,false],[],[true]⟩,
  39872032130129583396271938746022164207936956161454734144004640, [
  (.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),
  (.l2,0)]⟩


private def e692 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[true]⟩, ⟨[true,false,true,false,true,false],[],[true]⟩,
  826573073015893048930697732193255468847650674421672517077689712, [
  (.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),
  (.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),
  (.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e693 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[false,true]⟩, ⟨[false,true,false,false,true,true],[],[true,true,false]⟩,
  103624336474135422630714652511268366823061629898915804050238715, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e694 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[true,true]⟩, ⟨[true,true,true,true,false,true],[],[true,true,false]⟩,
  1194521075527244417656719196378393645731268640096301611692816, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),
  (.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e695 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[true,true]⟩, ⟨[true,true,true,true,false,true],[],[true,true]⟩,
  1641615746210061345449278874460737760676143378936548291141656, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),
  (.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10)]⟩


private def e696 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[false,true,false]⟩, ⟨[false,true,false,false,true,true],[],[true,true,false]⟩,
  41258883459609349281954728344167759625865538938860107181280445, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e697 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[false,true,true]⟩, ⟨[false,true,false,false,true,true],[],[true,true,false,true]⟩,
  9515257331852828408080459808120452028232787408149190175716792, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e698 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[false,false,true,false]⟩, ⟨[true,false,true,true,true,true],[],[false,false,true]⟩,
  12922288894771474888552695114531687484172099371743326068280996, [
  (.fR,11)]⟩


private def e699 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[false,true,false,true]⟩, ⟨[false,true,false,false,true,true],[],[true,true,false,false,false]⟩,
  6721604379861092181724532739985214677713998783762519470478200, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e700 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[false,true,true,true]⟩, ⟨[true,true,true,true,false,true],[],[false,true,false,false,true]⟩,
  7381569116673285492967346626767462189844144880298937132027600, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def chunk10 : List PadEdge := [
  e681,e682,e683,e684,e685,e686,e687,e688,e689,e690,e691,e692,e693,e694,e695,e696,e697,e698,e699,e700]

private theorem valid_chunk10 : chunk10.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk10 : chunk10.all (goodShape 6 0) = true := by decide

private def e701 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[true,false,false,true]⟩, ⟨[false,true,false,false,true,true],[],[true,true,true,true,false]⟩,
  1655565303574872577683222361693192070163052817364927627042064, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e702 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[true,false,false,true]⟩, ⟨[false,true,false,false,true,true],[],[true,true,true,true]⟩,
  41719355183788224356945464122688881134649002388272392366852608, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,12)]⟩


private def e703 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[true,true,true,true]⟩, ⟨[true,true,true,true,false,true],[],[true,true,false,true,true]⟩,
  16923210153824036233244449787523597278830396289006192606842320, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e704 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[false,false,false,false,true]⟩, ⟨[false,true,false,false,true,true],[],[true,false,false,false,true]⟩,
  13745611866641682977104226849592392499732839965183923710266592, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,13)]⟩


private def e705 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[false,false,false,true,false]⟩, ⟨[true,false,true,true,true,true],[],[false,false,false,true]⟩,
  50747811188068057705004190599079189768409318684787801617672, [
  (.fR,12)]⟩


private def e706 : PadEdge :=
  ⟨⟨[true,false,true,true,true,true],[],[true,false,false,true,true]⟩, ⟨[true,true,true,true,false,true],[],[false,true,true,true,false]⟩,
  14273652520170922343636712358122444994418125876392362318811576, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e707 : PadEdge :=
  ⟨⟨[true,true,false,false,false,false],[],[false,true,false]⟩, ⟨[false,true,false,true,false,false],[],[false,true,false]⟩,
  5635375267126883632377590839100402409373287915799691294881672, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e708 : PadEdge :=
  ⟨⟨[true,true,false,false,false,false],[],[false,true,true]⟩, ⟨[false,true,false,true,false,false],[],[false,true,false,true]⟩,
  3904445204746443412344636066862745559616850211002957576971816, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e709 : PadEdge :=
  ⟨⟨[true,true,false,false,false,false],[],[false,true,false,true]⟩, ⟨[false,true,false,true,false,false],[],[false,true,false,false]⟩,
  24709478544853751418068483760210816084056926300842809251301688, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12)]⟩


private def e710 : PadEdge :=
  ⟨⟨[true,true,false,false,false,false],[],[true,false,false,true]⟩, ⟨[false,true,false,true,false,false],[],[false,true,true,true,false]⟩,
  1856149696209806622370396425487982155324866222541296319540448, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e711 : PadEdge :=
  ⟨⟨[true,true,false,false,false,false],[],[true,false,false,true]⟩, ⟨[false,true,false,true,false,false],[],[false,true,true,true]⟩,
  27348994826549641563869676101596491325249293907450823695645432, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12)]⟩


private def e712 : PadEdge :=
  ⟨⟨[true,true,false,false,false,false],[],[false,true,true,true,false]⟩, ⟨[false,true,false,true,false,false],[],[false,true,false,true,true]⟩,
  15014045472305322202987898420972629134634871126420264401787568, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e713 : PadEdge :=
  ⟨⟨[true,true,false,false,false,false],[],[false,true,true,true,true]⟩, ⟨[false,false,false,true,true,true],[],[false,false,false,true,false]⟩,
  50747811188068057705004190599079189768409318684787801617672, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),
  (.t2,1),(.l2,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),
  (.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,15),(.fR,14),(.fR,13)]⟩


private def e714 : PadEdge :=
  ⟨⟨[true,true,false,false,false,true],[],[false]⟩, ⟨[true,true,false,false,false,true],[],[]⟩,
  27540039896798475420446677879496328660108380591402630971920424, [
  (.fR,8)]⟩


private def e715 : PadEdge :=
  ⟨⟨[true,true,false,false,false,true],[],[false,true]⟩, ⟨[true,true,true,true,true,true],[],[true,true]⟩,
  25837190968271186838570806261094829569804801480732795269633580, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),
  (.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e716 : PadEdge :=
  ⟨⟨[true,true,false,false,false,true],[],[true,false]⟩, ⟨[true,true,false,false,false,true],[],[true]⟩,
  34310325650812535588381636653965160116308914773940019884964152, [
  (.fR,9)]⟩


private def e717 : PadEdge :=
  ⟨⟨[true,true,false,false,false,true],[],[false,true,false]⟩, ⟨[true,true,true,true,true,true],[],[true,true]⟩,
  144730174852754970947319425321142801892125441839226056886692, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e718 : PadEdge :=
  ⟨⟨[true,true,false,false,false,true],[],[true,true,true]⟩, ⟨[false,true,false,true,false,true],[],[false,false,true,true]⟩,
  31098319148974739082190135849759677200444163234974425982520152, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e719 : PadEdge :=
  ⟨⟨[true,true,false,false,false,true],[],[true,false,false,true]⟩, ⟨[true,true,true,true,true,true],[],[true,true,true,true]⟩,
  37825325511672038923303014315364724543544821351580463536834432, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12),
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e720 : PadEdge :=
  ⟨⟨[true,true,false,false,false,true],[],[true,true,true,false]⟩, ⟨[true,true,false,false,false,true],[],[true,true,true]⟩,
  2848594535536034555963153772247128681722022036825162064567888, [
  (.fR,11)]⟩


private def chunk11 : List PadEdge := [
  e701,e702,e703,e704,e705,e706,e707,e708,e709,e710,e711,e712,e713,e714,e715,e716,e717,e718,e719,e720]

private theorem valid_chunk11 : chunk11.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk11 : chunk11.all (goodShape 6 0) = true := by decide

def chunks3 : List (List PadEdge) := [
  chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11]

theorem valid3 : chunks3.flatten.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by
  simp only [
    chunks3,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,valid_chunk0,
    valid_chunk1,valid_chunk2,valid_chunk3,valid_chunk4,valid_chunk5,valid_chunk6,valid_chunk7,valid_chunk8,
    valid_chunk9,valid_chunk10,valid_chunk11]

theorem shape3 : chunks3.flatten.all (goodShape 6 0) = true := by
  simp only [
    chunks3,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,shape_chunk0,
    shape_chunk1,shape_chunk2,shape_chunk3,shape_chunk4,shape_chunk5,shape_chunk6,shape_chunk7,shape_chunk8,
    shape_chunk9,shape_chunk10,shape_chunk11]

end LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes
