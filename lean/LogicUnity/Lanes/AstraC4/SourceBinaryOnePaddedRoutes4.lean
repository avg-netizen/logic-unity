import LogicUnity.Lanes.AstraC4.PaddedBitModel

/-! Group 4 of the fixed binary-one pad certificate. -/

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def e781 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true]⟩, ⟨[true,false,false,false,false,true],[],[true,false,true,true]⟩,
  4739680813523793212432457045443355297774890108189050060502936954125230, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),
  (.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),
  (.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e782 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,false,true]⟩, ⟨[false,true,false,true,true,false],[],[true,true,false,false]⟩,
  737067604718794646303315348992475447570150392906687722090050572918494, [
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e783 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true,false]⟩, ⟨[false,true,false,true,true,false],[],[true,true,true]⟩,
  683909197363789189286474667287566221325703630261964617826543954715104, [
  (.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e784 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true,true]⟩, ⟨[false,true,false,true,true,false],[],[true,true,true,true]⟩,
  362160478913136979857623050394504415647220585654138997552261138889724, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e785 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[false,true,true,true]⟩, ⟨[false,true,false,true,true,false],[],[true,false,false,true,true]⟩,
  97345053414269614843655058456724884453651736659640997971995667208076, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e786 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,false,false,false]⟩, ⟨[true,true,false,false,true,true],[],[true,false,false]⟩,
  7834437422342326791162614469040127594111489190562153327069272653436, [
  (.fR,11)]⟩


private def e787 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,false,false,false]⟩, ⟨[true,true,false,false,true,true],[],[true,false]⟩,
  689642596722661887036019439064947139936359259947491738135631162396808, [
  (.fR,11),(.fR,10)]⟩


private def e788 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true,false,false]⟩, ⟨[true,true,false,false,true,true],[],[true,true,false]⟩,
  150047451960565332531144968827815383566369777891288592454250704687138, [
  (.fR,11)]⟩


private def e789 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,true,false,true]⟩, ⟨[false,true,false,true,true,false],[],[true,true,true,false]⟩,
  455114852859616314067087870598758414679871004972477634051859778882926, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12)]⟩


private def e790 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[false,false,true,true,true]⟩, ⟨[false,true,true,true,false,false],[],[false,false,true,true,true]⟩,
  50294909115934527745470880097140181593978175012245736321085548811384, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),
  (.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.f2,10),
  (.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,14),(.f2,13),(.f1,12),
  (.f0,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,15),
  (.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,14),(.fR,13)]⟩


private def e791 : PadEdge :=
  ⟨⟨[true,true,false,false,true,true],[],[true,false,false,true,true]⟩, ⟨[true,false,false,false,false,true],[],[false,true,true,true,false]⟩,
  554929073260276769933410436724058360916577441253125751059708464635386, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e792 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[]⟩, ⟨[false,true,false,true,true,true],[],[false]⟩,
  19503734413537696131168172712088282545703972223122284884032123873453828, [
  (.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e793 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[]⟩, ⟨[false,true,false,true,true,true],[],[]⟩,
  689965859708238951368630479336558262293904932049598522945732437491206, [
  (.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8)]⟩


private def e794 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true]⟩, ⟨[false,true,false,true,true,true],[],[false,true]⟩,
  1922484558158654110554106333987529798119443949254805011366118232562840, [
  (.tR,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e795 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false,false]⟩, ⟨[true,true,false,true,false,false],[],[false]⟩,
  900510382750346954561075634113226350358932404495105553960994227079054, [
  (.fR,9)]⟩


private def e796 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,true]⟩, ⟨[false,true,false,true,true,true],[],[false,true,true]⟩,
  819928838439299557753755001204812257835701069086317568738440811751370, [
  (.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e797 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false,true,false]⟩, ⟨[true,true,false,true,false,false],[],[false,true]⟩,
  69388116022492919123159721408254635096462407102352660043202653699880, [
  (.fR,10)]⟩


private def e798 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,true,true]⟩, ⟨[false,false,false,false,false,true],[],[true,false,false,true,true]⟩,
  173810180290641901226603433470239477710641743277816899189709648654850, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),
  (.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e799 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,false,false,true]⟩, ⟨[false,true,false,true,true,true],[],[false,false,true,true,false]⟩,
  590154323951894966803216262597935235890171393063325879773995848362476, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e800 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,true,false,true]⟩, ⟨[false,true,false,true,true,true],[],[false,true,true,false]⟩,
  99958517764783690772316333892775950440618577914620069732459404071162, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12)]⟩


private def chunk0 : List PadEdge := [
  e781,e782,e783,e784,e785,e786,e787,e788,e789,e790,e791,e792,e793,e794,e795,e796,e797,e798,e799,e800]

private theorem valid_chunk0 : chunk0.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk0 : chunk0.all (goodShape 6 0) = true := by decide

private def e801 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[false,true,false,true,true]⟩, ⟨[false,false,true,false,false,true],[],[true,false,true,true]⟩,
  547102687849386433778002187152309095043087546443668600210099525026890, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),
  (.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,13),(.fR,12)]⟩


private def e802 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,false,false,true,true]⟩, ⟨[true,false,false,false,true,false],[],[false,false,true,false,false]⟩,
  1308252788521480840794419189167623933299456036566600591542549378741090, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e803 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,false,true,true,false]⟩, ⟨[true,true,false,true,false,false],[],[true,false,true,true]⟩,
  709340779771915281874605831119657400094238848331091425890645915434060, [
  (.fR,12)]⟩


private def e804 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,false,true,true,true]⟩, ⟨[true,false,false,false,true,false],[],[false,false,true,true,true]⟩,
  186915885752276327947961118445675767904795295363675761037435236821396, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13)]⟩


private def e805 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,true,false,false,true]⟩, ⟨[true,false,false,false,true,false],[],[false,true,false,false,true]⟩,
  502783312323117665609844055193262974085371642305999436332015492641138, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,13)]⟩


private def e806 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,true,true,false,true]⟩, ⟨[false,true,false,true,true,true],[],[false,true,true,true,false]⟩,
  148370278717079093692837864867942385964197599323537614034141330316002, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13)]⟩


private def e807 : PadEdge :=
  ⟨⟨[true,true,false,true,false,false],[],[true,true,true,false,true]⟩, ⟨[false,true,false,true,true,true],[],[false,true,true,true]⟩,
  57513328378729258611104388914310695414601852072287890432435698367572, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,13),(.fR,12)]⟩


private def e808 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[]⟩, ⟨[true,false,false,false,true,true],[],[]⟩,
  1754407928586715811272794234877283106412842109441418796113280786711006, [
  (.tR,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),
  (.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,8)]⟩


private def e809 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[true]⟩, ⟨[true,false,false,false,true,true],[],[false,false]⟩,
  66450894562110101639153673271762999012158913541038655487715761089526, [
  (.tR,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),
  (.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10)]⟩


private def e810 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[true,false]⟩, ⟨[true,false,false,false,true,true],[],[false,false,false]⟩,
  686633992678522905429857580584327362583972287475960630265856538912958, [
  (.fR,9),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),
  (.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e811 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[false,false,true,false]⟩, ⟨[true,true,false,true,false,true],[],[false,false,true]⟩,
  71553198997446939626675561076010865953641327992524657440690962112696, [
  (.fR,11)]⟩


private def e812 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[false,true,true,false]⟩, ⟨[true,true,false,true,false,true],[],[false,true,true]⟩,
  361157268821495026581476895314847341784206377156230402932158133111562, [
  (.fR,11)]⟩


private def e813 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[true,false,false,false]⟩, ⟨[true,true,false,true,false,true],[],[true,false,false]⟩,
  53436549648224586060023489967588860064299370752143435651388812558356, [
  (.fR,11)]⟩


private def e814 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[true,false,false,true]⟩, ⟨[false,false,true,false,true,false],[],[false,false,true,false,false]⟩,
  186688831732610901838186394487401762071423531813980578001846734981874, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,12),
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12),
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e815 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[false,true,true,false,false]⟩, ⟨[true,true,false,true,false,true],[],[false,true,true]⟩,
  761334375781193728231538954397173808143788685466499303445586393615528, [
  (.fR,12),(.fR,11)]⟩


private def e816 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[true,false,false,true,true]⟩, ⟨[false,false,true,false,true,false],[],[false,false,true,false]⟩,
  61674740726372186058081519946075005635393332366561981672470686923686, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12)]⟩


private def e817 : PadEdge :=
  ⟨⟨[true,true,false,true,false,true],[],[true,false,true,true,false]⟩, ⟨[true,true,false,true,false,true],[],[true,false,true,true]⟩,
  148370278717079093692837864867942385964197599323537614034141330316002, [
  (.fR,12)]⟩


private def e818 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[false]⟩, ⟨[true,true,false,true,true,false],[],[]⟩,
  2734785786058273457939060281965245705421130301236376282599866416875236, [
  (.fR,8)]⟩


private def e819 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[false,false]⟩, ⟨[true,true,false,true,true,false],[],[]⟩,
  338452364250960165420018060062785880121453029911287926708422958886126, [
  (.fR,9),(.fR,8)]⟩


private def e820 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[true,false]⟩, ⟨[true,true,false,true,true,false],[],[true]⟩,
  366958909266186271716253431805180695419980888311292420238559685492518, [
  (.fR,9)]⟩


private def chunk1 : List PadEdge := [
  e801,e802,e803,e804,e805,e806,e807,e808,e809,e810,e811,e812,e813,e814,e815,e816,e817,e818,e819,e820]

private theorem valid_chunk1 : chunk1.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk1 : chunk1.all (goodShape 6 0) = true := by decide

private def e821 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[false,true,true,false]⟩, ⟨[true,true,false,true,true,false],[],[false,true,true]⟩,
  473801449340500353540401729826775635136669450221310532626113132836964, [
  (.fR,11)]⟩


private def e822 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[true,false,true,true]⟩, ⟨[true,true,false,false,false,false],[],[true,false,true,true,false]⟩,
  201885201680863288251559569480949319562800599040161124377030347876228, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,13),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,13)]⟩


private def e823 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[true,true,false,true]⟩, ⟨[false,false,false,false,true,false],[],[true,true,false,true]⟩,
  2076750519583696897027464361829737363927255318708979002443198198012, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,12),
  (.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e824 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[false,false,true,true,true]⟩, ⟨[true,true,true,true,true,false],[],[false,true,true,false,false]⟩,
  603482132837648993015762343405473800547706464971908500263131632267562, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),
  (.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),
  (.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),
  (.t1,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,14),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0)]⟩


private def e825 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[false,true,false,true,true]⟩, ⟨[true,true,false,false,false,false],[],[false,true,false,true,true]⟩,
  503072047939406157278678685510262233311794030369358768623628478344976, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),
  (.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),
  (.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e826 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[true,false,true,true,true]⟩, ⟨[true,true,false,false,false,false],[],[true,false,true,true]⟩,
  47080701672306591534872665112372968251327586746617897007623335694940, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),
  (.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),
  (.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,13),(.fR,12)]⟩


private def e827 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[true,true,true,false,false]⟩, ⟨[true,true,false,true,true,false],[],[true,true,true]⟩,
  108127640500812019830321956233989459142995041182756838806889112948168, [
  (.fR,12),(.fR,11)]⟩


private def e828 : PadEdge :=
  ⟨⟨[true,true,false,true,true,false],[],[true,true,true,false,true]⟩, ⟨[true,true,false,false,false,false],[],[true,true,true,false,true]⟩,
  151964686520051886417471072934479420814474033894691769117903184620024, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),
  (.l1,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),
  (.f1,1),(.l0,0)]⟩


private def e829 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true]⟩, ⟨[false,true,true,false,false,true],[],[true,false,false]⟩,
  166687225882688146529412441454011449142469234528794048410522341332384, [
  (.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e830 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true]⟩, ⟨[false,true,true,false,false,true],[],[true,false]⟩,
  36260174714798350794132641317707755684526337947626244486580367475702, [
  (.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,10)]⟩


private def e831 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[true,false]⟩, ⟨[true,true,false,true,true,true],[],[true]⟩,
  156594418796584487317232625143055587734125702093731600823254090261902, [
  (.fR,9)]⟩


private def e832 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true,true]⟩, ⟨[false,false,true,false,true,true],[],[true,false,false,true,false]⟩,
  3484123609427671018054642896976799956896974200726224542106988702016364, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),
  (.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),
  (.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e833 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[true,false,false]⟩, ⟨[true,true,false,true,true,true],[],[true]⟩,
  910881083854838884674617218439887378973645253894976788231127188248486, [
  (.fR,10),(.fR,9)]⟩


private def e834 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[true,false,true]⟩, ⟨[false,true,true,false,false,true],[],[true,true,false]⟩,
  68937976316594149875846907432234521609478845780235213752473043788808, [
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,11)]⟩


private def e835 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[true,true,true]⟩, ⟨[false,true,true,false,false,true],[],[true,true,true,true]⟩,
  1586699190378186250818658389724898219372965799881943566004047491272412, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e836 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,false,true,true]⟩, ⟨[true,false,false,true,false,false],[],[true,true,true,false]⟩,
  3025259267590944728374985258182396919004742606550478888349527948718776, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,13),
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e837 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true,true,false]⟩, ⟨[true,true,false,true,true,true],[],[false,true,true]⟩,
  377521043265745829803693045351152427367510242598505199641474593241726, [
  (.fR,11)]⟩


private def e838 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true,true,true]⟩, ⟨[false,false,true,false,true,true],[],[true,false,false,true,false]⟩,
  334699747962653679437380566343348401603030739418498930155820197333854, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,13),
  (.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,13),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),
  (.l1,0)]⟩


private def e839 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[true,false,true,true]⟩, ⟨[false,false,true,false,true,true],[],[true,false,true,true,true]⟩,
  134153482388661690583669885322501286719967614325690012528033191239872, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,13),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13)]⟩


private def e840 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,false,false,false,true]⟩, ⟨[true,false,false,true,false,false],[],[true,false,true,true,true]⟩,
  784170198624233333093425471446240574883977713837950761348621288868172, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0)]⟩


private def chunk2 : List PadEdge := [
  e821,e822,e823,e824,e825,e826,e827,e828,e829,e830,e831,e832,e833,e834,e835,e836,e837,e838,e839,e840]

private theorem valid_chunk2 : chunk2.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk2 : chunk2.all (goodShape 6 0) = true := by decide

private def e841 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,false,true,false,true]⟩, ⟨[false,true,true,false,false,true],[],[false,true,true,false]⟩,
  139185959430854682984459804239931545482440912176491564524548084080458, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12)]⟩


private def e842 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,false,true,true,false]⟩, ⟨[true,true,false,true,true,true],[],[false,false,true,true]⟩,
  2628780018984108768949898693677715416440279464098046983847942706676662, [
  (.fR,12)]⟩


private def e843 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true,false,false,true]⟩, ⟨[false,true,true,false,false,true],[],[false,true,true,true,true]⟩,
  31354572852381231883076284051427401289234023009831186727375209037604, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def e844 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true,false,true,true]⟩, ⟨[true,false,false,true,false,false],[],[true,true,true,true,true]⟩,
  406176856168382337172089610983870536202624627998151426805976888270454, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13)]⟩


private def e845 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[false,true,true,false,true]⟩, ⟨[false,true,true,false,false,true],[],[true,false,false,true]⟩,
  122749981403905183963911347861262444761557293980881897719535037763852, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12)]⟩


private def e846 : PadEdge :=
  ⟨⟨[true,true,false,true,true,true],[],[true,false,true,true,true]⟩, ⟨[false,false,true,false,true,true],[],[true,false,true,true,true]⟩,
  120350887616428377680415474492207040078304612193899988037568161790592, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,13)]⟩


private def e847 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,false]⟩, ⟨[true,true,true,false,false,false],[],[true]⟩,
  135151537198038019604532887749882482822232248001367796926795281981746, [
  (.fR,9)]⟩


private def e848 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,true]⟩, ⟨[false,false,true,true,false,false],[],[false,false,true,false]⟩,
  1678449269725277946102618569373290285868084778170333108578556860996772, [
  (.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),
  (.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),
  (.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),
  (.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e849 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[false,false,true]⟩, ⟨[true,false,false,true,false,true],[],[true,false,false,true]⟩,
  669796810371277567058479832645648088107110654605454105011364550849778, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,11),(.tR,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),
  (.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e850 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[false,true,true]⟩, ⟨[false,true,true,false,true,false],[],[false,false,false,true]⟩,
  74752221108613473641747868065728672239766966826780840094056619095004, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e851 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,true,false]⟩, ⟨[true,true,true,false,false,false],[],[true,true]⟩,
  1551810343424083776640088022305475765802428181785348100355250477142194, [
  (.fR,10)]⟩


private def e852 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,true,true]⟩, ⟨[false,true,true,false,true,false],[],[false,true,true,true]⟩,
  664974479369822276499193490276508026697849056991306043323355459044756, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e853 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[false,false,true,false]⟩, ⟨[true,true,true,false,false,false],[],[false,false,true]⟩,
  111743251457650965273747981900596706865722013782478574171760506627076, [
  (.fR,11)]⟩


private def e854 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,false,false,true]⟩, ⟨[false,true,true,false,true,false],[],[false,false,true,true,false]⟩,
  44549413632493060473530997911963765023079301678800364458062746236058, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e855 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,true,false,true]⟩, ⟨[false,true,true,false,true,false],[],[false,true,true,false,false]⟩,
  203833728034203137202646443078011541137765557043920606187229653256276, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e856 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,true,true,true]⟩, ⟨[false,false,false,false,false,false],[],[false,false,true,true,true]⟩,
  1305736285999663913669945730859196573671912510852530557713978307502060, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),
  (.t2,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),
  (.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,14),(.fR,13),(.tR,12),(.f2,11),(.f1,10),
  (.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,13)]⟩


private def e857 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,false,false,true,true]⟩, ⟨[false,false,false,false,true,true],[],[true,true,true,false,true]⟩,
  105954166355182204839585646636371818803189499908907039238191337610614, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13)]⟩


private def e858 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,false,true,true,true]⟩, ⟨[true,false,false,true,false,true],[],[true,true,true,true,true]⟩,
  1918217174942300040832488317060443069552568027382689390032050185109012, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13)]⟩


private def e859 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,true,false,false,false]⟩, ⟨[true,true,true,false,false,false],[],[true,true,false,false]⟩,
  235162777671402882268677715350234629631438990056838196882490871602160, [
  (.fR,12)]⟩


private def e860 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,true,false,true,true]⟩, ⟨[false,false,true,true,false,false],[],[false,false,false,true]⟩,
  199834305921364659090658229237931567890842589306659923814222509751932, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),
  (.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,14),(.fR,13),(.fR,12)]⟩


private def chunk3 : List PadEdge := [
  e841,e842,e843,e844,e845,e846,e847,e848,e849,e850,e851,e852,e853,e854,e855,e856,e857,e858,e859,e860]

private theorem valid_chunk3 : chunk3.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk3 : chunk3.all (goodShape 6 0) = true := by decide

private def e861 : PadEdge :=
  ⟨⟨[true,true,true,false,false,false],[],[true,true,true,true,false]⟩, ⟨[false,true,true,false,true,false],[],[false,true,true,true,true]⟩,
  34523753233904793233985826179741499005526924722642775285534083345084, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e862 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,true]⟩, ⟨[false,false,false,true,false,false],[],[false,false]⟩,
  246639037996165023485379288900768217580559210927455243627558473817778, [
  (.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,10),(.fR,9),(.tR,8),
  (.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e863 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,false]⟩, ⟨[true,true,true,false,false,true],[],[true]⟩,
  2971316973778088141481989330431433590918689167312301423674578487877060, [
  (.fR,9)]⟩


private def e864 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,true,true]⟩, ⟨[true,false,false,true,true,false],[],[false,true,true,true]⟩,
  112314017374938109964987867844678071340522686662271913507166333022772, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),
  (.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12),(.tR,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e865 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,true,true]⟩, ⟨[true,true,false,false,true,true],[],[false,false,true,false,true]⟩,
  400705716320253352927807150152988454165789032019610801260308254334548, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),
  (.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12),(.tR,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),
  (.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),
  (.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e866 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,false,false]⟩, ⟨[true,true,true,false,false,true],[],[true]⟩,
  540300325655922406883855879913231187798731463131921579882202698888432, [
  (.fR,10),(.fR,9)]⟩


private def e867 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,false,true]⟩, ⟨[true,false,false,true,true,false],[],[true,true,false]⟩,
  144593424853247432677504461430604676105391438886086116302891598159648, [
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,11),(.fR,10),
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),
  (.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e868 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,true,true]⟩, ⟨[false,false,false,true,false,false],[],[false,false,true,true,true]⟩,
  312770210772163482213859159789678353431373866833769930338244152668792, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e869 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,true,true,false]⟩, ⟨[true,false,false,true,true,false],[],[false,true,true,true]⟩,
  907512950940806838002492060826586213057806559570084258154390562343032, [
  (.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e870 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,false,false,false]⟩, ⟨[true,true,true,false,false,true],[],[true,false,false]⟩,
  921772302735600135913746362912881936500579587064364770136789084870578, [
  (.fR,11)]⟩


private def e871 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,true,false,false]⟩, ⟨[true,true,true,false,false,true],[],[true,true]⟩,
  415624084395467613950702968572650635391077257261684901200990900711696, [
  (.fR,11),(.fR,10)]⟩


private def e872 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,true,true,true]⟩, ⟨[true,false,false,false,false,true],[],[false,true,true,true,false]⟩,
  496088709028510714065773140443749778627817119555946632075381284574528, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),
  (.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),
  (.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),
  (.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,15),(.fR,14),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,14),(.fR,13),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e873 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,true,false,true,true]⟩, ⟨[true,false,false,true,true,false],[],[false,true,false,true,true]⟩,
  977227863711903780709992736043713372497709353985177445692446564589566, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13)]⟩


private def e874 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[false,true,true,true,true]⟩, ⟨[true,false,false,false,false,true],[],[false,false,false,false,true]⟩,
  777264604216245586982841419919445715061941680063096999807192465732878, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),
  (.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,15),(.tR,14),(.t2,13),(.f2,12),(.t1,11),
  (.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),
  (.f1,12),(.f0,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,15),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,15),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),
  (.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13)]⟩


private def e875 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,true,false,false,true]⟩, ⟨[true,false,false,true,true,false],[],[true,false,true,true,true]⟩,
  69483516877311898701321595997747021179739634089003583495052745185644, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,13)]⟩


private def e876 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,true,false,true,true]⟩, ⟨[true,true,false,false,true,true],[],[true,false,false,false]⟩,
  750913583793228799887205543501576127594770119890197327114089247608600, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),
  (.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),(.f2,8),
  (.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,13),(.fR,12)]⟩


private def e877 : PadEdge :=
  ⟨⟨[true,true,true,false,false,true],[],[true,true,true,false,true]⟩, ⟨[true,false,false,true,true,false],[],[true,true,false,true,true]⟩,
  200782378085161868388560286909675957294481374063536250268118678238882, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0)]⟩


private def e878 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true]⟩, ⟨[true,false,false,true,true,true],[],[true,false]⟩,
  2664463481158473552173307183938871750625540927198409601974860670960910, [
  (.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),
  (.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e879 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,true]⟩, ⟨[true,false,false,true,true,true],[],[true,false,false]⟩,
  1768508824757059031528563812152317765403208315912473187904554797301126, [
  (.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),
  (.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),
  (.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def e880 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,true,true]⟩, ⟨[true,false,false,true,true,true],[],[false,false,true]⟩,
  218115848026929712307776757350109511045520696543619393949308639852634, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12),(.tR,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def chunk4 : List PadEdge := [
  e861,e862,e863,e864,e865,e866,e867,e868,e869,e870,e871,e872,e873,e874,e875,e876,e877,e878,e879,e880]

private theorem valid_chunk4 : chunk4.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk4 : chunk4.all (goodShape 6 0) = true := by decide

private def e881 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,false,true]⟩, ⟨[true,false,false,true,true,true],[],[true,false]⟩,
  358124826023089015230855830293443873820261723552407446358256240108104, [
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,11),(.fR,10),
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,10),(.tR,9),(.f2,8),
  (.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e882 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,true,false]⟩, ⟨[true,true,true,false,true,false],[],[true,true]⟩,
  512483481695878511281432846369823810471187602308229772038318947004340, [
  (.fR,10)]⟩


private def e883 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,false,false,true]⟩, ⟨[false,true,true,false,true,true],[],[true,true,false,true,false]⟩,
  270433025990810738938351168580000765402755045496022805903392732450912, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e884 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,true,true,false]⟩, ⟨[true,false,false,true,true,true],[],[false,false,true,false]⟩,
  2251175274722107065038892120779410445308909742699613831713605774419498, [
  (.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,11),
  (.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12),(.tR,11),
  (.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e885 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,true,true,true]⟩, ⟨[true,false,false,true,true,true],[],[false,false,true,false,false]⟩,
  220664310698483329302039725583880182929133849300491267527244818487592, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),
  (.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),
  (.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,13)]⟩


private def e886 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,false,false,true]⟩, ⟨[true,false,false,true,true,true],[],[false,true,false,false,false]⟩,
  93131714456504357568125579839592343635366376214709728296933847229292, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e887 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,true,false,false]⟩, ⟨[true,true,true,false,true,false],[],[true,true]⟩,
  122311200869532517491420135130799330936505187976217288707688146602380, [
  (.fR,11),(.fR,10)]⟩


private def e888 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,true,false,true]⟩, ⟨[true,false,false,true,true,true],[],[true,false,false,false]⟩,
  103073643544159236117857530435520556486509460892683538236124201368180, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),
  (.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),
  (.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e889 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,false,true,false,true]⟩, ⟨[false,true,true,false,true,true],[],[true,true,true,false]⟩,
  400705716320253352927807150152988454165789032019610801260308254334548, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12)]⟩


private def e890 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,true,false,false,true]⟩, ⟨[false,true,true,false,true,true],[],[true,true,true,true,true]⟩,
  129144315601962513897119780913727856166079559729536643614854012719568, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def e891 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,true,false,true,true]⟩, ⟨[true,false,false,true,true,true],[],[false,false,false,false,true]⟩,
  938493196851860521274143159997723607331176555105184788061067514537378, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13)]⟩


private def e892 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,true,true,false,false]⟩, ⟨[true,true,true,false,true,false],[],[false,true,true,false]⟩,
  1675925353842122579977583683022016444018387138061131034843312068266850, [
  (.fR,12)]⟩


private def e893 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,true,true,false,true]⟩, ⟨[true,false,false,true,true,true],[],[false,false,true]⟩,
  21281073119095548185434458737387249875662502932448460900304302304642, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,11)]⟩


private def e894 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[false,true,true,true,true]⟩, ⟨[true,true,false,true,false,false],[],[false,false,false,false,true]⟩,
  319094558975931726328802301667184530702611452539483283632875703800144, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),
  (.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,15),(.tR,14),(.f2,13),(.t1,12),(.t2,11),
  (.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,14),(.fR,13)]⟩


private def e895 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,false,false,true,true]⟩, ⟨[true,false,false,true,true,true],[],[false,true,false,false,false]⟩,
  1227008671667785092268191008637674660736943840275306930558289132482, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e896 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,true,false,false,true]⟩, ⟨[true,false,false,true,true,true],[],[false,true,true,false,true]⟩,
  32259225265111894963541686762338909287586606438574391820099504955962, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,13)]⟩


private def e897 : PadEdge :=
  ⟨⟨[true,true,true,false,true,false],[],[true,true,true,true,false]⟩, ⟨[true,true,true,false,true,false],[],[true,true,true,true]⟩,
  166105309454679634156280670684890005703789155825273920972001823879028, [
  (.fR,12)]⟩


private def e898 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true]⟩, ⟨[false,true,true,true,false,false],[],[true,true]⟩,
  3959431546914310007941893896331860091794949431621504927320905300108, [
  (.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e899 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true]⟩, ⟨[false,false,false,true,false,true],[],[false,true,true]⟩,
  4076967275131014649550476611948476939511656910145235636251407302247228, [
  (.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),
  (.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e900 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,false]⟩, ⟨[false,true,true,true,false,false],[],[true,true]⟩,
  1507376820747900929050875529331435943379252986979229354767300846378950, [
  (.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def chunk5 : List PadEdge := [
  e881,e882,e883,e884,e885,e886,e887,e888,e889,e890,e891,e892,e893,e894,e895,e896,e897,e898,e899,e900]

private theorem valid_chunk5 : chunk5.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk5 : chunk5.all (goodShape 6 0) = true := by decide

private def e901 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,true]⟩, ⟨[false,false,false,true,false,true],[],[false,true,true,true]⟩,
  463809473607298657703894687099946749692978993828149897577237246250406, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),
  (.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e902 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,true,true]⟩, ⟨[false,true,true,true,false,false],[],[true,true,true,true]⟩,
  776328571604999757423649572991791717315673379983500734337990570204174, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e903 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,false,false,false]⟩, ⟨[true,true,true,false,true,true],[],[true,false]⟩,
  106873099296449172120046979935177720128598741504286871302777625116712, [
  (.fR,11),(.fR,10)]⟩


private def e904 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,false,true,false]⟩, ⟨[true,true,true,false,true,true],[],[true,false,true]⟩,
  34694058011246459561579860704127317548231203551176330021601326849940, [
  (.fR,11)]⟩


private def e905 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,false,true,true]⟩, ⟨[false,true,true,true,false,false],[],[true,true,false,false,true]⟩,
  499609031509489872498333987136458119699836675417589705695762310316762, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e906 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,true,false,false]⟩, ⟨[true,true,true,false,true,true],[],[true,true,false]⟩,
  1002590415637434611441353084419922931882103679495489973854242504945514, [
  (.fR,11)]⟩


private def e907 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,true,false,false]⟩, ⟨[true,true,true,false,true,true],[],[true,true]⟩,
  2669515544415468701407315286232109797122541863611945323904342677832310, [
  (.fR,11),(.fR,10)]⟩


private def e908 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[false,true,true,false,true]⟩, ⟨[false,true,true,true,false,false],[],[true,false,false,true,false]⟩,
  117960329177314475599495168817137346193466330113723367792461180548808, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def e909 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,false,true,true,true]⟩, ⟨[true,false,true,false,false,false],[],[false,false,false,false,true]⟩,
  432528131541216309229140628503681054743589919954340574779604185174640, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13)]⟩


private def e910 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,true,false,true,true]⟩, ⟨[true,false,true,true,true,true],[],[false,true,true,false,false]⟩,
  258981182362893064897869334593604819819513414023627847970287457579754, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),
  (.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),
  (.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),
  (.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,15),(.fR,14),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),
  (.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13)]⟩


private def e911 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,true,true,true,false]⟩, ⟨[true,true,true,false,true,true],[],[true,true,true,true]⟩,
  5136579454154964036907343940681272164039299899477592304614733522722, [
  (.fR,12)]⟩


private def e912 : PadEdge :=
  ⟨⟨[true,true,true,false,true,true],[],[true,true,true,true,false]⟩, ⟨[false,true,true,true,false,false],[],[true,true,true,true,true]⟩,
  11529720007064217036662776279213438164512543802909640736133391276740, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e913 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true]⟩, ⟨[false,true,true,true,false,true],[],[false,true]⟩,
  712968559940273230183829536466338873656536264415020009545542425135562, [
  (.tR,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e914 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true,true,false]⟩, ⟨[true,true,true,true,false,false],[],[true,true]⟩,
  252893246597301406949141615809736092895830547305699867798209193225032, [
  (.fR,10)]⟩


private def e915 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[false,false,false,true]⟩, ⟨[false,false,true,true,true,false],[],[true,true,false]⟩,
  31226859402314911269914456929009677133506340583908536772180277388096, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12),
  (.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e916 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true,false,true,true]⟩, ⟨[false,true,true,true,false,true],[],[false,true,false,false,true]⟩,
  92642146962391462518473463746515716759181448126062492790028474560922, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e917 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[false,true,true,true,false]⟩, ⟨[true,true,true,true,false,false],[],[false,true,true,true]⟩,
  143522297269679235247475546573283266681822145249451892305562549816904, [
  (.fR,12)]⟩


private def e918 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true,true,false,true,false]⟩, ⟨[true,true,true,true,false,false],[],[true,true,false,true]⟩,
  206147287088318472235715060871041112973018921785367076472248402736360, [
  (.fR,12)]⟩


private def e919 : PadEdge :=
  ⟨⟨[true,true,true,true,false,false],[],[true,true,false,true,true]⟩, ⟨[true,true,false,true,true,false],[],[false,true]⟩,
  246639037996165023485379288900768217580559210927455243627558473817778, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),
  (.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,14),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.f2,9),(.f1,8),
  (.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10)]⟩


private def e920 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true]⟩, ⟨[false,false,true,true,true,true],[],[true,false]⟩,
  236342126254865273472667435896726397674147100290520335988346266631310, [
  (.tR,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6),
  (.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),
  (.t0,1),(.l1,0)]⟩


private def chunk6 : List PadEdge := [
  e901,e902,e903,e904,e905,e906,e907,e908,e909,e910,e911,e912,e913,e914,e915,e916,e917,e918,e919,e920]

private theorem valid_chunk6 : chunk6.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk6 : chunk6.all (goodShape 6 0) = true := by decide

private def e921 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[false,true]⟩, ⟨[false,false,false,true,true,false],[],[true]⟩,
  504278007966522194927459023124045050768164299090619351520005762436632, [
  (.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,10),(.fR,9),(.tR,8),
  (.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,9)]⟩


private def e922 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true,true]⟩, ⟨[false,false,false,true,true,false],[],[true,false,true,true]⟩,
  389743129086661572834433179902966000963028484747667902294166781785524, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),
  (.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e923 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true,true,false]⟩, ⟨[false,false,false,true,true,false],[],[true,false,true,true]⟩,
  1018028671759917284904744869100613410028535199705592751396868687219800, [
  (.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e924 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true,true,true]⟩, ⟨[true,true,false,true,true,true],[],[false,false,true,true,false]⟩,
  2628780018984108768949898693677715416440279464098046983847942706676662, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),
  (.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),
  (.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,13)]⟩


private def e925 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true,true,false,true]⟩, ⟨[false,false,true,true,true,true],[],[false,true,true,true,false]⟩,
  105150394063742933014884994797350293850436716211392517238567399566192, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),
  (.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e926 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[false,false,false,false,true]⟩, ⟨[true,false,true,false,false,true],[],[true,true,false,true,true]⟩,
  386691003944987281217396044044928719076635180166627341621067989915474, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),
  (.f0,1),(.l0,0)]⟩


private def e927 : PadEdge :=
  ⟨⟨[true,true,true,true,false,true],[],[true,true,false,false,true]⟩, ⟨[true,false,false,true,false,false],[],[true,false,true,true,true]⟩,
  1076174755469473962206258585573599395213139064531636626235431268077986, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),
  (.f0,1),(.l0,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),
  (.f1,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),
  (.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),
  (.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,15),(.fR,14),(.fR,13),(.tR,12),
  (.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e928 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[]⟩, ⟨[false,false,false,true,true,true],[],[]⟩,
  1862021396261105356684052867468861599002046943933119141577962235212548, [
  (.tR,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.t2,4),
  (.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e929 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false]⟩, ⟨[true,true,true,true,true,false],[],[]⟩,
  2238012139765110279653655191343058756840559211241462234618027704214254, [
  (.fR,8)]⟩


private def e930 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false,true]⟩, ⟨[false,false,false,true,true,true],[],[]⟩,
  491300129049787430235684297005546039275617966440197141102273433979678, [
  (.tR,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,10),(.fR,9),(.fR,8),
  (.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e931 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false,false,true]⟩, ⟨[false,true,true,true,true,false],[],[true,true,true,false]⟩,
  1805179859182966397951083112307516429946232319611095094941400626594230, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e932 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[true,true,false]⟩, ⟨[true,true,true,true,true,false],[],[true,true]⟩,
  165842887848586562705974454121275364124318376454416239345231886027792, [
  (.fR,10)]⟩


private def e933 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false,false,true,true]⟩, ⟨[false,true,true,true,true,false],[],[true,true,true,false,true]⟩,
  52660234550285859718559084278450262337136117499848543768192733169360, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e934 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false,false,true,true]⟩, ⟨[true,false,true,false,true,false],[],[true,false,true,true]⟩,
  807360837643731882352244150777416155345975478438481153889083215332726, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),
  (.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13),
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e935 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false,true,true,true]⟩, ⟨[true,false,true,false,true,false],[],[true,true,true,false]⟩,
  1649770522422873496295107496633502860951745072136376776192942318531674, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),
  (.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),
  (.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,13),(.fR,12)]⟩


private def e936 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[true,false,false,true]⟩, ⟨[false,true,false,false,false,false],[],[]⟩,
  17924389619161774300583616682404646832274183352589774867884419560064, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,12),
  (.fR,11),(.fR,10),(.fR,9),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e937 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[true,true,false,false]⟩, ⟨[true,true,true,true,true,false],[],[true,true]⟩,
  71113528152788957739812066216560526103119331867412265268915225161586, [
  (.fR,11),(.fR,10)]⟩


private def e938 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[true,true,true,false]⟩, ⟨[true,true,true,true,true,false],[],[true,true,true]⟩,
  2010773771792235319929843236312535510832602631691164261272257380303452, [
  (.fR,11)]⟩


private def e939 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false,false,true,false,true]⟩, ⟨[false,true,true,true,true,false],[],[true,true,true,false]⟩,
  189700050988092404422449238712069005678694081729210256003329067282408, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12)]⟩


private def e940 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false,true,false,false,true]⟩, ⟨[false,true,true,true,true,false],[],[true,true,true,true,true]⟩,
  326383912311904897601381041359099137973262725228026811029524304491302, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def chunk7 : List PadEdge := [
  e921,e922,e923,e924,e925,e926,e927,e928,e929,e930,e931,e932,e933,e934,e935,e936,e937,e938,e939,e940]

private theorem valid_chunk7 : chunk7.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk7 : chunk7.all (goodShape 6 0) = true := by decide

private def e941 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false,true,true,false,false]⟩, ⟨[true,true,true,true,true,false],[],[false,true,true,false]⟩,
  277414211687395591478787174129233865046921459540791047029629838300674, [
  (.fR,12)]⟩


private def e942 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false,true,true,false,false]⟩, ⟨[true,true,true,true,true,false],[],[false,true,true]⟩,
  326067921150253401536975169276239935500785005431117453233501793966888, [
  (.fR,12),(.fR,11)]⟩


private def e943 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false,true,true,false,true]⟩, ⟨[true,false,true,false,true,false],[],[true,true,true,false]⟩,
  55098006825641633459497140559815857294704786626060056627497503717036, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0)]⟩


private def e944 : PadEdge :=
  ⟨⟨[true,true,true,true,true,false],[],[false,true,true,true,false]⟩, ⟨[true,true,true,true,true,false],[],[false,true,true,true]⟩,
  1312940086591138910119788803033375546913203197068608228067828824766006, [
  (.fR,12)]⟩


private def e945 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[]⟩, ⟨[false,true,true,true,true,true],[],[true]⟩,
  497428721983574788902671205070825368753236794862206550193266904907266, [
  (.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e946 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[]⟩, ⟨[false,false,false,true,true,true],[],[true,true]⟩,
  1461293516623735424899956893033258193498734810142971676456366046383858, [
  (.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),
  (.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e947 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false]⟩, ⟨[false,true,true,true,true,true],[],[true]⟩,
  248481365435698726864051857922701588958886180623986628110826934240280, [
  (.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e948 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true]⟩, ⟨[false,true,true,true,true,true],[],[true,true]⟩,
  2870206044278528876119770850764691942452582860938469589055035770181288, [
  (.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e949 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,true]⟩, ⟨[false,true,true,true,true,true],[],[true,false,false]⟩,
  328035427431453142969866993032061888637548753180299754603197573423790, [
  (.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e950 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,false,true]⟩, ⟨[false,true,true,true,true,true],[],[false,true,true,false]⟩,
  438259744413613967719158011673306922749236643515622250510875334511940, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e951 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false,false]⟩, ⟨[true,true,true,true,true,true],[],[true]⟩,
  1522643379763829888341705792580017269025835127404096121286074240939084, [
  (.fR,10),(.fR,9)]⟩


private def e952 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,false,true,true]⟩, ⟨[false,false,false,true,true,true],[],[true,false,false,true,false]⟩,
  54189664615981684347416899258015770224057335669647919763175547994532, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),
  (.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13)]⟩


private def e953 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,true,true,false]⟩, ⟨[true,true,true,true,true,true],[],[false,true,true]⟩,
  91050328721470244236043389972937706096575139331522560541461421800462, [
  (.fR,11)]⟩


private def e954 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,true,true,true]⟩, ⟨[true,false,true,false,true,true],[],[true,false,false,true,false]⟩,
  14960926288525560900537163123028603744354627632938985608894101222130, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),
  (.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),
  (.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,13)]⟩


private def e955 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false,true,false]⟩, ⟨[true,true,true,true,true,true],[],[true,false,true]⟩,
  1622598436866912851735034135345125081196804359617417093709206832796, [
  (.fR,11)]⟩


private def e956 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false,true,false]⟩, ⟨[false,true,true,true,true,true],[],[true,true,false,false]⟩,
  476764406723184865517626441347639975276015860710981491438403246703430, [
  (.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e957 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false,true,true]⟩, ⟨[false,true,true,true,true,true],[],[true,true,false,false,true]⟩,
  236542272499518634184893081813576454671027958758567069593201860064522, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e958 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false,true,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,false,true,true]⟩,
  151877064061769544060067819567787858301201486919973193011340151300170, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13)]⟩


private def e959 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,false,true,false,true]⟩, ⟨[false,true,true,true,true,true],[],[false,true,true,false]⟩,
  179841795078400426092266473732193252480021792154844651524918528565830, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12)]⟩


private def e960 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,false,true,true,true]⟩, ⟨[false,true,true,false,true,false],[],[true,false,true,true,true]⟩,
  37913419932792663527806068829128060863621377929473454767860541837910, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),
  (.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),
  (.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),
  (.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,15),
  (.fR,14),(.fR,13)]⟩


private def chunk8 : List PadEdge := [
  e941,e942,e943,e944,e945,e946,e947,e948,e949,e950,e951,e952,e953,e954,e955,e956,e957,e958,e959,e960]

private theorem valid_chunk8 : chunk8.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk8 : chunk8.all (goodShape 6 0) = true := by decide

private def e961 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,true,false,true,true]⟩, ⟨[true,false,true,false,true,true],[],[false,true,true,true,true]⟩,
  418397228960758455673686921073801651863757272668045898541450914338682, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13)]⟩


private def e962 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[false,true,true,false,true]⟩, ⟨[false,true,true,true,true,true],[],[true,false,false,true]⟩,
  27884201328557409967202880034187770171057554948987982345007552765220, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12)]⟩


private def e963 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false,false,false,false]⟩, ⟨[true,true,true,true,true,true],[],[true,false,false,false]⟩,
  53436549648224586060023489967588860064299370752143435651388812558356, [
  (.fR,12)]⟩


private def e964 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false,false,false,false]⟩, ⟨[true,true,true,true,true,true],[],[true,false,false]⟩,
  897811735056488937849323669205715957326883787922120703895389003498098, [
  (.fR,12),(.fR,11)]⟩


private def e965 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false,false,true,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,false,false,true]⟩,
  6534647182173280797986051737769702034336723635936742117209026599612, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13)]⟩


private def e966 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,false,true,true,true]⟩, ⟨[false,true,false,false,false,false],[],[true,true,false,true,true]⟩,
  423508433476645333106701035804200853535673460594459889847171461057926, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),
  (.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,13)]⟩


private def e967 : PadEdge :=
  ⟨⟨[true,true,true,true,true,true],[],[true,true,true,false,true]⟩, ⟨[false,true,true,true,true,true],[],[true,true,true,true]⟩,
  17860271920045220576713777067673192308043399856924868562679811063838, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12)]⟩


private def chunk9 : List PadEdge := [
  e961,e962,e963,e964,e965,e966,e967]

private theorem valid_chunk9 : chunk9.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk9 : chunk9.all (goodShape 6 0) = true := by decide

def chunks4 : List (List PadEdge) := [
  chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9]

theorem valid4 : chunks4.flatten.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by
  simp only [
    chunks4,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,valid_chunk0,
    valid_chunk1,valid_chunk2,valid_chunk3,valid_chunk4,valid_chunk5,valid_chunk6,valid_chunk7,valid_chunk8,
    valid_chunk9]

theorem shape4 : chunks4.flatten.all (goodShape 6 0) = true := by
  simp only [
    chunks4,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,shape_chunk0,
    shape_chunk1,shape_chunk2,shape_chunk3,shape_chunk4,shape_chunk5,shape_chunk6,shape_chunk7,shape_chunk8,
    shape_chunk9]

end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes
