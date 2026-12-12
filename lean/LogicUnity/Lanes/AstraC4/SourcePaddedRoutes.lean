import LogicUnity.Lanes.AstraC3.PaddedMoment

/-! The 441 positive weighted derivations for the five-bit, one-trit certificate.
The first derivation contains all eleven rules. Each route is checked by replay. -/

namespace LogicUnity.Lanes.AstraC4.SourcePaddedRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def e0 : PadEdge := ⟨⟨[false,true,false,false,true],[1],[]⟩, ⟨[true,false,true,false,true],[2],[]⟩, 60997488913798944138, [
  (.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,6),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),
  (.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),
  (.f0,1),(.l0,0),(.tR,6)]⟩
private def e1 : PadEdge := ⟨⟨[false,false,false,false,true],[2],[]⟩, ⟨[true,false,false,true,false],[2],[]⟩, 17378605079196673308, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,6)]⟩
private def e2 : PadEdge := ⟨⟨[false,false,false,true,false],[1],[]⟩, ⟨[true,false,false,true,true],[2],[]⟩, 15363679100540172310, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,6)]⟩
private def e3 : PadEdge := ⟨⟨[false,false,false,true,true],[2],[]⟩, ⟨[false,true,false,false,false],[1],[false]⟩, 234836242157924110788, [
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),
  (.l2,0),(.tR,7),(.f2,6)]⟩
private def e4 : PadEdge := ⟨⟨[false,false,true,false,false],[1],[]⟩, ⟨[true,false,true,true,false],[2],[]⟩, 212211475876797229980, [
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6)]⟩
private def e5 : PadEdge := ⟨⟨[false,false,true,true,false],[1],[]⟩, ⟨[true,true,false,false,true],[2],[]⟩, 4786803208018989612, [
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,6)]⟩
private def e6 : PadEdge := ⟨⟨[false,false,true,true,true],[2],[]⟩, ⟨[true,true,false,true,true],[2],[]⟩, 24123813404053931340, [
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,6)]⟩
private def e7 : PadEdge := ⟨⟨[false,true,false,false,false],[1],[]⟩, ⟨[true,true,true,false,false],[2],[]⟩, 789081276545705886966, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6)]⟩
private def e8 : PadEdge := ⟨⟨[false,true,false,false,true],[2],[]⟩, ⟨[false,false,false,true,true],[2],[]⟩, 158355451230430427682, [
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),
  (.l2,0),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6)]⟩
private def e9 : PadEdge := ⟨⟨[false,true,false,true,false],[1],[]⟩, ⟨[true,true,true,true,true],[2],[]⟩, 71088293607666550086, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,6)]⟩
private def e10 : PadEdge := ⟨⟨[false,true,false,true,true],[2],[]⟩, ⟨[true,false,false,false,true],[1],[false]⟩, 6727112071557114816, [
  (.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),
  (.f0,1),(.l0,0),(.tR,7),(.f2,6)]⟩
private def e11 : PadEdge := ⟨⟨[false,true,true,false,false],[2],[]⟩, ⟨[false,false,false,false,true],[2],[]⟩, 94385535651140231568, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,7),(.tR,6)]⟩
private def e12 : PadEdge := ⟨⟨[false,true,true,false,true],[2],[]⟩, ⟨[false,false,false,true,false],[1],[false]⟩, 573880189947058650312, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6)]⟩
private def e13 : PadEdge := ⟨⟨[false,true,true,true,false],[1],[]⟩, ⟨[false,false,false,true,false],[2],[true]⟩, 10353652018153682286, [
  (.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.t2,6)]⟩
private def e14 : PadEdge := ⟨⟨[true,false,false,false,false],[1],[]⟩, ⟨[false,false,true,false,false],[1],[]⟩, 131126359876685664996, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,7),(.f2,6),(.fR,7)]⟩
private def e15 : PadEdge := ⟨⟨[true,false,false,false,false],[2],[]⟩, ⟨[false,true,false,false,true],[2],[]⟩, 90890203638657609630, [
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),
  (.f0,1),(.l0,0),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,6)]⟩
private def e16 : PadEdge := ⟨⟨[true,false,false,true,true],[2],[]⟩, ⟨[false,false,true,true,false],[2],[true]⟩, 795838675498278972852, [
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.t2,6)]⟩
private def e17 : PadEdge := ⟨⟨[true,false,true,false,false],[1],[]⟩, ⟨[false,false,true,true,true],[1],[]⟩, 12350541375720041796, [
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.f2,6),(.fR,7)]⟩
private def e18 : PadEdge := ⟨⟨[true,false,true,false,true],[2],[]⟩, ⟨[false,true,false,false,false],[1],[]⟩, 608872911314057863920, [
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.fR,7)]⟩
private def e19 : PadEdge := ⟨⟨[true,false,true,true,false],[2],[]⟩, ⟨[true,false,true,false,true],[2],[]⟩, 235481092882060936578, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,7),(.fR,6),(.tR,5),(.f2,4),(.f1,3),(.t0,2),
  (.f1,1),(.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),
  (.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6)]⟩
private def e20 : PadEdge := ⟨⟨[true,false,true,true,true],[1],[]⟩, ⟨[true,true,true,true,false],[2],[]⟩, 129159353659972006410, [
  (.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),
  (.f1,1),(.l0,0),(.tR,6)]⟩
private def e21 : PadEdge := ⟨⟨[true,false,true,true,true],[2],[]⟩, ⟨[false,true,false,false,true],[2],[true]⟩, 613461398344270886232, [
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.t2,6)]⟩
private def e22 : PadEdge := ⟨⟨[true,true,false,false,false],[1],[]⟩, ⟨[false,true,false,true,false],[1],[]⟩, 2622944706971783146, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.fR,7)]⟩
private def e23 : PadEdge := ⟨⟨[true,true,false,false,false],[2],[]⟩, ⟨[false,true,false,true,false],[2],[]⟩, 71898984200867766960, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,7),(.tR,6)]⟩
private def e24 : PadEdge := ⟨⟨[true,true,false,true,false],[1],[]⟩, ⟨[false,true,false,true,true],[2],[true]⟩, 24651628245820065150, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,7),(.t2,6)]⟩
private def e25 : PadEdge := ⟨⟨[true,true,false,true,false],[1],[]⟩, ⟨[false,false,false,false,false],[2],[true,true]⟩, 782750036309936201202, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e26 : PadEdge := ⟨⟨[true,true,true,false,false],[1],[]⟩, ⟨[false,true,true,false,true],[1],[]⟩, 5010027082386490024, [
  (.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,7),(.f2,6),(.fR,7)]⟩
private def e27 : PadEdge := ⟨⟨[true,true,true,false,false],[2],[]⟩, ⟨[false,true,true,false,true],[2],[]⟩, 635126368858424085486, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,7),(.tR,6)]⟩
private def e28 : PadEdge := ⟨⟨[true,true,true,false,true],[2],[]⟩, ⟨[false,true,true,true,false],[1],[false]⟩, 39413751815914306482, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.f2,6)]⟩
private def e29 : PadEdge := ⟨⟨[true,true,true,true,false],[2],[]⟩, ⟨[true,false,true,false,true],[2],[]⟩, 198389847915897751956, [
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),
  (.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6)]⟩
private def e30 : PadEdge := ⟨⟨[true,true,true,true,true],[1],[]⟩, ⟨[false,true,true,true,true],[2],[]⟩, 19124440253449388896, [
  (.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,7),(.tR,6)]⟩
private def e31 : PadEdge := ⟨⟨[true,true,true,true,true],[2],[]⟩, ⟨[false,true,true,true,true],[2],[true]⟩, 128480404951665183894, [
  (.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,7),(.t2,6)]⟩
private def e32 : PadEdge := ⟨⟨[false,false,false,false,false],[0],[true]⟩, ⟨[true,false,false,false,false],[1],[false]⟩, 136203656106095890308, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,7),(.f2,6)]⟩
private def e33 : PadEdge := ⟨⟨[false,false,false,false,false],[1],[false]⟩, ⟨[true,false,false,false,false],[2],[]⟩, 53552150510151360876, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6)]⟩
private def e34 : PadEdge := ⟨⟨[false,false,false,false,true],[0],[true]⟩, ⟨[false,false,true,false,true],[1],[false,true]⟩, 21468099843487610154, [
  (.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e35 : PadEdge := ⟨⟨[false,false,false,false,true],[2],[false]⟩, ⟨[true,false,false,true,false],[2],[]⟩, 2566408472444312700, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6)]⟩
private def e36 : PadEdge := ⟨⟨[false,false,false,false,true],[2],[true]⟩, ⟨[true,false,false,true,false],[2],[true]⟩, 16554264370065998106, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6)]⟩
private def e37 : PadEdge := ⟨⟨[false,false,false,true,false],[0],[true]⟩, ⟨[true,false,false,true,true],[1],[false]⟩, 12591135297879486474, [
  (.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,7),(.f2,6)]⟩
private def e38 : PadEdge := ⟨⟨[false,false,false,true,false],[1],[false]⟩, ⟨[true,false,false,true,true],[2],[]⟩, 718125293962800082064, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6)]⟩
private def e39 : PadEdge := ⟨⟨[false,false,false,true,true],[2],[true]⟩, ⟨[true,false,true,false,true],[2],[true]⟩, 11105754479251592190, [
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6)]⟩
private def e40 : PadEdge := ⟨⟨[false,false,true,false,false],[0],[true]⟩, ⟨[true,false,true,true,false],[1],[]⟩, 66757684061220134328, [
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.f2,6),(.fR,7)]⟩
private def e41 : PadEdge := ⟨⟨[false,false,true,false,false],[1],[false]⟩, ⟨[false,false,true,false,false],[1],[]⟩, 29049318075355999982, [
  (.fR,7)]⟩
private def e42 : PadEdge := ⟨⟨[false,false,true,false,false],[2],[true]⟩, ⟨[true,false,true,true,true],[1],[]⟩, 54881247644829856908, [
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.f2,6),(.fR,7)]⟩
private def e43 : PadEdge := ⟨⟨[false,false,true,false,true],[0],[true]⟩, ⟨[false,true,false,false,true],[2],[true,true]⟩, 61235673689923249320, [
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e44 : PadEdge := ⟨⟨[false,false,true,false,true],[1],[false]⟩, ⟨[false,false,true,false,true],[1],[]⟩, 16079909260289900210, [
  (.fR,7)]⟩
private def e45 : PadEdge := ⟨⟨[false,false,true,true,false],[0],[true]⟩, ⟨[true,true,false,false,true],[1],[]⟩, 9380260078751481708, [
  (.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.fR,7)]⟩
private def e46 : PadEdge := ⟨⟨[false,false,true,true,false],[2],[true]⟩, ⟨[true,true,false,true,false],[1],[false]⟩, 788539162707027515694, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6)]⟩
private def e47 : PadEdge := ⟨⟨[false,false,true,true,true],[0],[true]⟩, ⟨[true,true,false,true,false],[2],[true]⟩, 3144527138100071286, [
  (.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6)]⟩
private def e48 : PadEdge := ⟨⟨[false,false,true,true,true],[0],[true]⟩, ⟨[false,true,true,false,false],[0],[true,false]⟩, 51776706624463207080, [
  (.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e49 : PadEdge := ⟨⟨[false,false,true,true,true],[2],[false]⟩, ⟨[true,true,false,true,true],[2],[]⟩, 1111122309331591578, [
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6)]⟩
private def e50 : PadEdge := ⟨⟨[false,false,true,true,true],[2],[true]⟩, ⟨[true,true,false,true,true],[2],[true]⟩, 1593174212341424172, [
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6)]⟩
private def e51 : PadEdge := ⟨⟨[false,false,true,true,true],[2],[true]⟩, ⟨[false,true,true,false,false],[2],[true,true]⟩, 126613442709108138786, [
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e52 : PadEdge := ⟨⟨[false,true,false,false,false],[0],[true]⟩, ⟨[true,true,true,false,false],[1],[]⟩, 6052652643445911588, [
  (.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.fR,7)]⟩
private def e53 : PadEdge := ⟨⟨[false,true,false,false,false],[1],[false]⟩, ⟨[false,true,false,false,false],[1],[]⟩, 222217121893092064272, [
  (.fR,7)]⟩
private def e54 : PadEdge := ⟨⟨[false,true,false,false,true],[0],[true]⟩, ⟨[true,true,true,false,true],[2],[true]⟩, 4294761316129235727, [
  (.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6)]⟩
private def e55 : PadEdge := ⟨⟨[false,true,false,false,true],[2],[true]⟩, ⟨[true,true,true,true,false],[2],[true]⟩, 554849870328688366992, [
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6)]⟩
private def e56 : PadEdge := ⟨⟨[false,true,false,false,true],[2],[true]⟩, ⟨[false,true,true,true,true],[0],[true,false]⟩, 77268726408239188140, [
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),
  (.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e57 : PadEdge := ⟨⟨[false,true,false,true,false],[0],[true]⟩, ⟨[true,true,true,true,true],[1],[false]⟩, 46218856222821502500, [
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6)]⟩
private def e58 : PadEdge := ⟨⟨[false,true,false,true,false],[2],[true]⟩, ⟨[false,false,false,false,false],[0],[true]⟩, 162414365797567585596, [
  (.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6),(.fR,8)]⟩
private def e59 : PadEdge := ⟨⟨[false,true,true,false,false],[0],[true]⟩, ⟨[false,false,false,false,true],[0],[true,false]⟩, 45205886597352827628, [
  (.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e60 : PadEdge := ⟨⟨[false,true,true,false,false],[1],[false]⟩, ⟨[false,true,true,false,false],[1],[]⟩, 4612633127146808782, [
  (.fR,7)]⟩
private def e61 : PadEdge := ⟨⟨[false,true,true,false,false],[1],[false]⟩, ⟨[false,false,false,false,true],[1],[false]⟩, 4411183118009256858, [
  (.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,8),(.tR,7),(.f2,6)]⟩
private def e62 : PadEdge := ⟨⟨[false,true,true,false,false],[2],[false]⟩, ⟨[false,false,false,false,true],[2],[]⟩, 1439179063671941166, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,8),(.fR,7),(.tR,6)]⟩
private def e63 : PadEdge := ⟨⟨[false,true,true,false,false],[2],[true]⟩, ⟨[false,false,false,false,true],[2],[false,false]⟩, 2238351718103963112, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.f2,7),(.t1,6)]⟩
private def e64 : PadEdge := ⟨⟨[false,true,true,false,true],[2],[false]⟩, ⟨[false,false,false,true,false],[1],[false]⟩, 143539586064547137744, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,8),(.tR,7),(.f2,6)]⟩
private def e65 : PadEdge := ⟨⟨[false,true,true,false,true],[2],[true]⟩, ⟨[false,false,false,true,false],[1],[false,true]⟩, 17898146340921256596, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e66 : PadEdge := ⟨⟨[false,true,true,true,false],[0],[true]⟩, ⟨[false,false,false,true,false],[2],[false]⟩, 328056754340349588, [
  (.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,8),(.f2,7),(.t1,6),(.fR,8)]⟩
private def e67 : PadEdge := ⟨⟨[false,true,true,true,false],[1],[false]⟩, ⟨[false,false,false,true,false],[2],[true]⟩, 65441719959892187634, [
  (.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,8),(.tR,7),(.t2,6)]⟩
private def e68 : PadEdge := ⟨⟨[false,true,true,true,false],[2],[true]⟩, ⟨[false,false,false,true,true],[0],[true]⟩, 8142107444065656216, [
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6),(.fR,8)]⟩
private def e69 : PadEdge := ⟨⟨[false,true,true,true,true],[0],[true]⟩, ⟨[true,false,true,false,true],[0],[true,false]⟩, 525207475694853413358, [
  (.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e70 : PadEdge := ⟨⟨[false,true,true,true,true],[1],[false]⟩, ⟨[false,true,true,true,true],[1],[]⟩, 16484172876611072592, [
  (.fR,7)]⟩
private def e71 : PadEdge := ⟨⟨[false,true,true,true,true],[2],[true]⟩, ⟨[true,false,true,false,true],[2],[true,true]⟩, 91326357884523294198, [
  (.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e72 : PadEdge := ⟨⟨[true,false,false,false,false],[0],[true]⟩, ⟨[false,false,true,false,false],[0],[true,false]⟩, 55405692264926344032, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e73 : PadEdge := ⟨⟨[true,false,false,false,false],[1],[false]⟩, ⟨[true,false,false,false,false],[1],[]⟩, 109912282964330729704, [
  (.fR,7)]⟩
private def e74 : PadEdge := ⟨⟨[true,false,false,false,false],[2],[true]⟩, ⟨[false,false,true,false,false],[2],[false,false]⟩, 23269617005263706598, [
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,8),(.f2,7),(.t1,6)]⟩
private def e75 : PadEdge := ⟨⟨[true,false,false,false,true],[0],[true]⟩, ⟨[false,false,true,false,false],[2],[true,true]⟩, 56912901953938073406, [
  (.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e76 : PadEdge := ⟨⟨[true,false,false,false,true],[2],[false]⟩, ⟨[true,false,false,false,true],[2],[]⟩, 23289831856314878778, [
  (.fR,7)]⟩
private def e77 : PadEdge := ⟨⟨[true,false,false,false,true],[2],[true]⟩, ⟨[false,false,true,false,true],[1],[false,true]⟩, 12501573537842600688, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e78 : PadEdge := ⟨⟨[true,false,false,true,false],[1],[false]⟩, ⟨[false,false,true,false,true],[2],[true]⟩, 24413436029883762390, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,8),(.tR,7),(.t2,6)]⟩
private def e79 : PadEdge := ⟨⟨[true,false,false,true,false],[2],[true]⟩, ⟨[false,false,true,true,false],[0],[true,false]⟩, 32330460107450570004, [
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e80 : PadEdge := ⟨⟨[true,false,false,true,true],[0],[true]⟩, ⟨[false,false,true,true,false],[1],[false,true]⟩, 13388672189231637564, [
  (.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e81 : PadEdge := ⟨⟨[true,false,false,true,true],[2],[false]⟩, ⟨[true,false,false,true,true],[2],[]⟩, 28150615213754890926, [
  (.fR,7)]⟩
private def e82 : PadEdge := ⟨⟨[true,false,true,false,false],[1],[false]⟩, ⟨[true,false,true,false,false],[1],[]⟩, 849327337291978102, [
  (.fR,7)]⟩
private def e83 : PadEdge := ⟨⟨[true,false,true,false,false],[2],[false]⟩, ⟨[true,false,true,false,false],[2],[]⟩, 1111122309331591578, [
  (.fR,7)]⟩
private def e84 : PadEdge := ⟨⟨[true,false,true,false,true],[0],[true]⟩, ⟨[true,true,false,true,true],[2],[true,true]⟩, 232085178551714223924, [
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e85 : PadEdge := ⟨⟨[true,false,true,false,true],[1],[false]⟩, ⟨[true,false,true,false,true],[1],[]⟩, 20216956687996426920, [
  (.fR,7)]⟩
private def e86 : PadEdge := ⟨⟨[true,false,true,true,false],[2],[false]⟩, ⟨[true,false,true,true,false],[2],[]⟩, 328056754340349588, [
  (.fR,7)]⟩
private def e87 : PadEdge := ⟨⟨[true,false,true,true,false],[2],[true]⟩, ⟨[false,true,false,false,true],[0],[true,false]⟩, 21849972226797942408, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e88 : PadEdge := ⟨⟨[true,false,true,true,true],[0],[true]⟩, ⟨[false,true,false,false,true],[1],[false,true]⟩, 50389403125020269934, [
  (.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e89 : PadEdge := ⟨⟨[true,false,true,true,true],[0],[true]⟩, ⟨[true,true,true,true,false],[0],[true,false]⟩, 2884288223077912518, [
  (.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),
  (.t0,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e90 : PadEdge := ⟨⟨[true,false,true,true,true],[1],[false]⟩, ⟨[true,false,true,true,true],[1],[]⟩, 11425598152379373100, [
  (.fR,7)]⟩
private def e91 : PadEdge := ⟨⟨[true,false,true,true,true],[2],[false]⟩, ⟨[true,false,true,true,true],[2],[]⟩, 751261636596284699232, [
  (.fR,7)]⟩
private def e92 : PadEdge := ⟨⟨[true,true,false,false,false],[0],[true]⟩, ⟨[false,true,false,true,false],[0],[true]⟩, 5827403665063686714, [
  (.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.fR,8)]⟩
private def e93 : PadEdge := ⟨⟨[true,true,false,false,false],[1],[false]⟩, ⟨[false,true,false,true,false],[1],[false]⟩, 19872761912835731606, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8),(.tR,7),(.f2,6)]⟩
private def e94 : PadEdge := ⟨⟨[true,true,false,false,false],[2],[false]⟩, ⟨[false,true,false,true,false],[2],[]⟩, 328056754340349588, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8),(.fR,7),(.tR,6)]⟩
private def e95 : PadEdge := ⟨⟨[true,true,false,false,true],[0],[true]⟩, ⟨[false,false,false,false,false],[0],[true,false,true]⟩, 16576249342087666338, [
  (.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩
private def e96 : PadEdge := ⟨⟨[true,true,false,false,true],[2],[false]⟩, ⟨[true,true,false,false,true],[2],[]⟩, 43842563987585070750, [
  (.fR,7)]⟩
private def e97 : PadEdge := ⟨⟨[true,true,false,false,true],[2],[true]⟩, ⟨[false,false,false,false,false],[1],[true,true,false]⟩, 11867883715253423028, [
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e98 : PadEdge := ⟨⟨[true,true,false,true,false],[1],[false]⟩, ⟨[true,true,false,true,false],[1],[]⟩, 767912563636884762432, [
  (.fR,7)]⟩
private def e99 : PadEdge := ⟨⟨[true,true,false,true,true],[1],[false]⟩, ⟨[true,true,false,true,true],[1],[]⟩, 46918835505100010490, [
  (.fR,7)]⟩
private def e100 : PadEdge := ⟨⟨[true,true,true,false,false],[0],[true]⟩, ⟨[false,true,true,false,true],[0],[true]⟩, 21071914627849751334, [
  (.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.fR,8)]⟩
private def e101 : PadEdge := ⟨⟨[true,true,true,false,false],[1],[false]⟩, ⟨[false,true,true,false,true],[1],[false]⟩, 15455563102021652480, [
  (.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,8),(.tR,7),(.f2,6)]⟩
private def e102 : PadEdge := ⟨⟨[true,true,true,false,false],[2],[true]⟩, ⟨[false,true,true,false,true],[2],[false]⟩, 7870682247350353356, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.t1,6),(.fR,8)]⟩
private def e103 : PadEdge := ⟨⟨[true,true,true,false,true],[0],[true]⟩, ⟨[false,false,false,true,false],[1],[false,true,true]⟩, 61210068746724825066, [
  (.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e104 : PadEdge := ⟨⟨[true,true,true,false,true],[2],[false]⟩, ⟨[false,true,true,true,false],[1],[false]⟩, 984170263021048764, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,8),(.tR,7),(.f2,6)]⟩
private def e105 : PadEdge := ⟨⟨[true,true,true,false,true],[2],[true]⟩, ⟨[false,false,false,true,false],[2],[true,false,false]⟩, 42098366286914242008, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6)]⟩
private def e106 : PadEdge := ⟨⟨[true,true,true,true,false],[2],[true]⟩, ⟨[false,true,true,true,true],[0],[true]⟩, 514674749720171776812, [
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.fR,8)]⟩
private def e107 : PadEdge := ⟨⟨[true,true,true,true,true],[1],[false]⟩, ⟨[false,true,true,true,true],[2],[]⟩, 15980235194447223818, [
  (.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,8),(.fR,7),(.tR,6)]⟩
private def e108 : PadEdge := ⟨⟨[true,true,true,true,true],[2],[false]⟩, ⟨[true,true,true,true,true],[2],[]⟩, 783065554991241990, [
  (.fR,7)]⟩
private def e109 : PadEdge := ⟨⟨[true,true,true,true,true],[2],[true]⟩, ⟨[false,false,false,true,true],[2],[true,true,true]⟩, 84144325253659407486, [
  (.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e110 : PadEdge := ⟨⟨[false,false,false,false,false],[0],[false,true]⟩, ⟨[true,false,false,false,false],[0],[true]⟩, 41342408321559135306, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.fR,8)]⟩
private def e111 : PadEdge := ⟨⟨[false,false,false,false,false],[0],[true,false]⟩, ⟨[false,false,false,false,false],[0],[true]⟩, 45492553889680332762, [
  (.fR,8)]⟩
private def e112 : PadEdge := ⟨⟨[false,false,false,false,false],[1],[false,false]⟩, ⟨[false,false,false,false,false],[1],[]⟩, 33445493792930139642, [
  (.fR,8),(.fR,7)]⟩
private def e113 : PadEdge := ⟨⟨[false,false,false,false,false],[1],[false,true]⟩, ⟨[true,false,false,false,false],[2],[false,false]⟩, 17064982822524913158, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6)]⟩
private def e114 : PadEdge := ⟨⟨[false,false,false,false,false],[2],[true,false]⟩, ⟨[false,false,false,false,false],[2],[true]⟩, 3125243936999787858, [
  (.fR,8)]⟩
private def e115 : PadEdge := ⟨⟨[false,false,false,false,false],[2],[true,false]⟩, ⟨[true,false,false,false,true],[1],[false]⟩, 9703007656698302976, [
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,8),(.tR,7),(.f2,6)]⟩
private def e116 : PadEdge := ⟨⟨[false,false,false,false,false],[2],[true,true]⟩, ⟨[false,false,true,false,true],[0],[false,true,false]⟩, 798403638219977353008, [
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),
  (.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩
private def e117 : PadEdge := ⟨⟨[false,false,false,false,true],[0],[false,true]⟩, ⟨[true,false,false,false,true],[2],[false]⟩, 23617888610655228366, [
  (.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.fR,8)]⟩
private def e118 : PadEdge := ⟨⟨[false,false,false,false,true],[1],[false,true]⟩, ⟨[true,false,false,true,false],[0],[true,false]⟩, 21927233644752027144, [
  (.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e119 : PadEdge := ⟨⟨[false,false,false,false,true],[2],[false,false]⟩, ⟨[false,false,false,false,true],[2],[false]⟩, 2238351718103963112, [
  (.fR,8)]⟩
private def e120 : PadEdge := ⟨⟨[false,false,false,false,true],[2],[true,false]⟩, ⟨[true,false,false,true,false],[2],[true]⟩, 286789214762811702, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6)]⟩
private def e121 : PadEdge := ⟨⟨[false,false,false,false,true],[2],[true,true]⟩, ⟨[true,false,false,true,false],[2],[true,true]⟩, 41444286509627140134, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e122 : PadEdge := ⟨⟨[false,false,false,false,true],[2],[true,true]⟩, ⟨[false,false,true,true,false],[0],[true,false,true]⟩, 5053898573278239444, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),
  (.f1,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩
private def e123 : PadEdge := ⟨⟨[false,false,false,true,false],[0],[false,true]⟩, ⟨[true,false,false,true,true],[0],[true,false]⟩, 16651488557934304914, [
  (.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e124 : PadEdge := ⟨⟨[false,false,false,true,false],[1],[false,false]⟩, ⟨[false,false,false,true,false],[1],[false]⟩, 5460895844364246180, [
  (.fR,8)]⟩
private def e125 : PadEdge := ⟨⟨[false,false,false,true,false],[1],[false,true]⟩, ⟨[true,false,false,true,true],[2],[false]⟩, 27822558459414541338, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.fR,8)]⟩
private def e126 : PadEdge := ⟨⟨[false,false,false,true,false],[2],[true,true]⟩, ⟨[true,false,true,false,false],[1],[false,true]⟩, 5526481806034737210, [
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e127 : PadEdge := ⟨⟨[false,false,false,true,true],[1],[false,false]⟩, ⟨[false,false,false,true,true],[1],[false]⟩, 11893707321304373724, [
  (.fR,8)]⟩
private def e128 : PadEdge := ⟨⟨[false,false,false,true,true],[2],[true,false]⟩, ⟨[true,false,true,false,true],[2],[true]⟩, 45559574820541005810, [
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6)]⟩
private def e129 : PadEdge := ⟨⟨[false,false,false,true,true],[2],[true,true]⟩, ⟨[true,false,true,false,true],[2],[true,true]⟩, 5406344214942227646, [
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e130 : PadEdge := ⟨⟨[false,false,true,false,false],[0],[false,true]⟩, ⟨[true,false,true,true,false],[0],[true]⟩, 5548922713448623890, [
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.fR,8)]⟩
private def e131 : PadEdge := ⟨⟨[false,false,true,false,false],[2],[false,false]⟩, ⟨[false,false,true,false,false],[2],[false]⟩, 1111122309331591578, [
  (.fR,8)]⟩
private def e132 : PadEdge := ⟨⟨[false,false,true,false,false],[2],[false,false]⟩, ⟨[false,false,true,false,false],[2],[]⟩, 22158494695932115020, [
  (.fR,8),(.fR,7)]⟩
private def e133 : PadEdge := ⟨⟨[false,false,true,false,false],[2],[true,false]⟩, ⟨[false,false,true,false,false],[2],[true]⟩, 3461208533626763802, [
  (.fR,8)]⟩
private def e134 : PadEdge := ⟨⟨[false,false,true,false,false],[2],[true,true]⟩, ⟨[true,false,true,true,true],[1],[false,true]⟩, 52361247335018029302, [
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e135 : PadEdge := ⟨⟨[false,false,true,false,true],[0],[false,true]⟩, ⟨[true,false,true,true,true],[2],[false]⟩, 752700815659956640398, [
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.fR,8)]⟩
private def e136 : PadEdge := ⟨⟨[false,false,true,false,true],[0],[true,false]⟩, ⟨[false,false,true,false,true],[0],[true]⟩, 56541632505379530222, [
  (.fR,8)]⟩
private def e137 : PadEdge := ⟨⟨[false,false,true,false,true],[0],[true,false]⟩, ⟨[true,false,true,true,true],[2],[true]⟩, 16445239992733411890, [
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6)]⟩
private def e138 : PadEdge := ⟨⟨[false,false,true,false,true],[1],[false,false]⟩, ⟨[false,false,true,false,true],[1],[]⟩, 10310335804374645276, [
  (.fR,8),(.fR,7)]⟩
private def e139 : PadEdge := ⟨⟨[false,false,true,false,true],[1],[false,true]⟩, ⟨[true,true,false,false,false],[0],[true,false]⟩, 30501317478962881722, [
  (.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e140 : PadEdge := ⟨⟨[false,false,true,false,true],[1],[true,true]⟩, ⟨[true,true,false,false,false],[1],[false,true]⟩, 37743170630131853538, [
  (.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e141 : PadEdge := ⟨⟨[false,false,true,false,true],[2],[true,true]⟩, ⟨[true,true,false,false,false],[2],[true,true]⟩, 43507681609188858894, [
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e142 : PadEdge := ⟨⟨[false,false,true,true,false],[0],[true,false]⟩, ⟨[false,false,true,true,false],[0],[true]⟩, 23270243193737953521, [
  (.fR,8)]⟩
private def e143 : PadEdge := ⟨⟨[false,false,true,true,false],[2],[true,true]⟩, ⟨[true,true,false,true,false],[1],[false,true]⟩, 68621912679966494274, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e144 : PadEdge := ⟨⟨[false,false,true,true,true],[0],[true,false]⟩, ⟨[false,false,true,true,true],[0],[true]⟩, 60076810326229348917, [
  (.fR,8)]⟩
private def e145 : PadEdge := ⟨⟨[false,false,true,true,true],[1],[false,false]⟩, ⟨[false,false,true,true,true],[1],[false]⟩, 803628595565689740, [
  (.fR,8)]⟩
private def e146 : PadEdge := ⟨⟨[false,false,true,true,true],[1],[false,true]⟩, ⟨[true,true,false,true,true],[0],[true]⟩, 19650430398116951550, [
  (.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.fR,8)]⟩
private def e147 : PadEdge := ⟨⟨[false,false,true,true,true],[1],[true,true]⟩, ⟨[true,true,false,true,true],[1],[false,true]⟩, 865386183587899485, [
  (.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e148 : PadEdge := ⟨⟨[false,false,true,true,true],[2],[true,false]⟩, ⟨[true,true,false,true,true],[2],[true]⟩, 38353321554825564912, [
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6)]⟩
private def e149 : PadEdge := ⟨⟨[false,true,false,false,false],[0],[true,false]⟩, ⟨[false,true,false,false,false],[0],[true]⟩, 4952730633482375463, [
  (.fR,8)]⟩
private def e150 : PadEdge := ⟨⟨[false,true,false,false,false],[1],[false,true]⟩, ⟨[true,true,true,false,false],[2],[false,false]⟩, 11100301283456116800, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6)]⟩
private def e151 : PadEdge := ⟨⟨[false,true,false,false,false],[1],[true,true]⟩, ⟨[true,true,true,false,false],[2],[true,true]⟩, 10085701938173870877, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e152 : PadEdge := ⟨⟨[false,true,false,false,false],[1],[true,true]⟩, ⟨[false,true,true,false,true],[2],[false,false,true]⟩, 12614383277237224086, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),
  (.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e153 : PadEdge := ⟨⟨[false,true,false,false,false],[2],[true,false]⟩, ⟨[false,true,false,false,false],[2],[true]⟩, 59687835208368179322, [
  (.fR,8)]⟩
private def e154 : PadEdge := ⟨⟨[false,true,false,false,true],[0],[true,false]⟩, ⟨[true,true,true,false,true],[2],[true]⟩, 16610574300988061811, [
  (.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6)]⟩
private def e155 : PadEdge := ⟨⟨[false,true,false,false,true],[2],[true,false]⟩, ⟨[true,true,true,true,false],[2],[true]⟩, 10112838495008562690, [
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),(.t2,6)]⟩
private def e156 : PadEdge := ⟨⟨[false,true,false,true,false],[1],[false,false]⟩, ⟨[false,true,false,true,false],[1],[]⟩, 69372266460659702520, [
  (.fR,8),(.fR,7)]⟩
private def e157 : PadEdge := ⟨⟨[false,true,false,true,false],[2],[true,false]⟩, ⟨[false,true,false,true,false],[2],[true]⟩, 44373219303530605602, [
  (.fR,8)]⟩
private def e158 : PadEdge := ⟨⟨[false,true,false,true,true],[0],[false,true]⟩, ⟨[false,false,false,false,false],[1],[false,false,false]⟩, 29874753939119659032, [
  (.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6)]⟩
private def e159 : PadEdge := ⟨⟨[false,true,false,true,true],[1],[false,true]⟩, ⟨[false,false,false,false,false],[1],[true,true,false]⟩, 42082504148082138000, [
  (.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e160 : PadEdge := ⟨⟨[false,true,false,true,true],[1],[true,true]⟩, ⟨[true,false,false,false,true],[0],[false,true,false]⟩, 36525887200713911442, [
  (.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩
private def e161 : PadEdge := ⟨⟨[false,true,false,true,true],[2],[true,true]⟩, ⟨[false,false,false,false,false],[2],[true,true,true]⟩, 27855397614888657378, [
  (.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e162 : PadEdge := ⟨⟨[false,true,true,false,false],[0],[false,true]⟩, ⟨[false,false,false,false,true],[0],[false,true]⟩, 25728344609965159272, [
  (.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.fR,9)]⟩
private def e163 : PadEdge := ⟨⟨[false,true,true,false,false],[0],[true,false]⟩, ⟨[false,true,true,false,false],[0],[true]⟩, 49179085693712799696, [
  (.fR,8)]⟩
private def e164 : PadEdge := ⟨⟨[false,true,true,false,false],[1],[false,false]⟩, ⟨[false,true,true,false,false],[1],[]⟩, 1566131109982483980, [
  (.fR,8),(.fR,7)]⟩
private def e165 : PadEdge := ⟨⟨[false,true,true,false,false],[2],[true,true]⟩, ⟨[false,false,false,false,true],[2],[false,false,true]⟩, 91435078200438086868, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e166 : PadEdge := ⟨⟨[false,true,true,false,true],[1],[false,true]⟩, ⟨[false,false,false,true,false],[0],[false,true,false]⟩, 21907621728724692270, [
  (.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩
private def e167 : PadEdge := ⟨⟨[false,true,true,false,true],[2],[false,false]⟩, ⟨[false,true,true,false,true],[2],[false]⟩, 136325017325877483564, [
  (.fR,8)]⟩
private def e168 : PadEdge := ⟨⟨[false,true,true,false,true],[2],[true,true]⟩, ⟨[false,false,false,true,false],[1],[false,true,true]⟩, 17110368710309287710, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e169 : PadEdge := ⟨⟨[false,true,true,false,true],[2],[true,true]⟩, ⟨[true,false,false,true,true],[2],[false,false,true]⟩, 37158963981079088160, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e170 : PadEdge := ⟨⟨[false,true,true,true,false],[0],[true,false]⟩, ⟨[false,true,true,true,false],[0],[true]⟩, 31601804888662850370, [
  (.fR,8)]⟩
private def e171 : PadEdge := ⟨⟨[false,true,true,true,false],[2],[true,false]⟩, ⟨[false,true,true,true,false],[2],[true]⟩, 8124774693155010798, [
  (.fR,8)]⟩
private def e172 : PadEdge := ⟨⟨[false,true,true,true,true],[0],[false,true]⟩, ⟨[false,false,false,true,true],[1],[false,false]⟩, 16592100651251825664, [
  (.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.fR,9)]⟩
private def e173 : PadEdge := ⟨⟨[false,true,true,true,true],[0],[true,false]⟩, ⟨[false,false,false,true,true],[1],[false,true]⟩, 48551209742654250288, [
  (.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e174 : PadEdge := ⟨⟨[false,true,true,true,true],[1],[false,false]⟩, ⟨[false,true,true,true,true],[1],[]⟩, 762502514416794240, [
  (.fR,8),(.fR,7)]⟩
private def e175 : PadEdge := ⟨⟨[false,true,true,true,true],[1],[false,true]⟩, ⟨[false,false,false,true,true],[1],[true,true,false]⟩, 1260728646548713206, [
  (.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e176 : PadEdge := ⟨⟨[false,true,true,true,true],[2],[true,false]⟩, ⟨[false,true,true,true,true],[2],[true]⟩, 8451474648932655540, [
  (.fR,8)]⟩
private def e177 : PadEdge := ⟨⟨[false,true,true,true,true],[2],[true,true]⟩, ⟨[false,false,false,true,true],[2],[true,true,true]⟩, 53210579276213930298, [
  (.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e178 : PadEdge := ⟨⟨[true,false,false,false,false],[0],[false,true]⟩, ⟨[false,false,true,false,false],[0],[false,true,false]⟩, 22489355732836393374, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩
private def e179 : PadEdge := ⟨⟨[true,false,false,false,false],[1],[false,true]⟩, ⟨[false,false,true,false,false],[1],[false,false,false]⟩, 78879510322985766756, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6)]⟩
private def e180 : PadEdge := ⟨⟨[true,false,false,false,false],[2],[false,false]⟩, ⟨[true,false,false,false,false],[2],[]⟩, 17064982822524913158, [
  (.fR,8),(.fR,7)]⟩
private def e181 : PadEdge := ⟨⟨[true,false,false,false,false],[2],[true,true]⟩, ⟨[false,false,true,false,false],[2],[false,false,true]⟩, 47465210606838656034, [
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e182 : PadEdge := ⟨⟨[true,false,false,false,false],[2],[true,true]⟩, ⟨[true,false,true,true,true],[0],[false,true,false]⟩, 53273691348098182452, [
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩
private def e183 : PadEdge := ⟨⟨[true,false,false,false,true],[1],[false,true]⟩, ⟨[false,false,true,false,true],[0],[false,true]⟩, 7925569442128323222, [
  (.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.fR,9)]⟩
private def e184 : PadEdge := ⟨⟨[true,false,false,false,true],[2],[false,false]⟩, ⟨[true,false,false,false,true],[2],[]⟩, 9271993411087482042, [
  (.fR,8),(.fR,7)]⟩
private def e185 : PadEdge := ⟨⟨[true,false,false,false,true],[2],[true,true]⟩, ⟨[false,false,true,false,true],[1],[false,true,true]⟩, 7205477941580049132, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e186 : PadEdge := ⟨⟨[true,false,false,false,true],[2],[true,true]⟩, ⟨[true,true,false,false,false],[0],[true,false,true]⟩, 3461208533626763802, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩
private def e187 : PadEdge := ⟨⟨[true,false,false,true,false],[0],[false,true]⟩, ⟨[false,false,true,false,true],[1],[true,true]⟩, 21457394311757281950, [
  (.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.fR,9)]⟩
private def e188 : PadEdge := ⟨⟨[true,false,false,true,false],[0],[true,false]⟩, ⟨[true,false,false,true,false],[0],[true]⟩, 2269933892879705775, [
  (.fR,8)]⟩
private def e189 : PadEdge := ⟨⟨[true,false,false,true,false],[1],[false,true]⟩, ⟨[false,false,true,false,true],[2],[true,false,false]⟩, 19541484757699250250, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6)]⟩
private def e190 : PadEdge := ⟨⟨[true,false,false,true,true],[0],[true,false]⟩, ⟨[true,false,false,true,true],[0],[true]⟩, 36308788309806626283, [
  (.fR,8)]⟩
private def e191 : PadEdge := ⟨⟨[true,false,false,true,true],[1],[false,false]⟩, ⟨[true,false,false,true,true],[1],[]⟩, 3132262219964967960, [
  (.fR,8),(.fR,7)]⟩
private def e192 : PadEdge := ⟨⟨[true,false,false,true,true],[1],[false,true]⟩, ⟨[false,false,true,true,false],[1],[true,true,false]⟩, 43764849534132551814, [
  (.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e193 : PadEdge := ⟨⟨[true,false,false,true,true],[2],[true,true]⟩, ⟨[false,false,true,true,false],[2],[true,true,true]⟩, 98722342413183338988, [
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e194 : PadEdge := ⟨⟨[true,false,false,true,true],[2],[true,true]⟩, ⟨[true,true,false,true,false],[1],[false,true,true]⟩, 13194911050244569878, [
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e195 : PadEdge := ⟨⟨[true,false,true,false,false],[0],[true,false]⟩, ⟨[false,false,true,true,true],[0],[true,false]⟩, 53900881635594644952, [
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e196 : PadEdge := ⟨⟨[true,false,true,false,false],[1],[false,false]⟩, ⟨[true,false,true,false,false],[1],[]⟩, 4698393329947451940, [
  (.fR,8),(.fR,7)]⟩
private def e197 : PadEdge := ⟨⟨[true,false,true,false,false],[1],[true,true]⟩, ⟨[false,false,true,true,true],[1],[false,true,true]⟩, 18016548685550370558, [
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e198 : PadEdge := ⟨⟨[true,false,true,false,false],[2],[true,true]⟩, ⟨[false,false,true,true,true],[2],[false,false,true]⟩, 37269959898629750334, [
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e199 : PadEdge := ⟨⟨[true,false,true,false,true],[0],[false,true]⟩, ⟨[false,false,true,true,true],[2],[true,false]⟩, 58390779430539995052, [
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.fR,9)]⟩
private def e200 : PadEdge := ⟨⟨[true,false,true,false,true],[0],[true,false]⟩, ⟨[true,false,true,false,true],[0],[true]⟩, 322711794847136457606, [
  (.fR,8)]⟩
private def e201 : PadEdge := ⟨⟨[true,false,true,false,true],[0],[true,false]⟩, ⟨[false,false,true,true,true],[2],[true,true]⟩, 145997178281371903416, [
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e202 : PadEdge := ⟨⟨[true,false,true,false,true],[1],[false,true]⟩, ⟨[false,true,false,false,false],[0],[false,true,false]⟩, 3663465321765040398, [
  (.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩
private def e203 : PadEdge := ⟨⟨[true,false,true,false,true],[2],[true,true]⟩, ⟨[true,true,true,false,false],[2],[false,false,true]⟩, 10683686242838613828, [
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),
  (.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e204 : PadEdge := ⟨⟨[true,false,true,true,false],[0],[false,true]⟩, ⟨[false,true,false,false,false],[1],[true,true]⟩, 5548922713448623890, [
  (.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.fR,9)]⟩
private def e205 : PadEdge := ⟨⟨[true,false,true,true,false],[1],[false,true]⟩, ⟨[false,true,false,false,false],[2],[true,false]⟩, 86376923045464408350, [
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.fR,9)]⟩
private def e206 : PadEdge := ⟨⟨[true,false,true,true,true],[0],[true,false]⟩, ⟨[true,false,true,true,true],[0],[true]⟩, 2884288223077912518, [
  (.fR,8)]⟩
private def e207 : PadEdge := ⟨⟨[true,false,true,true,true],[1],[false,false]⟩, ⟨[true,false,true,true,true],[1],[]⟩, 762502514416794240, [
  (.fR,8),(.fR,7)]⟩
private def e208 : PadEdge := ⟨⟨[true,false,true,true,true],[1],[false,true]⟩, ⟨[false,true,false,false,true],[1],[true,true]⟩, 10608085788778674204, [
  (.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.fR,9)]⟩
private def e209 : PadEdge := ⟨⟨[true,false,true,true,true],[2],[true,false]⟩, ⟨[false,true,false,false,true],[2],[true,true]⟩, 23514668518232276928, [
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e210 : PadEdge := ⟨⟨[true,false,true,true,true],[2],[true,true]⟩, ⟨[false,true,false,false,true],[2],[true,true,true]⟩, 139161174082629359892, [
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e211 : PadEdge := ⟨⟨[true,true,false,false,false],[0],[false,true]⟩, ⟨[false,true,false,true,false],[0],[false,true]⟩, 27945995691195396228, [
  (.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.fR,9)]⟩
private def e212 : PadEdge := ⟨⟨[true,true,false,false,false],[1],[false,true]⟩, ⟨[false,true,false,true,false],[1],[false,false]⟩, 71700900085058980740, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.fR,9)]⟩
private def e213 : PadEdge := ⟨⟨[true,true,false,false,false],[2],[true,false]⟩, ⟨[true,true,false,false,false],[2],[true]⟩, 15047191760408538402, [
  (.fR,8)]⟩
private def e214 : PadEdge := ⟨⟨[true,true,false,false,false],[2],[true,true]⟩, ⟨[false,true,false,true,false],[2],[false,false,true]⟩, 108291622921034836920, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e215 : PadEdge := ⟨⟨[true,true,false,false,true],[0],[true,false]⟩, ⟨[true,true,false,false,true],[0],[true]⟩, 48539358492884989140, [
  (.fR,8)]⟩
private def e216 : PadEdge := ⟨⟨[true,true,false,false,true],[0],[true,false]⟩, ⟨[false,true,false,true,false],[2],[true,true]⟩, 9569638737395903946, [
  (.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e217 : PadEdge := ⟨⟨[true,true,false,false,true],[1],[true,true]⟩, ⟨[false,true,false,true,true],[0],[true,false,true]⟩, 17151162501962471073, [
  (.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩
private def e218 : PadEdge := ⟨⟨[true,true,false,false,true],[2],[true,false]⟩, ⟨[true,true,false,false,true],[2],[true]⟩, 4990266115305891738, [
  (.fR,8)]⟩
private def e219 : PadEdge := ⟨⟨[true,true,false,false,true],[2],[true,true]⟩, ⟨[false,true,false,true,true],[1],[false,true,true]⟩, 25382751491899009038, [
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e220 : PadEdge := ⟨⟨[true,true,false,false,true],[2],[true,true]⟩, ⟨[true,false,false,false,false],[2],[true,true,false]⟩, 129852037607566180014, [
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.fR,10)]⟩
private def e221 : PadEdge := ⟨⟨[true,true,false,true,false],[0],[false,true]⟩, ⟨[false,true,false,true,true],[1],[true,true,false]⟩, 15834366472595229477, [
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e222 : PadEdge := ⟨⟨[true,true,false,true,false],[0],[false,true]⟩, ⟨[false,true,false,true,true],[1],[true,true]⟩, 37391273384301810927, [
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.fR,9)]⟩
private def e223 : PadEdge := ⟨⟨[true,true,false,true,false],[1],[false,false]⟩, ⟨[true,true,false,true,false],[1],[]⟩, 2328633624399278220, [
  (.fR,8),(.fR,7)]⟩
private def e224 : PadEdge := ⟨⟨[true,true,false,true,false],[1],[false,true]⟩, ⟨[false,true,false,true,true],[2],[true,false,false]⟩, 45471503670307942542, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6)]⟩
private def e225 : PadEdge := ⟨⟨[true,true,false,true,false],[1],[true,true]⟩, ⟨[false,true,false,true,true],[2],[true,true,true]⟩, 16699752656183128962, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e226 : PadEdge := ⟨⟨[true,true,false,true,true],[1],[false,false]⟩, ⟨[true,true,false,true,true],[1],[]⟩, 1566131109982483980, [
  (.fR,8),(.fR,7)]⟩
private def e227 : PadEdge := ⟨⟨[true,true,false,true,true],[2],[true,true]⟩, ⟨[false,true,true,false,false],[2],[true,true,true]⟩, 69474403090930383078, [
  (.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e228 : PadEdge := ⟨⟨[true,true,false,true,true],[2],[true,true]⟩, ⟨[false,false,true,false,true],[2],[true,true,true]⟩, 255270576853599104676, [
  (.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),
  (.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.fR,11),(.fR,10)]⟩
private def e229 : PadEdge := ⟨⟨[true,true,true,false,false],[0],[true,false]⟩, ⟨[true,true,true,false,false],[0],[true]⟩, 33143745629952317109, [
  (.fR,8)]⟩
private def e230 : PadEdge := ⟨⟨[true,true,true,false,false],[2],[false,false]⟩, ⟨[true,true,true,false,false],[2],[false]⟩, 1767235818012290754, [
  (.fR,8)]⟩
private def e231 : PadEdge := ⟨⟨[true,true,true,false,false],[2],[false,false]⟩, ⟨[true,true,true,false,false],[2],[]⟩, 9333065465443826046, [
  (.fR,8),(.fR,7)]⟩
private def e232 : PadEdge := ⟨⟨[true,true,true,false,false],[2],[true,false]⟩, ⟨[false,true,true,false,true],[2],[false,false]⟩, 136325017325877483564, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6)]⟩
private def e233 : PadEdge := ⟨⟨[true,true,true,false,false],[2],[true,true]⟩, ⟨[false,false,false,true,false],[0],[true,true,true]⟩, 8927692166740574760, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩
private def e234 : PadEdge := ⟨⟨[true,true,true,false,true],[0],[true,false]⟩, ⟨[true,true,true,false,true],[0],[true]⟩, 3168929820104431593, [
  (.fR,8)]⟩
private def e235 : PadEdge := ⟨⟨[true,true,true,false,true],[2],[true,false]⟩, ⟨[false,true,true,true,false],[1],[false,true]⟩, 8124774693155010798, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e236 : PadEdge := ⟨⟨[true,true,true,false,true],[2],[true,true]⟩, ⟨[false,true,true,true,false],[1],[false,true,true]⟩, 24388386982877591358, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e237 : PadEdge := ⟨⟨[true,true,true,false,true],[2],[true,true]⟩, ⟨[true,false,true,false,false],[0],[true,true,true]⟩, 14424956587438628208, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),
  (.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩
private def e238 : PadEdge := ⟨⟨[true,true,true,true,false],[1],[false,true]⟩, ⟨[false,true,true,true,false],[2],[true,false,false]⟩, 25808906159589387372, [
  (.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6)]⟩
private def e239 : PadEdge := ⟨⟨[true,true,true,true,true],[0],[true,false]⟩, ⟨[false,true,true,true,true],[1],[false,true]⟩, 1260728646548713206, [
  (.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e240 : PadEdge := ⟨⟨[true,true,true,true,true],[2],[true,false]⟩, ⟨[true,true,true,true,true],[2],[true]⟩, 11659482001553484960, [
  (.fR,8)]⟩
private def e241 : PadEdge := ⟨⟨[false,false,false,false,false],[0],[true,true,true]⟩, ⟨[true,false,false,false,false],[1],[false,true,true]⟩, 1914390044994971514, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e242 : PadEdge := ⟨⟨[false,false,false,false,false],[1],[false,false,false]⟩, ⟨[false,false,false,false,false],[1],[false,false]⟩, 31879362682947655662, [
  (.fR,9)]⟩
private def e243 : PadEdge := ⟨⟨[false,false,false,false,false],[1],[false,true,true]⟩, ⟨[true,false,false,false,false],[2],[false,false,true]⟩, 14429551658615700666, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e244 : PadEdge := ⟨⟨[false,false,false,false,false],[1],[false,true,true]⟩, ⟨[false,false,true,false,false],[1],[true,false,true]⟩, 783065554991241990, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.fR,10)]⟩
private def e245 : PadEdge := ⟨⟨[false,false,false,false,false],[2],[false,false,true]⟩, ⟨[true,false,false,false,true],[0],[false,true]⟩, 3438466714138692984, [
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.fR,9)]⟩
private def e246 : PadEdge := ⟨⟨[false,false,false,false,false],[2],[true,true,false]⟩, ⟨[false,false,false,false,false],[2],[true,true]⟩, 783065554991241990, [
  (.fR,9)]⟩
private def e247 : PadEdge := ⟨⟨[false,false,false,false,true],[0],[false,true,false]⟩, ⟨[true,false,false,false,true],[2],[false,false]⟩, 9271993411087482042, [
  (.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6)]⟩
private def e248 : PadEdge := ⟨⟨[false,false,false,false,true],[0],[true,false,true]⟩, ⟨[true,false,false,false,true],[2],[true,false]⟩, 16576249342087666338, [
  (.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.fR,9)]⟩
private def e249 : PadEdge := ⟨⟨[false,false,false,false,true],[1],[true,false,true]⟩, ⟨[true,false,false,true,false],[1],[false,false]⟩, 5460895844364246180, [
  (.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.fR,9)]⟩
private def e250 : PadEdge := ⟨⟨[false,false,false,false,true],[2],[false,false,true]⟩, ⟨[true,false,false,true,false],[1],[true,true,false]⟩, 51066099640257648510, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e251 : PadEdge := ⟨⟨[false,false,false,false,true],[2],[false,true,true]⟩, ⟨[true,false,false,true,false],[2],[false,false,true]⟩, 1128805322320052970, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e252 : PadEdge := ⟨⟨[false,false,false,false,true],[2],[true,true,true]⟩, ⟨[true,false,false,true,false],[2],[true,true,true]⟩, 54018987451401345840, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e253 : PadEdge := ⟨⟨[false,false,false,true,false],[0],[false,true,false]⟩, ⟨[false,false,false,true,false],[0],[false,true]⟩, 26124156229840486398, [
  (.fR,9)]⟩
private def e254 : PadEdge := ⟨⟨[false,false,false,true,false],[0],[true,false,true]⟩, ⟨[true,false,false,true,true],[1],[false,false,false]⟩, 1592690039651475642, [
  (.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6)]⟩
private def e255 : PadEdge := ⟨⟨[false,false,false,true,false],[1],[true,true,false]⟩, ⟨[true,false,false,true,true],[2],[true,true]⟩, 125111130790301736378, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e256 : PadEdge := ⟨⟨[false,false,false,true,false],[2],[false,false,true]⟩, ⟨[true,false,true,false,false],[0],[false,true,false]⟩, 44529823621434256188, [
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩
private def e257 : PadEdge := ⟨⟨[false,false,false,true,false],[2],[true,false,false]⟩, ⟨[false,false,false,true,false],[2],[true,false]⟩, 9351040951180244046, [
  (.fR,9)]⟩
private def e258 : PadEdge := ⟨⟨[false,false,false,true,false],[2],[true,true,true]⟩, ⟨[true,false,true,false,false],[1],[false,true,true]⟩, 68165489591831468118, [
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e259 : PadEdge := ⟨⟨[false,false,false,true,true],[0],[false,false,true]⟩, ⟨[true,false,true,false,false],[1],[true,true,false]⟩, 469839332994745194, [
  (.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e260 : PadEdge := ⟨⟨[false,false,false,true,true],[0],[true,true,true]⟩, ⟨[true,false,true,false,false],[2],[true,true,true]⟩, 7672268111070911022, [
  (.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e261 : PadEdge := ⟨⟨[false,false,false,true,true],[1],[false,true,true]⟩, ⟨[true,false,true,false,true],[0],[true,false,true]⟩, 64864466860141296840, [
  (.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩
private def e262 : PadEdge := ⟨⟨[false,false,false,true,true],[1],[true,false,true]⟩, ⟨[true,false,true,false,true],[1],[false,false]⟩, 3132262219964967960, [
  (.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.fR,9)]⟩
private def e263 : PadEdge := ⟨⟨[false,false,false,true,true],[2],[false,false,true]⟩, ⟨[true,false,true,false,true],[1],[true,true]⟩, 9555375055054233204, [
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.fR,9)]⟩
private def e264 : PadEdge := ⟨⟨[false,false,false,true,true],[2],[true,false,false]⟩, ⟨[false,false,false,true,true],[2],[true,false]⟩, 32747325335733997962, [
  (.fR,9)]⟩
private def e265 : PadEdge := ⟨⟨[false,false,true,false,false],[0],[true,false,false]⟩, ⟨[false,false,true,false,false],[0],[true,false]⟩, 14983559302436190696, [
  (.fR,9)]⟩
private def e266 : PadEdge := ⟨⟨[false,false,true,false,false],[0],[true,true,true]⟩, ⟨[true,false,true,true,false],[1],[false,true,true]⟩, 20572000525530169884, [
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e267 : PadEdge := ⟨⟨[false,false,true,false,false],[1],[false,false,false]⟩, ⟨[false,false,true,false,false],[1],[false,false]⟩, 6264524439929935920, [
  (.fR,9)]⟩
private def e268 : PadEdge := ⟨⟨[false,false,true,false,false],[1],[false,false,false]⟩, ⟨[false,false,true,false,false],[1],[false]⟩, 72614985883055830836, [
  (.fR,9),(.fR,8)]⟩
private def e269 : PadEdge := ⟨⟨[false,false,true,false,false],[1],[false,true,true]⟩, ⟨[true,false,true,true,false],[2],[false,false,true]⟩, 27508857899356446240, [
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e270 : PadEdge := ⟨⟨[false,false,true,false,false],[1],[true,true,false]⟩, ⟨[false,false,true,false,false],[1],[true,true]⟩, 17151162501962471073, [
  (.fR,9)]⟩
private def e271 : PadEdge := ⟨⟨[false,false,true,false,false],[1],[true,true,false]⟩, ⟨[true,false,true,true,false],[2],[true,true]⟩, 18080570665699947960, [
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e272 : PadEdge := ⟨⟨[false,false,true,false,false],[2],[true,false,false]⟩, ⟨[false,false,true,false,false],[2],[true]⟩, 6938419176144610590, [
  (.fR,9),(.fR,8)]⟩
private def e273 : PadEdge := ⟨⟨[false,false,true,false,false],[2],[true,true,false]⟩, ⟨[false,false,true,false,false],[2],[true,true]⟩, 33882308847795659898, [
  (.fR,9)]⟩
private def e274 : PadEdge := ⟨⟨[false,false,true,false,false],[2],[true,true,true]⟩, ⟨[true,false,true,true,true],[1],[false,true,true]⟩, 55540448321974196910, [
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e275 : PadEdge := ⟨⟨[false,false,true,false,true],[0],[false,true,false]⟩, ⟨[false,false,true,false,true],[0],[false,true]⟩, 780083453581619963982, [
  (.fR,9)]⟩
private def e276 : PadEdge := ⟨⟨[false,false,true,false,true],[0],[true,false,false]⟩, ⟨[false,false,true,false,true],[0],[true]⟩, 1566131109982483980, [
  (.fR,9),(.fR,8)]⟩
private def e277 : PadEdge := ⟨⟨[false,false,true,false,true],[0],[true,false,true]⟩, ⟨[true,false,true,true,true],[2],[true,false,false]⟩, 6938419176144610590, [
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6)]⟩
private def e278 : PadEdge := ⟨⟨[false,false,true,false,true],[1],[true,false,true]⟩, ⟨[true,true,false,false,false],[1],[false,false]⟩, 1566131109982483980, [
  (.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6),(.fR,9)]⟩
private def e279 : PadEdge := ⟨⟨[false,false,true,false,true],[2],[false,false,true]⟩, ⟨[true,true,false,false,false],[1],[true,true,false]⟩, 23197640109076576704, [
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e280 : PadEdge := ⟨⟨[false,false,true,false,true],[2],[false,false,true]⟩, ⟨[true,true,false,false,false],[1],[true,true]⟩, 18016548685550370558, [
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.fR,9)]⟩
private def e281 : PadEdge := ⟨⟨[false,false,true,false,true],[2],[true,false,false]⟩, ⟨[false,false,true,false,true],[2],[true]⟩, 12603065581554639660, [
  (.fR,9),(.fR,8)]⟩
private def e282 : PadEdge := ⟨⟨[false,false,true,false,true],[2],[true,true,true]⟩, ⟨[true,true,false,false,false],[2],[true,true,true]⟩, 163070923510386783438, [
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e283 : PadEdge := ⟨⟨[false,false,true,false,true],[2],[true,true,true]⟩, ⟨[true,false,false,false,false],[0],[false,true,false]⟩, 51432703726979527722, [
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),
  (.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.fR,11),(.fR,10)]⟩
private def e284 : PadEdge := ⟨⟨[false,false,true,true,false],[0],[false,true,false]⟩, ⟨[true,true,false,false,true],[0],[true,false]⟩, 27321012458990506230, [
  (.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e285 : PadEdge := ⟨⟨[false,false,true,true,false],[0],[true,true,true]⟩, ⟨[false,false,false,false,false],[1],[false,false,false]⟩, 2004608743827996630, [
  (.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.fR,11),(.fR,10)]⟩
private def e286 : PadEdge := ⟨⟨[false,false,true,true,false],[1],[false,false,false]⟩, ⟨[false,false,true,true,false],[1],[false]⟩, 4202495034692157738, [
  (.fR,9),(.fR,8)]⟩
private def e287 : PadEdge := ⟨⟨[false,false,true,true,false],[1],[false,true,true]⟩, ⟨[true,true,false,false,true],[2],[false,false,true]⟩, 56569213550037357504, [
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e288 : PadEdge := ⟨⟨[false,false,true,true,false],[2],[false,false,true]⟩, ⟨[true,true,false,true,false],[0],[false,true]⟩, 36649390514809374066, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.fR,9)]⟩
private def e289 : PadEdge := ⟨⟨[false,false,true,true,false],[2],[false,true,true]⟩, ⟨[true,true,false,true,false],[0],[true,false,true]⟩, 750552009658927806, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩
private def e290 : PadEdge := ⟨⟨[false,false,true,true,false],[2],[true,false,false]⟩, ⟨[false,false,true,true,false],[2],[true]⟩, 18870486983444776782, [
  (.fR,9),(.fR,8)]⟩
private def e291 : PadEdge := ⟨⟨[false,false,true,true,true],[0],[true,false,false]⟩, ⟨[false,false,true,true,true],[0],[true]⟩, 5053898573278239444, [
  (.fR,9),(.fR,8)]⟩
private def e292 : PadEdge := ⟨⟨[false,false,true,true,true],[0],[true,false,true]⟩, ⟨[true,true,false,true,false],[2],[true,false]⟩, 3461208533626763802, [
  (.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.fR,9)]⟩
private def e293 : PadEdge := ⟨⟨[false,false,true,true,true],[0],[true,true,true]⟩, ⟨[true,true,false,true,false],[2],[true,true,true]⟩, 572337912682842228, [
  (.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e294 : PadEdge := ⟨⟨[false,false,true,true,true],[1],[true,true,false]⟩, ⟨[true,true,false,true,true],[1],[false,true]⟩, 11417404589548045299, [
  (.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6)]⟩
private def e295 : PadEdge := ⟨⟨[false,false,true,true,true],[2],[true,false,false]⟩, ⟨[false,false,true,true,true],[2],[true]⟩, 58241138404645342002, [
  (.fR,9),(.fR,8)]⟩
private def e296 : PadEdge := ⟨⟨[false,false,true,true,true],[2],[true,true,false]⟩, ⟨[true,true,false,true,true],[2],[true,true]⟩, 61403258326514533038, [
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e297 : PadEdge := ⟨⟨[false,false,true,true,true],[2],[true,true,true]⟩, ⟨[true,true,false,true,true],[2],[true,true,true]⟩, 127757734363962358788, [
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e298 : PadEdge := ⟨⟨[false,true,false,false,false],[0],[false,false,true]⟩, ⟨[true,true,true,false,false],[0],[false,true]⟩, 939678665989490388, [
  (.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.fR,9)]⟩
private def e299 : PadEdge := ⟨⟨[false,true,false,false,false],[0],[false,true,false]⟩, ⟨[false,true,false,false,false],[0],[false,true]⟩, 31688042898267285720, [
  (.fR,9)]⟩
private def e300 : PadEdge := ⟨⟨[false,true,false,false,false],[1],[false,true,true]⟩, ⟨[true,true,true,false,false],[2],[false,false,true]⟩, 12552383419789013268, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e301 : PadEdge := ⟨⟨[false,true,false,false,false],[1],[true,false,true]⟩, ⟨[true,true,true,false,false],[2],[true,false,false]⟩, 783065554991241990, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6)]⟩
private def e302 : PadEdge := ⟨⟨[false,true,false,false,false],[1],[true,true,false]⟩, ⟨[true,true,true,false,false],[2],[true,true]⟩, 13040964166077244611, [
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e303 : PadEdge := ⟨⟨[false,true,false,false,false],[2],[false,false,true]⟩, ⟨[true,true,true,false,true],[0],[false,true,false]⟩, 45192422119634721216, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩
private def e304 : PadEdge := ⟨⟨[false,true,false,false,false],[2],[false,true,true]⟩, ⟨[true,true,true,false,true],[0],[true,false,true]⟩, 1592690039651475642, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩
private def e305 : PadEdge := ⟨⟨[false,true,false,false,false],[2],[true,true,true]⟩, ⟨[false,false,false,true,false],[1],[true,true,false]⟩, 71856935202166060512, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.fR,11),(.fR,10)]⟩
private def e306 : PadEdge := ⟨⟨[false,true,false,false,true],[0],[true,true,true]⟩, ⟨[true,true,true,false,true],[2],[true,true,true]⟩, 1414475942675390064, [
  (.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e307 : PadEdge := ⟨⟨[false,true,false,false,true],[1],[true,true,false]⟩, ⟨[false,true,false,false,true],[1],[true,true]⟩, 5677690529595897384, [
  (.fR,9)]⟩
private def e308 : PadEdge := ⟨⟨[false,true,false,false,true],[2],[false,false,true]⟩, ⟨[true,true,true,true,false],[1],[true,true,false]⟩, 2793402306517984866, [
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e309 : PadEdge := ⟨⟨[false,true,false,false,true],[2],[true,true,true]⟩, ⟨[true,true,true,true,false],[2],[true,true,true]⟩, 127323612190136197632, [
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e310 : PadEdge := ⟨⟨[false,true,false,true,false],[0],[false,true,false]⟩, ⟨[true,true,true,true,true],[0],[true,false]⟩, 1260728646548713206, [
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e311 : PadEdge := ⟨⟨[false,true,false,true,false],[0],[true,false,true]⟩, ⟨[true,true,true,true,true],[1],[false,false,false]⟩, 20037457875714430140, [
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.f2,6)]⟩
private def e312 : PadEdge := ⟨⟨[false,true,false,true,false],[0],[true,true,true]⟩, ⟨[false,false,false,true,true],[2],[false,false,true]⟩, 9500030079423416988, [
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),
  (.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.fR,11),(.fR,10)]⟩
private def e313 : PadEdge := ⟨⟨[false,true,false,true,false],[1],[false,true,true]⟩, ⟨[true,true,true,true,true],[2],[false,false,true]⟩, 23264926208198193804, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e314 : PadEdge := ⟨⟨[false,true,false,true,false],[1],[false,true,true]⟩, ⟨[false,true,true,true,true],[2],[false,true,true]⟩, 1409517998984235582, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),
  (.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.fR,10)]⟩
private def e315 : PadEdge := ⟨⟨[false,true,false,true,false],[1],[true,false,true]⟩, ⟨[true,true,true,true,true],[2],[true,false]⟩, 24774522810014387496, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.fR,9)]⟩
private def e316 : PadEdge := ⟨⟨[false,true,false,true,false],[2],[false,false,true]⟩, ⟨[false,false,false,false,false],[0],[false,false,true]⟩, 469839332994745194, [
  (.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.fR,10)]⟩
private def e317 : PadEdge := ⟨⟨[false,true,false,true,false],[2],[false,true,true]⟩, ⟨[true,false,false,false,false],[0],[true,false]⟩, 286667292327505134, [
  (.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),
  (.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.fR,10),(.fR,9)]⟩
private def e318 : PadEdge := ⟨⟨[false,true,false,true,false],[2],[true,false,false]⟩, ⟨[false,true,false,true,false],[2],[true,false]⟩, 32747325335733997962, [
  (.fR,9)]⟩
private def e319 : PadEdge := ⟨⟨[false,true,false,true,false],[2],[true,true,false]⟩, ⟨[false,true,false,true,false],[2],[true,true]⟩, 5053898573278239444, [
  (.fR,9)]⟩
private def e320 : PadEdge := ⟨⟨[false,true,false,true,false],[2],[true,true,true]⟩, ⟨[true,false,true,true,false],[1],[false,true,false]⟩, 31971328764027260934, [
  (.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),
  (.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),
  (.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.fR,10)]⟩
private def e321 : PadEdge := ⟨⟨[false,true,false,true,true],[2],[false,false,true]⟩, ⟨[false,false,false,false,false],[2],[false,true,true]⟩, 939678665989490388, [
  (.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.fR,10)]⟩
private def e322 : PadEdge := ⟨⟨[false,true,false,true,true],[2],[false,false,true]⟩, ⟨[true,false,false,false,true],[0],[true,false,true]⟩, 51241623744874568226, [
  (.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩
private def e323 : PadEdge := ⟨⟨[false,true,false,true,true],[2],[false,true,true]⟩, ⟨[true,false,false,false,true],[0],[true,true,true]⟩, 842138029992547836, [
  (.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩
private def e324 : PadEdge := ⟨⟨[false,true,false,true,true],[2],[true,false,false]⟩, ⟨[false,true,false,true,true],[2],[true,false]⟩, 11625893967796607640, [
  (.fR,9)]⟩
private def e325 : PadEdge := ⟨⟨[false,true,false,true,true],[2],[true,false,false]⟩, ⟨[false,true,false,true,true],[2],[true]⟩, 1098284366777336940, [
  (.fR,9),(.fR,8)]⟩
private def e326 : PadEdge := ⟨⟨[false,true,true,false,false],[0],[false,true,false]⟩, ⟨[false,true,true,false,false],[0],[false,true]⟩, 3512969383604055036, [
  (.fR,9)]⟩
private def e327 : PadEdge := ⟨⟨[false,true,true,false,false],[0],[true,true,true]⟩, ⟨[false,true,false,true,false],[0],[false,true,false]⟩, 42773834135254234698, [
  (.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),
  (.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),
  (.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.fR,11),(.fR,10)]⟩
private def e328 : PadEdge := ⟨⟨[false,true,true,false,false],[1],[false,false,false]⟩, ⟨[false,true,true,false,false],[1],[false]⟩, 2604341723034540018, [
  (.fR,9),(.fR,8)]⟩
private def e329 : PadEdge := ⟨⟨[false,true,true,false,false],[1],[false,true,true]⟩, ⟨[true,false,false,true,false],[0],[false,false,true]⟩, 13203276837130465518, [
  (.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),
  (.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.fR,10)]⟩
private def e330 : PadEdge := ⟨⟨[false,true,true,false,false],[1],[true,false,true]⟩, ⟨[false,false,false,false,true],[1],[false,true]⟩, 1566131109982483980, [
  (.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.fR,10),
  (.fR,9)]⟩
private def e331 : PadEdge := ⟨⟨[false,true,true,false,false],[2],[false,false,true]⟩, ⟨[false,false,false,false,true],[1],[true,false,true]⟩, 7810092509337972150, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.fR,10)]⟩
private def e332 : PadEdge := ⟨⟨[false,true,true,false,true],[0],[true,true,true]⟩, ⟨[true,false,false,false,false],[1],[false,true]⟩, 21071914627849751334, [
  (.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),
  (.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),
  (.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),
  (.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),
  (.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.f2,9),
  (.t1,8),(.t2,7),(.f2,6),(.fR,10),(.fR,9)]⟩
private def e333 : PadEdge := ⟨⟨[false,true,true,false,true],[2],[false,true,true]⟩, ⟨[true,false,false,true,true],[1],[true,false,true]⟩, 2349196664973725970, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),
  (.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.fR,10)]⟩
private def e334 : PadEdge := ⟨⟨[false,true,true,true,false],[0],[false,true,false]⟩, ⟨[false,false,false,true,false],[1],[true,true,false]⟩, 927367301329314150, [
  (.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e335 : PadEdge := ⟨⟨[false,true,true,true,false],[2],[false,false,true]⟩, ⟨[true,false,true,false,false],[1],[true,true,false]⟩, 17666798715523731156, [
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),
  (.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e336 : PadEdge := ⟨⟨[false,true,true,true,true],[0],[false,false,true]⟩, ⟨[true,false,true,false,false],[2],[true,true,true]⟩, 33264820431183180834, [
  (.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),
  (.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e337 : PadEdge := ⟨⟨[false,true,true,true,true],[0],[false,true,false]⟩, ⟨[false,true,true,true,true],[0],[false,true]⟩, 9048191227269906984, [
  (.fR,9)]⟩
private def e338 : PadEdge := ⟨⟨[false,true,true,true,true],[0],[true,false,true]⟩, ⟨[false,false,false,true,true],[1],[false,true]⟩, 1592690039651475642, [
  (.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.fR,10),
  (.fR,9)]⟩
private def e339 : PadEdge := ⟨⟨[false,true,true,true,true],[2],[false,false,false]⟩, ⟨[false,true,true,true,true],[2],[false]⟩, 783065554991241990, [
  (.fR,9),(.fR,8)]⟩
private def e340 : PadEdge := ⟨⟨[false,true,true,true,true],[2],[false,false,true]⟩, ⟨[false,false,false,true,true],[2],[false,true,true]⟩, 469839332994745194, [
  (.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.fR,10)]⟩
private def e341 : PadEdge := ⟨⟨[false,true,true,true,true],[2],[true,false,false]⟩, ⟨[false,true,true,true,true],[2],[true]⟩, 25808906159589387372, [
  (.fR,9),(.fR,8)]⟩
private def e342 : PadEdge := ⟨⟨[false,true,true,true,true],[2],[true,true,false]⟩, ⟨[false,false,false,true,true],[2],[true,true,true]⟩, 783065554991241990, [
  (.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e343 : PadEdge := ⟨⟨[false,true,true,true,true],[2],[true,true,true]⟩, ⟨[true,true,false,false,true],[2],[false,false,false]⟩, 44170620741925420338, [
  (.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),
  (.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),
  (.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),
  (.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),
  (.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),
  (.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,14),(.tR,13),(.f2,12),
  (.f1,11),(.f0,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.fR,12),(.fR,11),(.fR,10)]⟩
private def e344 : PadEdge := ⟨⟨[true,false,false,false,false],[0],[false,true,false]⟩, ⟨[true,false,false,false,false],[0],[false,true]⟩, 54540794133875015298, [
  (.fR,9)]⟩
private def e345 : PadEdge := ⟨⟨[true,false,false,false,false],[0],[true,false,true]⟩, ⟨[false,false,true,false,false],[0],[true,false,false]⟩, 14983559302436190696, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.fR,10)]⟩
private def e346 : PadEdge := ⟨⟨[true,false,false,false,false],[0],[true,true,true]⟩, ⟨[true,true,true,false,true],[0],[true,false,false]⟩, 183172040667240060, [
  (.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),
  (.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),
  (.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),
  (.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.fR,10)]⟩
private def e347 : PadEdge := ⟨⟨[true,false,false,false,false],[1],[true,true,false]⟩, ⟨[false,false,true,false,false],[1],[false,true,true]⟩, 47011968687190950438, [
  (.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e348 : PadEdge := ⟨⟨[true,false,false,false,false],[2],[true,true,false]⟩, ⟨[true,false,false,false,false],[2],[true,true]⟩, 129068972052574938024, [
  (.fR,9)]⟩
private def e349 : PadEdge := ⟨⟨[true,false,false,false,true],[0],[false,false,true]⟩, ⟨[false,false,true,false,false],[2],[false,true,true]⟩, 469839332994745194, [
  (.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.fR,10)]⟩
private def e350 : PadEdge := ⟨⟨[true,false,false,false,true],[0],[true,false,true]⟩, ⟨[false,false,true,false,false],[2],[true,true,false]⟩, 34665374402786901888, [
  (.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.fR,10)]⟩
private def e351 : PadEdge := ⟨⟨[true,false,false,false,true],[1],[true,false,true]⟩, ⟨[false,false,true,false,true],[0],[true,false,false]⟩, 1566131109982483980, [
  (.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.fR,10)]⟩
private def e352 : PadEdge := ⟨⟨[true,false,false,false,true],[1],[true,true,false]⟩, ⟨[false,false,true,false,true],[0],[true,false,true]⟩, 6938419176144610590, [
  (.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩
private def e353 : PadEdge := ⟨⟨[true,false,false,false,true],[2],[false,false,true]⟩, ⟨[false,false,true,false,true],[0],[true,true,true]⟩, 22486390570525141398, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩
private def e354 : PadEdge := ⟨⟨[true,false,false,false,true],[2],[false,false,true]⟩, ⟨[true,false,true,true,true],[2],[true,true,true]⟩, 2871802114266331338, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),
  (.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e355 : PadEdge := ⟨⟨[true,false,false,false,true],[2],[false,true,true]⟩, ⟨[true,true,false,false,false],[0],[false,false,true]⟩, 469839332994745194, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.fR,10)]⟩
private def e356 : PadEdge := ⟨⟨[true,false,false,false,true],[2],[false,true,true]⟩, ⟨[false,true,false,true,false],[0],[false,false,true]⟩, 469839332994745194, [
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),
  (.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.fR,10)]⟩
private def e357 : PadEdge := ⟨⟨[true,false,false,true,false],[0],[false,false,true]⟩, ⟨[true,true,false,false,false],[1],[false,false,false]⟩, 13673116170125210712, [
  (.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.f2,6)]⟩
private def e358 : PadEdge := ⟨⟨[true,false,false,true,false],[1],[false,true,false]⟩, ⟨[true,false,false,true,false],[1],[false,true]⟩, 28418219014656386808, [
  (.fR,9)]⟩
private def e359 : PadEdge := ⟨⟨[true,false,false,true,false],[1],[false,true,true]⟩, ⟨[true,true,false,false,false],[2],[false,true,true]⟩, 280712676664182612, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.fR,10)]⟩
private def e360 : PadEdge := ⟨⟨[true,false,false,true,false],[1],[false,true,true]⟩, ⟨[true,true,true,true,true],[2],[true,true,false]⟩, 40709581035031086246, [
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),
  (.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),
  (.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.fR,10)]⟩
private def e361 : PadEdge := ⟨⟨[true,false,false,true,false],[2],[false,false,true]⟩, ⟨[true,true,false,false,true],[0],[false,true,false]⟩, 3878774193771303498, [
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),
  (.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6)]⟩
private def e362 : PadEdge := ⟨⟨[true,false,false,true,false],[2],[true,true,true]⟩, ⟨[true,false,false,false,false],[1],[false,true]⟩, 97827878107921769034, [
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),
  (.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),
  (.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.fR,10),
  (.fR,9)]⟩
private def e363 : PadEdge := ⟨⟨[true,false,false,true,true],[0],[false,false,true]⟩, ⟨[false,false,true,true,false],[0],[true,true,true]⟩, 1321522600841175120, [
  (.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩
private def e364 : PadEdge := ⟨⟨[true,false,false,true,true],[0],[false,false,true]⟩, ⟨[true,true,false,false,true],[1],[false,true,true]⟩, 12249887836614424074, [
  (.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),
  (.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e365 : PadEdge := ⟨⟨[true,false,false,true,true],[0],[false,true,false]⟩, ⟨[true,false,false,true,true],[0],[false,true]⟩, 15726773846922989958, [
  (.fR,9)]⟩
private def e366 : PadEdge := ⟨⟨[true,false,false,true,true],[0],[false,true,false]⟩, ⟨[false,false,true,true,false],[1],[false,false,false]⟩, 4202495034692157738, [
  (.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.f2,6)]⟩
private def e367 : PadEdge := ⟨⟨[true,false,false,true,true],[1],[false,false,false]⟩, ⟨[true,false,false,true,true],[1],[false]⟩, 1592690039651475642, [
  (.fR,9),(.fR,8)]⟩
private def e368 : PadEdge := ⟨⟨[true,false,false,true,true],[2],[false,false,true]⟩, ⟨[true,true,false,true,false],[0],[true,false,true]⟩, 15825697332428738532, [
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),
  (.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩
private def e369 : PadEdge := ⟨⟨[true,false,true,false,false],[0],[false,true,false]⟩, ⟨[true,false,true,false,false],[0],[false,true]⟩, 32373541987268861628, [
  (.fR,9)]⟩
private def e370 : PadEdge := ⟨⟨[true,false,true,false,false],[0],[true,false,true]⟩, ⟨[false,false,true,true,true],[0],[true,false,false]⟩, 5053898573278239444, [
  (.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.fR,10)]⟩
private def e371 : PadEdge := ⟨⟨[true,false,true,false,false],[1],[false,true,true]⟩, ⟨[false,true,true,false,false],[0],[true,true,true]⟩, 61461519385114269324, [
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),
  (.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩
private def e372 : PadEdge := ⟨⟨[true,false,true,false,false],[2],[false,false,true]⟩, ⟨[false,false,true,true,true],[1],[true,false,true]⟩, 1566131109982483980, [
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.fR,10)]⟩
private def e373 : PadEdge := ⟨⟨[true,false,true,false,false],[2],[false,true,true]⟩, ⟨[true,true,false,true,true],[1],[false,true,false]⟩, 1317931978650615552, [
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.fR,10)]⟩
private def e374 : PadEdge := ⟨⟨[true,false,true,false,false],[2],[true,true,false]⟩, ⟨[false,false,true,true,true],[2],[false,false,true]⟩, 783065554991241990, [
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e375 : PadEdge := ⟨⟨[true,false,true,false,true],[0],[false,true,false]⟩, ⟨[false,false,true,true,true],[2],[true,false,false]⟩, 77111625388090118784, [
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.t2,6)]⟩
private def e376 : PadEdge := ⟨⟨[true,false,true,false,true],[0],[true,false,true]⟩, ⟨[false,false,true,true,true],[2],[true,true,false]⟩, 61403258326514533038, [
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.fR,10)]⟩
private def e377 : PadEdge := ⟨⟨[true,false,true,false,true],[0],[true,true,true]⟩, ⟨[true,true,true,false,false],[2],[true,false]⟩, 15083922576763935984, [
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),
  (.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),
  (.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,14),(.f2,13),
  (.t1,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,15),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),
  (.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),
  (.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),
  (.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),
  (.f0,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,14),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),
  (.f1,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.fR,11),(.fR,10),
  (.fR,9)]⟩
private def e378 : PadEdge := ⟨⟨[true,false,true,false,true],[1],[false,true,true]⟩, ⟨[true,true,true,false,false],[0],[true,false]⟩, 33715054519306341318, [
  (.t1,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.fR,10),(.fR,9)]⟩
private def e379 : PadEdge := ⟨⟨[true,false,true,false,true],[1],[true,true,false]⟩, ⟨[true,false,true,false,true],[1],[true,true]⟩, 7595787446908237869, [
  (.fR,9)]⟩
private def e380 : PadEdge := ⟨⟨[true,false,true,false,true],[2],[false,false,true]⟩, ⟨[false,true,false,false,false],[0],[true,true,true]⟩, 3328865987670361578, [
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩
private def e381 : PadEdge := ⟨⟨[true,false,true,false,true],[2],[false,false,true]⟩, ⟨[true,true,true,false,false],[1],[false,true,true]⟩, 27357895534424836518, [
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6)]⟩
private def e382 : PadEdge := ⟨⟨[true,false,true,false,true],[2],[false,true,true]⟩, ⟨[true,true,true,false,false],[1],[true,false,true]⟩, 1566131109982483980, [
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.fR,10)]⟩
private def e383 : PadEdge := ⟨⟨[true,false,true,true,false],[1],[false,true,false]⟩, ⟨[true,false,true,true,false],[1],[false,true]⟩, 45554147321473341306, [
  (.fR,9)]⟩
private def e384 : PadEdge := ⟨⟨[true,false,true,true,false],[1],[false,true,true]⟩, ⟨[true,true,true,false,true],[0],[true,true,true]⟩, 14241784546771388148, [
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),
  (.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩
private def e385 : PadEdge := ⟨⟨[true,false,true,true,false],[1],[true,false,true]⟩, ⟨[false,true,false,false,false],[2],[true,true]⟩, 783065554991241990, [
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.fR,10),
  (.fR,9)]⟩
private def e386 : PadEdge := ⟨⟨[true,false,true,true,false],[1],[true,true,false]⟩, ⟨[true,false,true,true,false],[1],[true,true]⟩, 865386183587899485, [
  (.fR,9)]⟩
private def e387 : PadEdge := ⟨⟨[true,false,true,true,false],[1],[true,true,false]⟩, ⟨[false,true,false,false,false],[2],[true,true,true]⟩, 31482058760996607030, [
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
private def e388 : PadEdge := ⟨⟨[true,false,true,true,false],[2],[false,false,true]⟩, ⟨[false,true,false,false,true],[0],[false,false,true]⟩, 469839332994745194, [
  (.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.fR,10)]⟩
private def e389 : PadEdge := ⟨⟨[true,false,true,true,false],[2],[true,false,false]⟩, ⟨[true,false,true,true,false],[2],[true,false]⟩, 6938419176144610590, [
  (.fR,9)]⟩
private def e390 : PadEdge := ⟨⟨[true,false,true,true,true],[0],[false,true,false]⟩, ⟨[true,false,true,true,true],[0],[false,true]⟩, 1806875506376734398, [
  (.fR,9)]⟩
private def e391 : PadEdge := ⟨⟨[true,false,true,true,true],[1],[false,true,true]⟩, ⟨[true,true,true,true,false],[1],[false,true,false]⟩, 23015503853071402506, [
  (.t1,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),
  (.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.fR,10)]⟩
private def e392 : PadEdge := ⟨⟨[true,false,true,true,true],[2],[false,false,true]⟩, ⟨[false,true,false,false,true],[2],[false,true,true]⟩, 2440782685307346000, [
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.fR,10)]⟩
private def e393 : PadEdge := ⟨⟨[true,false,true,true,true],[2],[false,true,true]⟩, ⟨[true,true,true,true,false],[2],[false,true,true]⟩, 378253312661125164, [
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),
  (.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.fR,10)]⟩
private def e394 : PadEdge := ⟨⟨[true,true,false,false,false],[0],[true,true,true]⟩, ⟨[true,false,false,true,false],[2],[false,true,true]⟩, 658965989325307776, [
  (.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),
  (.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),
  (.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),
  (.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),
  (.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),
  (.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),
  (.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12),(.fR,11),(.tR,10),(.f2,9),
  (.f1,8),(.t0,7),(.t1,6),(.fR,10)]⟩
private def e395 : PadEdge := ⟨⟨[true,true,false,false,false],[1],[false,false,false]⟩, ⟨[true,true,false,false,false],[1],[false]⟩, 13673116170125210712, [
  (.fR,9),(.fR,8)]⟩
private def e396 : PadEdge := ⟨⟨[true,true,false,false,false],[2],[false,false,true]⟩, ⟨[false,true,false,true,false],[1],[true,false,true]⟩, 26340653919996871476, [
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.fR,10)]⟩
private def e397 : PadEdge := ⟨⟨[true,true,false,false,true],[0],[true,false,true]⟩, ⟨[false,true,false,true,false],[2],[true,true,false]⟩, 5053898573278239444, [
  (.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.fR,10)]⟩
private def e398 : PadEdge := ⟨⟨[true,true,false,false,true],[1],[true,true,false]⟩, ⟨[false,true,false,true,true],[0],[true,false,true]⟩, 4478985413403434709, [
  (.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6)]⟩
private def e399 : PadEdge := ⟨⟨[true,true,false,false,true],[2],[false,false,false]⟩, ⟨[true,true,false,false,true],[2],[false]⟩, 44170620741925420338, [
  (.fR,9),(.fR,8)]⟩
private def e400 : PadEdge := ⟨⟨[true,true,false,false,true],[2],[false,false,true]⟩, ⟨[false,true,false,true,true],[0],[true,true,true]⟩, 8244606023753753250, [
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩
private def e401 : PadEdge := ⟨⟨[true,true,false,false,true],[2],[true,true,false]⟩, ⟨[true,true,false,false,true],[2],[true,true]⟩, 178190660463688401630, [
  (.fR,9)]⟩
private def e402 : PadEdge := ⟨⟨[true,true,false,false,true],[2],[true,true,true]⟩, ⟨[true,true,true,false,true],[2],[true,true,true]⟩, 108370019125197803754, [
  (.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),
  (.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),
  (.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),
  (.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12),(.fR,11),(.fR,10),(.tR,9),
  (.t2,8),(.t2,7),(.t2,6)]⟩
private def e403 : PadEdge := ⟨⟨[true,true,false,true,false],[0],[false,true,false]⟩, ⟨[true,true,false,true,false],[0],[false,true]⟩, 6163903004191994466, [
  (.fR,9)]⟩
private def e404 : PadEdge := ⟨⟨[true,true,false,true,false],[1],[true,false,true]⟩, ⟨[false,true,false,true,true],[2],[true,true,false]⟩, 783065554991241990, [
  (.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.fR,10)]⟩
private def e405 : PadEdge := ⟨⟨[true,true,false,true,false],[1],[true,true,false]⟩, ⟨[true,true,false,true,false],[1],[true,true]⟩, 15834366472595229477, [
  (.fR,9)]⟩
private def e406 : PadEdge := ⟨⟨[true,true,false,true,false],[2],[true,true,true]⟩, ⟨[false,false,true,false,true],[1],[false,false]⟩, 7178073584409677316, [
  (.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),
  (.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),
  (.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),
  (.fR,11),(.fR,10),(.fR,9)]⟩
private def e407 : PadEdge := ⟨⟨[true,true,false,true,true],[0],[false,false,true]⟩, ⟨[false,true,true,false,false],[0],[true,true,true]⟩, 469839332994745194, [
  (.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩
private def e408 : PadEdge := ⟨⟨[true,true,false,true,true],[0],[false,true,false]⟩, ⟨[true,true,false,true,true],[0],[false,true]⟩, 8599057378748045184, [
  (.fR,9)]⟩
private def e409 : PadEdge := ⟨⟨[true,true,false,true,true],[0],[false,true,false]⟩, ⟨[false,true,true,false,false],[1],[false,false,false]⟩, 2604341723034540018, [
  (.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.f2,6)]⟩
private def e410 : PadEdge := ⟨⟨[true,true,false,true,true],[0],[true,false,true]⟩, ⟨[false,true,true,false,false],[1],[false,true]⟩, 16576249342087666338, [
  (.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.fR,10),
  (.fR,9)]⟩
private def e411 : PadEdge := ⟨⟨[true,true,false,true,true],[1],[false,true,false]⟩, ⟨[true,true,false,true,true],[1],[false,true]⟩, 1317931978650615552, [
  (.fR,9)]⟩
private def e412 : PadEdge := ⟨⟨[true,true,false,true,true],[1],[false,true,true]⟩, ⟨[false,false,false,false,true],[1],[false,true,true]⟩, 13600722751786560336, [
  (.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),
  (.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.fR,11),
  (.fR,10)]⟩
private def e413 : PadEdge := ⟨⟨[true,true,false,true,true],[2],[false,false,true]⟩, ⟨[false,true,true,false,false],[2],[false,true,true]⟩, 1220391342653673000, [
  (.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.fR,10)]⟩
private def e414 : PadEdge := ⟨⟨[true,true,false,true,true],[2],[false,false,true]⟩, ⟨[true,false,false,true,false],[1],[false,true,false]⟩, 28418219014656386808, [
  (.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),
  (.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.fR,10)]⟩
private def e415 : PadEdge := ⟨⟨[true,true,false,true,true],[2],[true,true,false]⟩, ⟨[true,true,false,true,true],[2],[true,true]⟩, 783065554991241990, [
  (.fR,9)]⟩
private def e416 : PadEdge := ⟨⟨[true,true,false,true,true],[2],[true,true,true]⟩, ⟨[true,true,true,false,false],[2],[true,false,false]⟩, 132044012420904080190, [
  (.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),
  (.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),
  (.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),(.f1,11),
  (.t0,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),
  (.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),
  (.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),
  (.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),(.f2,10),
  (.t1,9),(.f2,8),(.t1,7),(.t2,6),(.fR,11),(.fR,10)]⟩
private def e417 : PadEdge := ⟨⟨[true,true,true,false,false],[0],[true,true,true]⟩, ⟨[true,false,true,true,false],[1],[false,true,false]⟩, 13582818557446080372, [
  (.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),
  (.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),
  (.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),
  (.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),
  (.t0,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),
  (.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),
  (.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),
  (.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),
  (.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),
  (.f2,6),(.fR,10)]⟩
private def e418 : PadEdge := ⟨⟨[true,true,true,false,false],[1],[false,true,true]⟩, ⟨[true,false,false,true,true],[0],[false,false,true]⟩, 14511089103445089582, [
  (.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),
  (.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.fR,10)]⟩
private def e419 : PadEdge := ⟨⟨[true,true,true,false,false],[2],[false,false,true]⟩, ⟨[false,true,true,false,true],[1],[true,false,true]⟩, 783065554991241990, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.fR,10)]⟩
private def e420 : PadEdge := ⟨⟨[true,true,true,false,false],[2],[true,false,false]⟩, ⟨[true,true,true,false,false],[2],[true,false]⟩, 125888658799750711590, [
  (.fR,9)]⟩
private def e421 : PadEdge := ⟨⟨[true,true,true,false,false],[2],[true,true,true]⟩, ⟨[true,false,false,true,true],[1],[false,true,true]⟩, 27231827531627863728, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),
  (.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),
  (.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.fR,11),
  (.fR,10)]⟩
private def e422 : PadEdge := ⟨⟨[true,true,true,false,false],[2],[true,true,true]⟩, ⟨[true,true,false,false,true],[2],[true,true,false]⟩, 178190660463688401630, [
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),
  (.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),
  (.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),
  (.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.fR,10)]⟩
private def e423 : PadEdge := ⟨⟨[true,true,true,false,true],[0],[false,true,false]⟩, ⟨[true,true,true,false,true],[0],[false,true]⟩, 17533649353299724356, [
  (.fR,9)]⟩
private def e424 : PadEdge := ⟨⟨[true,true,true,false,true],[0],[true,false,false]⟩, ⟨[true,true,true,false,true],[0],[true]⟩, 183172040667240060, [
  (.fR,9),(.fR,8)]⟩
private def e425 : PadEdge := ⟨⟨[true,true,true,false,true],[2],[false,false,true]⟩, ⟨[false,true,true,true,false],[0],[true,true,true]⟩, 1255424055669663738, [
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.fR,10)]⟩
private def e426 : PadEdge := ⟨⟨[true,true,true,false,true],[2],[true,false,false]⟩, ⟨[true,true,true,false,true],[2],[true,false]⟩, 6938419176144610590, [
  (.fR,9)]⟩
private def e427 : PadEdge := ⟨⟨[true,true,true,true,false],[0],[false,true,false]⟩, ⟨[false,true,true,true,false],[1],[true,true,false]⟩, 2884288223077912518, [
  (.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e428 : PadEdge := ⟨⟨[true,true,true,true,false],[1],[false,true,false]⟩, ⟨[true,true,true,true,false],[1],[false,true]⟩, 23015503853071402506, [
  (.fR,9)]⟩
private def e429 : PadEdge := ⟨⟨[true,true,true,true,false],[2],[false,false,true]⟩, ⟨[false,true,true,true,true],[0],[false,false,true]⟩, 33264820431183180834, [
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.fR,10)]⟩
private def e430 : PadEdge := ⟨⟨[true,true,true,true,false],[2],[true,true,true]⟩, ⟨[true,true,true,true,true],[2],[true,true]⟩, 75494509919213549286, [
  (.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),
  (.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),
  (.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),
  (.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),
  (.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),
  (.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,13),(.fR,12),(.tR,11),(.f2,10),(.f1,9),
  (.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.t2,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),
  (.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),
  (.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,12),(.f2,11),(.t1,10),
  (.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12),(.fR,11),
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.fR,10),(.fR,9)]⟩
private def e431 : PadEdge := ⟨⟨[true,true,true,true,true],[0],[false,true,false]⟩, ⟨[true,true,true,true,true],[0],[false,true]⟩, 11285956631053808172, [
  (.fR,9)]⟩
private def e432 : PadEdge := ⟨⟨[true,true,true,true,true],[1],[false,false,false]⟩, ⟨[true,true,true,true,true],[1],[false,false]⟩, 2328633624399278220, [
  (.fR,9)]⟩
private def e433 : PadEdge := ⟨⟨[true,true,true,true,true],[1],[false,false,false]⟩, ⟨[true,true,true,true,true],[1],[false]⟩, 17708824251315151920, [
  (.fR,9),(.fR,8)]⟩
private def e434 : PadEdge := ⟨⟨[true,true,true,true,true],[1],[false,true,true]⟩, ⟨[true,false,true,false,true],[1],[true,true,false]⟩, 24690882566052180552, [
  (.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),
  (.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),
  (.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6)]⟩
private def e435 : PadEdge := ⟨⟨[true,true,true,true,true],[1],[true,false,true]⟩, ⟨[false,true,true,true,true],[2],[false,false,false]⟩, 783065554991241990, [
  (.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.fR,10)]⟩
private def e436 : PadEdge := ⟨⟨[true,true,true,true,true],[1],[true,true,false]⟩, ⟨[false,true,true,true,true],[2],[false,false,true]⟩, 5677690529595897384, [
  (.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6)]⟩
private def e437 : PadEdge := ⟨⟨[true,true,true,true,true],[2],[false,false,true]⟩, ⟨[true,false,true,false,true],[2],[false,true,true]⟩, 3543029077958407308, [
  (.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),
  (.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.fR,10)]⟩
private def e438 : PadEdge := ⟨⟨[true,true,true,true,true],[2],[false,true,true]⟩, ⟨[false,true,true,false,true],[1],[false,true,true]⟩, 658965989325307776, [
  (.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),
  (.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),
  (.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),
  (.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.fR,11),
  (.fR,10)]⟩
private def e439 : PadEdge := ⟨⟨[true,true,true,true,true],[2],[true,true,false]⟩, ⟨[true,true,true,true,true],[2],[true,true]⟩, 21421407172524383802, [
  (.fR,9)]⟩
private def e440 : PadEdge := ⟨⟨[true,true,true,true,true],[2],[true,true,false]⟩, ⟨[false,true,true,true,true],[2],[true,true,true]⟩, 18505108307515460454, [
  (.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6)]⟩
def chunk0 : List PadEdge := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
def chunk1 : List PadEdge := [e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40]
def chunk2 : List PadEdge := [e41,e42,e43,e44,e45,e46,e47,e48,e49,e50,e51,e52,e53,e54,e55,e56,e57,e58,e59,e60]
def chunk3 : List PadEdge := [e61,e62,e63,e64,e65,e66,e67,e68,e69,e70,e71,e72,e73,e74,e75,e76,e77,e78,e79,e80]
def chunk4 : List PadEdge := [e81,e82,e83,e84,e85,e86,e87,e88,e89,e90,e91,e92,e93,e94,e95,e96,e97,e98,e99,e100]
def chunk5 : List PadEdge := [e101,e102,e103,e104,e105,e106,e107,e108,e109,e110,e111,e112,e113,e114,e115,e116,e117,e118,e119,e120]
def chunk6 : List PadEdge := [e121,e122,e123,e124,e125,e126,e127,e128,e129,e130,e131,e132,e133,e134,e135,e136,e137,e138,e139,e140]
def chunk7 : List PadEdge := [e141,e142,e143,e144,e145,e146,e147,e148,e149,e150,e151,e152,e153,e154,e155,e156,e157,e158,e159,e160]
def chunk8 : List PadEdge := [e161,e162,e163,e164,e165,e166,e167,e168,e169,e170,e171,e172,e173,e174,e175,e176,e177,e178,e179,e180]
def chunk9 : List PadEdge := [e181,e182,e183,e184,e185,e186,e187,e188,e189,e190,e191,e192,e193,e194,e195,e196,e197,e198,e199,e200]
def chunk10 : List PadEdge := [e201,e202,e203,e204,e205,e206,e207,e208,e209,e210,e211,e212,e213,e214,e215,e216,e217,e218,e219,e220]
def chunk11 : List PadEdge := [e221,e222,e223,e224,e225,e226,e227,e228,e229,e230,e231,e232,e233,e234,e235,e236,e237,e238,e239,e240]
def chunk12 : List PadEdge := [e241,e242,e243,e244,e245,e246,e247,e248,e249,e250,e251,e252,e253,e254,e255,e256,e257,e258,e259,e260]
def chunk13 : List PadEdge := [e261,e262,e263,e264,e265,e266,e267,e268,e269,e270,e271,e272,e273,e274,e275,e276,e277,e278,e279,e280]
def chunk14 : List PadEdge := [e281,e282,e283,e284,e285,e286,e287,e288,e289,e290,e291,e292,e293,e294,e295,e296,e297,e298,e299,e300]
def chunk15 : List PadEdge := [e301,e302,e303,e304,e305,e306,e307,e308,e309,e310,e311,e312,e313,e314,e315,e316,e317,e318,e319,e320]
def chunk16 : List PadEdge := [e321,e322,e323,e324,e325,e326,e327,e328,e329,e330,e331,e332,e333,e334,e335,e336,e337,e338,e339,e340]
def chunk17 : List PadEdge := [e341,e342,e343,e344,e345,e346,e347,e348,e349,e350,e351,e352,e353,e354,e355,e356,e357,e358,e359,e360]
def chunk18 : List PadEdge := [e361,e362,e363,e364,e365,e366,e367,e368,e369,e370,e371,e372,e373,e374,e375,e376,e377,e378,e379,e380]
def chunk19 : List PadEdge := [e381,e382,e383,e384,e385,e386,e387,e388,e389,e390,e391,e392,e393,e394,e395,e396,e397,e398,e399,e400]
def chunk20 : List PadEdge := [e401,e402,e403,e404,e405,e406,e407,e408,e409,e410,e411,e412,e413,e414,e415,e416,e417,e418,e419,e420]
def chunk21 : List PadEdge := [e421,e422,e423,e424,e425,e426,e427,e428,e429,e430,e431,e432,e433,e434,e435,e436,e437,e438,e439,e440]
def rest : List PadEdge :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++
  chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21
private theorem valid_chunk0 : chunk0.all goodPadEdge = true := by decide
private theorem valid_chunk1 : chunk1.all goodPadEdge = true := by decide
private theorem valid_chunk2 : chunk2.all goodPadEdge = true := by decide
private theorem valid_chunk3 : chunk3.all goodPadEdge = true := by decide
private theorem valid_chunk4 : chunk4.all goodPadEdge = true := by decide
private theorem valid_chunk5 : chunk5.all goodPadEdge = true := by decide
private theorem valid_chunk6 : chunk6.all goodPadEdge = true := by decide
private theorem valid_chunk7 : chunk7.all goodPadEdge = true := by decide
private theorem valid_chunk8 : chunk8.all goodPadEdge = true := by decide
private theorem valid_chunk9 : chunk9.all goodPadEdge = true := by decide
private theorem valid_chunk10 : chunk10.all goodPadEdge = true := by decide
private theorem valid_chunk11 : chunk11.all goodPadEdge = true := by decide
private theorem valid_chunk12 : chunk12.all goodPadEdge = true := by decide
private theorem valid_chunk13 : chunk13.all goodPadEdge = true := by decide
private theorem valid_chunk14 : chunk14.all goodPadEdge = true := by decide
private theorem valid_chunk15 : chunk15.all goodPadEdge = true := by decide
private theorem valid_chunk16 : chunk16.all goodPadEdge = true := by decide
private theorem valid_chunk17 : chunk17.all goodPadEdge = true := by decide
private theorem valid_chunk18 : chunk18.all goodPadEdge = true := by decide
private theorem valid_chunk19 : chunk19.all goodPadEdge = true := by decide
private theorem valid_chunk20 : chunk20.all goodPadEdge = true := by decide
private theorem valid_chunk21 : chunk21.all goodPadEdge = true := by decide
theorem valid : (e0 :: rest).all goodPadEdge = true := by
  have h : goodPadEdge e0 = true := by decide
  simp only [rest, List.all_cons, List.all_append, h,
    valid_chunk0, valid_chunk1, valid_chunk2, valid_chunk3, valid_chunk4, valid_chunk5, valid_chunk6, valid_chunk7, valid_chunk8, valid_chunk9, valid_chunk10,
    valid_chunk11, valid_chunk12, valid_chunk13, valid_chunk14, valid_chunk15, valid_chunk16, valid_chunk17, valid_chunk18, valid_chunk19, valid_chunk20, valid_chunk21, Bool.and_self]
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
theorem shape : (e0 :: rest).all (goodShape 5 1) = true := by
  have h : (goodShape 5 1) e0 = true := by decide
  simp only [rest, List.all_cons, List.all_append, h,
    shape_chunk0, shape_chunk1, shape_chunk2, shape_chunk3, shape_chunk4, shape_chunk5, shape_chunk6, shape_chunk7, shape_chunk8, shape_chunk9, shape_chunk10,
    shape_chunk11, shape_chunk12, shape_chunk13, shape_chunk14, shape_chunk15, shape_chunk16, shape_chunk17, shape_chunk18, shape_chunk19, shape_chunk20, shape_chunk21, Bool.and_self]
def pos : Rule → ℕ
  | .t1 => 5
  | .f2 => 4
  | .f1 => 3
  | .t0 => 2
  | .l0 => 0
  | .fR => 6
  | .tR => 4
  | .t2 => 3
  | .l2 => 0
  | .l1 => 0
  | .f0 => 1
theorem uses (r : Rule) : (r, pos r) ∈ e0.path := by cases r <;> decide

theorem positive : 0 < e0.weight := by decide

end LogicUnity.Lanes.AstraC4.SourcePaddedRoutes
