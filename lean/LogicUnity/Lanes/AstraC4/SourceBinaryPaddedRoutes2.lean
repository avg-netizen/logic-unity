import LogicUnity.Lanes.AstraC4.PaddedBitModel

/-! Group 2 of the fixed binary-zero pad certificate. -/

namespace LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def e241 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,false,false,false,true]⟩, ⟨[true,true,false,true,false,true],[],[false,false,false,true,false]⟩,
  6377874686030241727059041158159188735253192030635165773759552, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e242 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,false,false,false,true]⟩, ⟨[true,true,false,true,false,true],[],[false,false,false,true]⟩,
  3130670998904300113681619164117412157397575240021714313788792, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12)]⟩


private def e243 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,false,true,false,true]⟩, ⟨[true,true,false,true,false,true],[],[false,true,false,false]⟩,
  807746540414239148255710297095924600373359068755855684302144, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12)]⟩


private def e244 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,false,true,true,true]⟩, ⟨[true,true,false,true,false,true],[],[false,true,false,true,true]⟩,
  883921101735494414886290960320951088241939394039101505527776, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e245 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,true,false,false,false]⟩, ⟨[false,false,true,true,true,false],[],[false,true,false]⟩,
  6999769064634241294748608116508524034922557913305746349061208, [
  (.fR,12),(.fR,11)]⟩


private def e246 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,true,false,true,true]⟩, ⟨[true,true,false,true,false,true],[],[true,false,false,false,true]⟩,
  11562852668242801634434025026566569475351264871847069547070152, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e247 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,true,true,true,false]⟩, ⟨[true,true,false,true,false,true],[],[true,false,true,true]⟩,
  10793813997148166727283897738624281141129037601683643802866568, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e248 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[false,true,true,true,true]⟩, ⟨[true,true,false,true,false,true],[],[true,false,true,true,true]⟩,
  4856866246106053557537340982757011360057509653007532451573168, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e249 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[true,false,false,true,true]⟩, ⟨[true,true,false,true,false,true],[],[true,true,true,false,true]⟩,
  5750766544679437934042395471996529258489043200412372328324008, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e250 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[true,true,true,false,true]⟩, ⟨[false,true,true,false,false,false],[],[true,false,false,true]⟩,
  15915698387181846722893320806913990293565166491511521771792752, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e251 : PadEdge :=
  ⟨⟨[false,false,true,true,true,false],[],[true,true,true,false,true]⟩, ⟨[false,false,false,false,true,false],[],[false,true,true,true,false]⟩,
  28527667793194645151088739371861556014933070918226730417075008, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e252 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,true,false]⟩, ⟨[false,false,true,true,true,true],[],[false,true]⟩,
  2716585720833228881330227711733624185629616552813573917213550, [
  (.fR,10)]⟩


private def e253 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,false,false]⟩, ⟨[false,false,true,true,true,true],[],[true,false]⟩,
  1603465059247663625719382087826470710740573157557107464271720, [
  (.fR,10)]⟩


private def e254 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,false,false,true]⟩, ⟨[true,false,false,true,false,false],[],[true,true,false,false,true]⟩,
  27439472437331016040453607203720845695503192052299987351602320, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.t2,10),
  (.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e255 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,false,true,true]⟩, ⟨[true,true,false,true,true,true],[],[false,false,false,true]⟩,
  36686876112462786651424307335896446960342375017999834060110704, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e256 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,true,true,true]⟩, ⟨[true,true,false,true,true,true],[],[false,true,true,true]⟩,
  44202538224107170561441965110762856416910151345588954857880320, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e257 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,false,false,true,true]⟩, ⟨[true,false,false,true,false,false],[],[false,false,true,true]⟩,
  4290827751110909697736162286294844325799206760528515413290328, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e258 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,false,true,true,true]⟩, ⟨[true,false,false,true,false,false],[],[false,true,false,false,true]⟩,
  985991806556026299968167138876171692878702389930348895697688, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13)]⟩


private def e259 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,false,true,true,true]⟩, ⟨[false,false,true,false,true,true],[],[false,false,true,true,true]⟩,
  12181802969807596177913611979802950224402254536092472365129600, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),
  (.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,13)]⟩


private def e260 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[false,true,true,true,true]⟩, ⟨[true,false,false,true,false,false],[],[true,false,false,true,true]⟩,
  979218626397212533627851977184951050474597432348530652706584, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13)]⟩


private def chunk0 : List PadEdge := [
  e241,e242,e243,e244,e245,e246,e247,e248,e249,e250,e251,e252,e253,e254,e255,e256,e257,e258,e259,e260]

private theorem valid_chunk0 : chunk0.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk0 : chunk0.all (goodShape 6 0) = true := by decide

private def e261 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,false,true,true,false]⟩, ⟨[true,true,false,true,true,true],[],[false,false,false,true]⟩,
  14020130561421556591914788489365143765887171270926331187033528, [
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e262 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,false,true,true,true]⟩, ⟨[true,false,false,true,false,false],[],[true,true,true,true]⟩,
  2116676114984297750102029833761948840040700608505323772256440, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e263 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,true,true,false,true]⟩, ⟨[true,true,false,true,true,true],[],[false,true,true,false,false]⟩,
  11501533089358875868084790943993058516978086400824744656648016, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e264 : PadEdge :=
  ⟨⟨[false,false,true,true,true,true],[],[true,true,true,true,false]⟩, ⟨[true,true,false,true,true,true],[],[false,true,true,true]⟩,
  10859575679286033697381159822130668351870022402044639469819440, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e265 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,false,true]⟩, ⟨[true,true,true,false,false,false],[],[false,true,false]⟩,
  9616397213290452839775689980114688443650865330776373982010592, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e266 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true,false]⟩, ⟨[false,true,false,false,false,false],[],[false,true]⟩,
  6921437112605453386782319712286228454643423081324604439055575, [
  (.fR,10)]⟩


private def e267 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,true,true]⟩, ⟨[false,false,true,true,false,false],[],[true,true,true]⟩,
  9930504586663756414131141922517687255548856967648330102822384, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),
  (.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.f0,8),
  (.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),
  (.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e268 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,false,true,true]⟩, ⟨[true,true,true,false,false,false],[],[false,true,false,true]⟩,
  53275652253400458293381722054066547781501114590094667088560, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e269 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true,false,false]⟩, ⟨[false,true,false,false,false,false],[],[false,true]⟩,
  4290827751110909697736162286294844325799206760528515413290328, [
  (.fR,11),(.fR,10)]⟩


private def e270 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true,true,false]⟩, ⟨[false,true,false,false,false,false],[],[false,true,true]⟩,
  7083031423799277637427188660006912271260988988523374955912768, [
  (.fR,11)]⟩


private def e271 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true,true,true]⟩, ⟨[true,true,true,false,false,false],[],[true,false,true,true]⟩,
  9476970791636981369958884281638210563106897417516952147593976, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e272 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true,true,true]⟩, ⟨[false,true,true,false,true,false],[],[true,false,false,false,true]⟩,
  6179513803844970543523393254131556509277415117288393279718400, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e273 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,true,true,false]⟩, ⟨[false,false,true,true,false,false],[],[true,true,true]⟩,
  26101723906473621785138357912939312964598206181663295664840080, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),
  (.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),
  (.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12),(.tR,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),
  (.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e274 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true,false,true,true]⟩, ⟨[true,true,true,false,false,false],[],[true,false,false,false,true]⟩,
  2919793600838703860583824415017425036325923397868439371875584, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e275 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true,true,true,true]⟩, ⟨[true,true,true,false,false,false],[],[true,false,true,true,true]⟩,
  559714641265606692498668207621660792666452389296312197163552, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e276 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,true,true,false,true]⟩, ⟨[false,false,true,true,false,false],[],[true,true,true]⟩,
  21649482083254336728449849122845503272427689053974491358643904, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12),
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),
  (.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e277 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true]⟩, ⟨[true,true,true,false,true,false],[],[]⟩,
  79950313210614869275733095160492607055909448919217512061578424, [
  (.tR,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,8)]⟩


private def e278 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true]⟩, ⟨[false,false,true,true,false,true],[],[false,true,true]⟩,
  244478465585370877419271539048809997593854781727387670088523064, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e279 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,false]⟩, ⟨[false,true,false,false,false,true],[],[true]⟩,
  62687595134024317630473886227810243960647944470326154176021256, [
  (.fR,9)]⟩


private def e280 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,false]⟩, ⟨[true,true,true,false,true,false],[],[false]⟩,
  188842470557961463409963085331973361904893095821177815350632, [
  (.fR,9),(.tR,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def chunk1 : List PadEdge := [
  e261,e262,e263,e264,e265,e266,e267,e268,e269,e270,e271,e272,e273,e274,e275,e276,e277,e278,e279,e280]

private theorem valid_chunk1 : chunk1.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk1 : chunk1.all (goodShape 6 0) = true := by decide

private def e281 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,true,true]⟩, ⟨[true,true,true,false,true,false],[],[false,true,true]⟩,
  25521647231363452785658190143394713267302786620387014384142824, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e282 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true,false,false]⟩, ⟨[false,true,false,false,false,true],[],[false,true,false]⟩,
  11184357649160887057320508027288488217180959715889000815789246, [
  (.fR,11)]⟩


private def e283 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true,false,false]⟩, ⟨[false,true,false,false,false,true],[],[false,true]⟩,
  10801172120993722257017398233838066855511220654647787085742458, [
  (.fR,11),(.fR,10)]⟩


private def e284 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,false,false,true]⟩, ⟨[false,true,true,false,true,true],[],[true,true,true,true]⟩,
  6749236745643800518308131038820159699368446645102430228661144, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e285 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,true,true,true]⟩, ⟨[true,true,true,false,true,false],[],[false,true,true,true]⟩,
  19303031106079993112175443818241315869808524467499204224551920, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e286 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,true,true,true]⟩, ⟨[true,false,false,true,true,true],[],[false,true,false,false,true]⟩,
  5871071950237831779999839807241630263749534714166044301547768, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,12),(.t2,11),
  (.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,13),(.f2,12),
  (.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13)]⟩


private def e287 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,false,false,false,true]⟩, ⟨[false,true,true,false,true,true],[],[false,true,false,true,false]⟩,
  8097903373331606950574259035625571006267264223937705283000848, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e288 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true,false,true,false]⟩, ⟨[false,true,false,false,false,true],[],[false,true,false,true]⟩,
  14113261926347864819423262366097216778015547152386734345494136, [
  (.fR,12)]⟩


private def e289 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,false,false,false,true]⟩, ⟨[false,true,true,false,true,true],[],[true,true,true,false]⟩,
  2400573382120585740142801064097072643347868166871906211658928, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,12)]⟩


private def e290 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,true,true,true,true]⟩, ⟨[true,true,true,false,true,false],[],[false,true,true,true,true]⟩,
  1746818361459301913648436578009406178956002507170604449121296, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e291 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[]⟩, ⟨[true,true,true,false,false,true],[],[]⟩,
  229968736801095003635680057002747702485828204686418281226803096, [
  (.fR,7),(.fR,6),(.tR,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),
  (.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0)]⟩


private def e292 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[]⟩, ⟨[false,true,true,false,true,true],[],[]⟩,
  34910656054749538626892264229069881109373106991276902375721456, [
  (.fR,7),(.fR,6),(.tR,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),
  (.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e293 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[false]⟩, ⟨[true,true,true,false,false,true],[],[]⟩,
  92868469407626431235813000045283339744576092502748262663747432, [
  (.fR,8),(.fR,7),(.fR,6),(.tR,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),
  (.t2,1),(.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),
  (.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),
  (.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e294 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[false,false]⟩, ⟨[false,true,false,false,true,false],[],[false]⟩,
  92679626937068469772403036959951366382671199406927084848396800, [
  (.fR,9)]⟩


private def e295 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[false,false,true]⟩, ⟨[true,true,true,false,true,true],[],[false,true]⟩,
  31850985955462329903998103242320840394070587429019225571213800, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10)]⟩


private def e296 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[false,true,true,true]⟩, ⟨[false,false,false,true,false,true],[],[true,true,false,false,true]⟩,
  17615985378066677254032389154943473153004998892039236138784640, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),(.f2,11),
  (.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13)]⟩


private def e297 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[true,true,false,false]⟩, ⟨[false,true,false,false,true,false],[],[true,true,false]⟩,
  4099039188608769417558603239982158146607227983818200357359416, [
  (.fR,11)]⟩


private def e298 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[true,true,true,false]⟩, ⟨[false,true,false,false,true,false],[],[true,true,true]⟩,
  23699874972217770074883021555987183911338111068595432126799960, [
  (.fR,11)]⟩


private def e299 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[false,false,false,false,true]⟩, ⟨[true,true,true,false,true,true],[],[false,false,false,true,false]⟩,
  4895748376074944466446974442877137856149327345378686456956056, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e300 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[false,false,true,true,true]⟩, ⟨[true,true,true,false,true,true],[],[false,true,false,true,true]⟩,
  29041207081198567760736098996292486982199822660099498895637416, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def chunk2 : List PadEdge := [
  e281,e282,e283,e284,e285,e286,e287,e288,e289,e290,e291,e292,e293,e294,e295,e296,e297,e298,e299,e300]

private theorem valid_chunk2 : chunk2.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk2 : chunk2.all (goodShape 6 0) = true := by decide

private def e301 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[false,true,false,true,true]⟩, ⟨[true,true,true,false,true,true],[],[true,false,false,false,true]⟩,
  7607429405148396550940230750676752249135725583815081754806720, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e302 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[true,true,true,true,false]⟩, ⟨[false,true,false,false,true,false],[],[true,true,true,true]⟩,
  23892715619543035128037529812486673969183703830816841351838096, [
  (.fR,12)]⟩


private def e303 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false]⟩, ⟨[false,true,false,false,true,true],[],[]⟩,
  13631667802140702855170773283991947472688561325553572483761720, [
  (.fR,8)]⟩


private def e304 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,false]⟩, ⟨[true,true,true,true,false,true],[],[false]⟩,
  98834522802601608794024199468498802464077295974076943268515592, [
  (.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e305 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,false,true]⟩, ⟨[false,false,false,true,true,false],[],[true]⟩,
  29425395289926699862419572062550878770263194319017852070731568, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),
  (.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,10),(.fR,9),(.fR,8),(.tR,7),
  (.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e306 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,false]⟩, ⟨[true,true,true,true,false,true],[],[false,true]⟩,
  154509342426687389094295797639025105627517126965260329447663960, [
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e307 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,true]⟩, ⟨[true,true,true,true,false,true],[],[false,true,true]⟩,
  39588119777075828908579445312319269216395498863923954393283112, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e308 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,true,true,true]⟩, ⟨[false,false,false,true,true,false],[],[false,true,true,true,true]⟩,
  6892104709188345765062540639340298499013718980345239762553480, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),(.f2,11),
  (.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13)]⟩


private def e309 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,false,true]⟩, ⟨[true,true,true,true,false,true],[],[false,true,false]⟩,
  9515257331852828408080459808120452028232787408149190175716792, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11)]⟩


private def e310 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,false,false,false]⟩, ⟨[false,true,false,false,true,true],[],[true,true,false]⟩,
  6721604379861092181724532739985214677713998783762519470478200, [
  (.fR,12),(.fR,11)]⟩


private def e311 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,false,true,true]⟩, ⟨[true,true,true,true,false,true],[],[false,true,false,false,true]⟩,
  6773297749095422933928951337018729151644966456833362385677888, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e312 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true]⟩, ⟨[false,true,true,true,true,true],[],[]⟩,
  46904489076902712603938736172374734987373342448185096441098688, [
  (.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),(.f2,6),(.t1,5),
  (.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,8)]⟩


private def e313 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,true,true]⟩, ⟨[false,true,true,true,true,true],[],[false,false,false,true]⟩,
  6557046704615805074441388430656549965207174379954971860012336, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.t2,9),
  (.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e314 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[false,false,true,true]⟩, ⟨[true,true,true,true,true,false],[],[false,true,false,true]⟩,
  25574836042048906931193402920049407092781036380612574629927480, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e315 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[false,true,false,false]⟩, ⟨[false,true,false,true,false,false],[],[false,true]⟩,
  19610904253328602572076611176820047157884360471558438153709216, [
  (.fR,11),(.fR,10)]⟩


private def e316 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,false,false,true]⟩, ⟨[true,true,true,true,true,false],[],[true,true,true]⟩,
  20141236744160430729883792045398142892654524707679982847118912, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11)]⟩


private def e317 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,false,true,true]⟩, ⟨[false,false,false,true,true,true],[],[false,true,true,false]⟩,
  6664977813030720660030917303861672927065017609895900706901136, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),(.tR,11),
  (.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12)]⟩


private def e318 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[false,false,true,true,true]⟩, ⟨[true,true,true,true,true,false],[],[false,true,false,true,true]⟩,
  596608486366181729980737472458357539175791205570743288071536, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e319 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[false,true,false,false,true]⟩, ⟨[true,true,true,true,true,false],[],[false,true,true,true]⟩,
  569709662328568122398192053521618049476850668157659800724608, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12)]⟩


private def e320 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[false,true,false,true,true]⟩, ⟨[true,true,true,true,true,false],[],[true,false,false,false,true]⟩,
  8290537168892420066933958630616827973741084936644284152508624, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def chunk3 : List PadEdge := [
  e301,e302,e303,e304,e305,e306,e307,e308,e309,e310,e311,e312,e313,e314,e315,e316,e317,e318,e319,e320]

private theorem valid_chunk3 : chunk3.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk3 : chunk3.all (goodShape 6 0) = true := by decide

private def e321 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[false,true,true,true,true]⟩, ⟨[true,true,true,true,true,false],[],[true,false,true,true,true]⟩,
  1875631758762133650922599997116842581388285526686106510158344, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e322 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,false,false,false,true]⟩, ⟨[true,true,true,true,true,false],[],[true,true,false,true,false]⟩,
  6340973632214905697209790999902039420323168372287115655942328, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e323 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,false,false,true,false]⟩, ⟨[false,true,false,true,false,false],[],[true,false,false,true]⟩,
  153908122311024040537695135716134092516344436454028146954168, [
  (.fR,12)]⟩


private def e324 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,false,false,true,true]⟩, ⟨[false,false,false,true,true,true],[],[false,true,false,false,true]⟩,
  6120761010800471782879557429214206960216802221861941796527120, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0)]⟩


private def e325 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,true,true,false,true]⟩, ⟨[false,true,true,true,true,true],[],[false,false,false,true]⟩,
  40139070385406844639149579678308127155421502342545281546016, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e326 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,true,true,true,false]⟩, ⟨[false,true,false,true,false,false],[],[true,true,true,true]⟩,
  12814300507446170897969983127635488830154826527665640486693648, [
  (.fR,12)]⟩


private def e327 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[]⟩, ⟨[false,false,false,false,false,false],[],[]⟩,
  17641464887816620531868408530026349136947426244002909815740952, [
  (.fR,7),(.tR,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e328 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false]⟩, ⟨[false,false,false,false,false,false],[],[]⟩,
  188842470557961463409963085331973361904893095821177815350632, [
  (.fR,8),(.fR,7),(.tR,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e329 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,true]⟩, ⟨[true,true,true,false,false,true],[],[true,true,true,true]⟩,
  66659970494926453894357274602401728900566505830126097406258280, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),(.t2,7),
  (.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),
  (.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e330 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,true]⟩, ⟨[false,false,false,false,false,false],[],[false,false,true]⟩,
  7125172886253609510507700440366971265720805452772762993569600, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e331 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,true,true]⟩, ⟨[false,false,false,false,false,false],[],[false,false,true,true]⟩,
  55798967201914140198305416987655528104178341600798801237423024, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e332 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,true,true]⟩, ⟨[true,false,false,false,false,false],[],[false,true,false,true]⟩,
  466159411641365016461216473618157738300466285810465575988748768, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),
  (.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e333 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,false,false,true]⟩, ⟨[true,true,true,false,false,true],[],[false,true,true]⟩,
  6597185775001211919080538010334858092362595882297517141558352, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,11),(.tR,10),
  (.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),
  (.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.t2,9),(.f2,8),
  (.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),
  (.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11)]⟩


private def e334 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,false,true,true]⟩, ⟨[true,true,true,false,false,true],[],[true,true,true]⟩,
  17532245615772594650492266125896805648856460493321147068587272, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),(.fR,11),
  (.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0)]⟩


private def e335 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,true,false,false]⟩, ⟨[false,true,false,true,false,true],[],[false,true]⟩,
  5098574291525148845991872583390768926172565829284371097592472, [
  (.fR,11),(.fR,10)]⟩


private def e336 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,true,true,false]⟩, ⟨[false,true,false,true,false,true],[],[false,true,true]⟩,
  18463867264643079206895481032680637191434819816150768729360904, [
  (.fR,11)]⟩


private def e337 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,true,true,true]⟩, ⟨[true,true,true,false,false,true],[],[true,true,false,false,true]⟩,
  104567252599169722308971168198304514788162257524371342577485128, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,12),(.f2,11),
  (.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,13),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e338 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,false,true,true]⟩, ⟨[false,false,false,false,false,false],[],[false,false,false,false,true]⟩,
  31849860841414648862462379531338990437771176069354446587075888, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e339 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,false,true,true,true]⟩, ⟨[false,true,true,true,false,false],[],[false,true,false,true,true]⟩,
  13211343605238581569699597165932622054165147706732842177326056, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),
  (.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.f1,10),
  (.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,15),(.tR,14),(.t2,13),
  (.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,14),(.t2,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),
  (.f1,2),(.t0,1),(.l1,0),(.tR,15),(.t2,14),(.f2,13),(.t1,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),
  (.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,15),(.f2,14),(.f1,13),(.f0,12),(.f0,11),
  (.t0,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,16),(.tR,15),
  (.f2,14),(.f1,13),(.t0,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.fR,16),(.tR,15),(.t2,14),(.f2,13),(.f1,12),(.t0,11),(.t1,10),(.t2,9),(.f2,8),
  (.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,15),(.f2,14),(.t1,13),(.t2,12),
  (.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,16),
  (.fR,15),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),
  (.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,12),(.f2,11),(.f1,10),
  (.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,13)]⟩


private def e340 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,true,false,false,true]⟩, ⟨[true,true,true,false,false,true],[],[true,false,false,true]⟩,
  8435792210243021810308351452823704098935108705700380028647000, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),
  (.f1,1),(.l0,0)]⟩


private def chunk4 : List PadEdge := [
  e321,e322,e323,e324,e325,e326,e327,e328,e329,e330,e331,e332,e333,e334,e335,e336,e337,e338,e339,e340]

private theorem valid_chunk4 : chunk4.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk4 : chunk4.all (goodShape 6 0) = true := by decide

private def e341 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,true,false,true,true]⟩, ⟨[true,true,true,false,false,true],[],[true,true,true]⟩,
  4245675253441945482913260855498851668688832488927091630167248, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,13),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),
  (.f0,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,10),
  (.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e342 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,true,true,false,true]⟩, ⟨[false,true,true,false,true,true],[],[false,false,true,true,true]⟩,
  6911126008381983118871672973653111769482236697711358713959192, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),
  (.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),
  (.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e343 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,true,true,true,false]⟩, ⟨[false,true,false,true,false,true],[],[false,true,true,true]⟩,
  6049268215781912741979996760337390988086427506393080904892240, [
  (.fR,12)]⟩


private def e344 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,true,true,true,true]⟩, ⟨[true,true,true,false,false,true],[],[true,true,false,false,true]⟩,
  2414248309932833707169249295234921645480485602985014468585168, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),
  (.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e345 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,false,false,false,true]⟩, ⟨[true,true,true,false,false,true],[],[true,true,true,true,true]⟩,
  2077595559768322533029263091715580232715527997655782586103352, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,12),(.t2,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e346 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,false,true,true,true]⟩, ⟨[false,false,true,false,false,false],[],[false,false,false,true,false]⟩,
  9154017850946500422576013757892361927448566916718752705982784, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),
  (.t0,1),(.l1,0),(.fR,14),(.fR,13)]⟩


private def e347 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,true,false,true,true]⟩, ⟨[true,false,false,false,false,false],[],[false,false,true,true,true]⟩,
  41072317802320623973918170903046850842756475167294574670945632, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e348 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,true,true,true,true]⟩, ⟨[false,true,false,false,false,true],[],[false,true,false,true,false]⟩,
  10309547223773666543953146990758840653447684360479193468090776, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),
  (.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),
  (.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,15),(.fR,14),(.fR,13)]⟩


private def e349 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[false]⟩, ⟨[false,true,false,true,true,false],[],[]⟩,
  99608036988575193528973800993058851355565743875866735845266864, [
  (.fR,8)]⟩


private def e350 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[false,true]⟩, ⟨[true,false,false,false,false,true],[],[false,false]⟩,
  19990116076249579451468644655817129472203705217581977467991656, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,10),(.tR,9),(.f2,8),
  (.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e351 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[false,true]⟩, ⟨[true,false,false,false,false,true],[],[false]⟩,
  8204493765792438427900663763850516517811484259603516667491920, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,10),(.tR,9),(.f2,8),
  (.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,9)]⟩


private def e352 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,true]⟩, ⟨[true,false,false,false,false,true],[],[true,false,false]⟩,
  6095328715756320705769306181969608839333221113684753809520648, [
  (.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),
  (.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e353 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[false,false,true]⟩, ⟨[false,true,true,true,false,false],[],[false,true]⟩,
  53447382905663320082058464426616799185123810101890363753615672, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),
  (.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),
  (.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),
  (.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),
  (.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),
  (.l2,0)]⟩


private def e354 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[false,true,true]⟩, ⟨[true,false,false,false,false,true],[],[false,false,false,false]⟩,
  802975656659882814636430497588241746917617298488129491659248, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),
  (.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e355 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,false,true]⟩, ⟨[false,false,true,false,false,true],[],[false,false]⟩,
  15505321338201819337114891943984973249349350855554777878969864, [
  (.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,11),(.fR,10),
  (.fR,9),(.tR,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e356 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,true,true]⟩, ⟨[true,false,false,false,false,true],[],[true,false,false,true]⟩,
  7222792935052500240089256812737915271618729819558695175652256, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),
  (.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e357 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[false,false,true,true]⟩, ⟨[false,true,true,true,false,false],[],[false,true]⟩,
  13374447463264787415439904046527443682366086974813037658846096, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12),
  (.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,10),
  (.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),
  (.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e358 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[false,true,true,true]⟩, ⟨[true,false,false,false,false,true],[],[false,false,false,false,true]⟩,
  9522649452104061201644525412051716140741591590166444936335800, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e359 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,true,true,true]⟩, ⟨[true,false,false,false,false,true],[],[true,false,false,true,true]⟩,
  40909378222067846134259156104320780405468363067071307446691672, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e360 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[false,true,true,true,false]⟩, ⟨[false,true,false,true,true,false],[],[false,true,true,true]⟩,
  18375799624011773271014868316150529715081764221308254526427040, [
  (.fR,12)]⟩


private def chunk5 : List PadEdge := [
  e341,e342,e343,e344,e345,e346,e347,e348,e349,e350,e351,e352,e353,e354,e355,e356,e357,e358,e359,e360]

private theorem valid_chunk5 : chunk5.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk5 : chunk5.all (goodShape 6 0) = true := by decide

private def e361 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,false,false,false,true]⟩, ⟨[true,false,false,false,false,true],[],[false,false,true,false,false]⟩,
  16896245589039816239876286559080462871556469278280572060177544, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0)]⟩


private def e362 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,true,false,true,true]⟩, ⟨[true,false,false,false,false,true],[],[false,true,true,true,true]⟩,
  779939648190132287855404212814964623436052588967695009327352, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e363 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,true,true,true,false]⟩, ⟨[true,false,false,false,false,true],[],[true,false,false,true,true]⟩,
  571610962162234070421067258624363440819158946321812880306472, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e364 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,true,true,true,true]⟩, ⟨[false,true,false,false,true,true],[],[false,true,true,true,true]⟩,
  3692915701125684073069320920388798784950549857722044541621824, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),
  (.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.t1,10),(.t2,9),(.t2,8),
  (.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,15),(.tR,14),(.t2,13),(.f2,12),
  (.t1,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),
  (.f2,13),(.f1,12),(.t0,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.t2,1),
  (.l2,0),(.fR,15),(.tR,14),(.t2,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),
  (.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,15),(.t2,14),(.t2,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),
  (.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,15),(.t2,14),(.t2,13),(.f2,12),
  (.t1,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,16),
  (.t2,15),(.f2,14),(.f1,13),(.f0,12),(.f0,11),(.t0,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,16),(.f2,15),(.t1,14),(.f2,13),(.f1,12),(.t0,11),(.f1,10),(.t0,9),
  (.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,17),(.fR,16),(.fR,15),(.tR,14),
  (.t2,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,15),(.t2,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,15),(.t2,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.t0,9),
  (.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,16),(.f2,15),(.f1,14),(.f0,13),
  (.t0,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,16),(.tR,15),(.f2,14),(.t1,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,16),(.fR,15),(.fR,14),(.fR,13)]⟩


private def e365 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,true]⟩, ⟨[false,false,false,false,false,true],[],[true,true]⟩,
  18125115913340405875330384627781083385309082221263253627447409, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,10)]⟩


private def e366 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,true]⟩, ⟨[true,false,false,false,true,false],[],[true,true,false]⟩,
  66920515426464859181151706129905990332959609854576294381399664, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),
  (.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e367 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,true,false]⟩, ⟨[false,false,false,false,false,true],[],[true,true,false]⟩,
  42207149013258487702814977360775239599187277723585667145849311, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e368 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,true,true]⟩, ⟨[true,false,false,false,true,false],[],[true,true,false,true]⟩,
  9055711548550956396444252402085050153405421738545442141311120, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),
  (.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e369 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,true,false,true]⟩, ⟨[false,false,false,false,false,true],[],[true,true,false,false,false]⟩,
  4666793021116602409968778124624000200258494622775934439329384, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e370 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,true,true,true]⟩, ⟨[true,false,false,false,true,false],[],[false,true,false,false,true]⟩,
  25366450398607607702004890451517719971930559607748854517759640, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e371 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,false,false,true]⟩, ⟨[false,false,false,false,false,true],[],[true,true,true,true,false]⟩,
  17736222063435500579783576371410330076399381472472491944712528, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e372 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,true,true,true]⟩, ⟨[true,false,false,false,true,false],[],[true,true,false,true,true]⟩,
  13795716460066310685384612258922311329495735756561803907880672, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e373 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,true,false,false,true]⟩, ⟨[false,false,false,false,false,true],[],[true,false,true,true,true]⟩,
  241044356222164099179429836645106258652415081819217262098096, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13)]⟩


private def e374 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,true,true,true,false]⟩, ⟨[false,false,false,false,false,true],[],[true,true,false,true,true]⟩,
  29451954823682153631827301327419869590165498518852359026424104, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e375 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,false,false,false,true]⟩, ⟨[false,false,false,false,false,true],[],[true,true,true,false,true]⟩,
  5750766544679437934042395471996529258489043200412372328324008, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13)]⟩


private def e376 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,false,true,true,false]⟩, ⟨[false,true,false,true,true,true],[],[true,false,true,true]⟩,
  217963807301315505633231817622984221885004675702452782839424, [
  (.fR,12)]⟩


private def e377 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,true,true,true,false]⟩, ⟨[true,false,false,false,true,false],[],[true,true,false,true,true]⟩,
  611872484941686152352397777030372144554746619281261254637600, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e378 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[true]⟩, ⟨[false,false,false,false,true,false],[],[true]⟩,
  13884765784039056533306362807126111139695076318015180401123704, [
  (.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,9)]⟩


private def e379 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[true,true]⟩, ⟨[false,false,false,false,true,false],[],[true,false,true]⟩,
  16011269675713749504287859765951416316359715537927289428935640, [
  (.tR,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e380 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[false,false,true,true]⟩, ⟨[true,false,false,false,true,true],[],[false,true,false,false,false]⟩,
  807746540414239148255710297095924600373359068755855684302144, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def chunk6 : List PadEdge := [
  e361,e362,e363,e364,e365,e366,e367,e368,e369,e370,e371,e372,e373,e374,e375,e376,e377,e378,e379,e380]

private theorem valid_chunk6 : chunk6.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk6 : chunk6.all (goodShape 6 0) = true := by decide

private def e381 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[false,true,true,true]⟩, ⟨[false,false,false,false,true,false],[],[false,true,false,true,true]⟩,
  3803714702574198275470115375338376124567862791907540877403360, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e382 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[false,true,true,true]⟩, ⟨[true,false,false,false,true,true],[],[true,false,false,false,true]⟩,
  42478125373695297342981264632444808043421518007681790024823264, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e383 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[true,true,true,false]⟩, ⟨[false,true,true,false,false,false],[],[true,true,true]⟩,
  12134659719971497988577809177143727594707142282146222914600792, [
  (.fR,11)]⟩


private def e384 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[]⟩, ⟨[false,false,false,false,true,true],[],[]⟩,
  6454138488091439274994320111412909776763566693914111133475480, [
  (.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e385 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[false,true]⟩, ⟨[true,false,false,true,false,false],[],[true,true]⟩,
  83563466934802132360861544073152722913203478628627697294045960, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,10),(.tR,9),(.t2,8),
  (.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e386 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,false]⟩, ⟨[false,true,true,false,false,true],[],[true]⟩,
  18640473729109023824583367671265490155776833200799011660800728, [
  (.fR,9)]⟩


private def e387 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,false,false,true]⟩, ⟨[true,false,false,true,false,false],[],[true,true,true,true]⟩,
  34715581097171420801606235175325870680547986681062717410889264, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12),
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e388 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,false,false,true]⟩, ⟨[false,false,true,false,true,true],[],[true,false,true,true,true]⟩,
  2116676114984297750102029833761948840040700608505323772256440, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12),
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e389 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,true,true,false]⟩, ⟨[false,true,true,false,false,true],[],[true,true,true]⟩,
  10816315933629956200962391262400481642838030582320451557576112, [
  (.fR,11)]⟩


private def e390 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[false,false,true,true,true]⟩, ⟨[false,true,true,true,true,true],[],[false,true,true,false]⟩,
  7106309407167871559337714003854957415101415266471999969255832, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),
  (.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),
  (.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),
  (.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12)]⟩


private def e391 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,false,false,false,true]⟩, ⟨[true,false,false,true,false,false],[],[true,true,true,false]⟩,
  3421928995910284013159230854440008175059080307521429407071296, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,12)]⟩


private def e392 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,false,false,true,false]⟩, ⟨[false,true,true,false,false,true],[],[true,false,false,true]⟩,
  48414801963120680617476853422893927485335701458998785442269832, [
  (.fR,12)]⟩


private def e393 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,false,false,true,true]⟩, ⟨[true,false,false,true,false,false],[],[true,true,true,true,false]⟩,
  6407150253723085448984991563817744415077413263832820243346824, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e394 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,false,false,true,true]⟩, ⟨[true,false,false,true,false,false],[],[true,true,true,true]⟩,
  6577493899124939209230335339422883413973253939193254079255488, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,13),(.fR,12)]⟩


private def e395 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,true,false,true,true]⟩, ⟨[true,false,true,false,true,true],[],[true,true,true,true,false]⟩,
  51376090909159248586351049687565045817023162804247499523497728, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),
  (.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),
  (.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,14),(.fR,13),(.tR,12),(.f2,11),
  (.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,13),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e396 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,true,true,true,true]⟩, ⟨[true,true,true,true,true,true],[],[true,true,true,false]⟩,
  1149734062005224701428200263881749796596630453231057973037360, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),
  (.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.fR,15),(.fR,14),(.fR,13),(.tR,12),
  (.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,12)]⟩


private def e397 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[false,true]⟩, ⟨[false,true,false,true,true,false],[],[false]⟩,
  47855363599582082191050141571869052442689888916039215341133632, [
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,10),(.tR,9),(.f2,8),
  (.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.f2,5),
  (.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,8),(.tR,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0)]⟩


private def e398 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[true,true]⟩, ⟨[false,false,true,true,false,false],[],[true,true]⟩,
  13791768789783606812499915185097611287157697551536470670776376, [
  (.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.t1,8),
  (.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),(.t2,6),
  (.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e399 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[false,true,true]⟩, ⟨[false,true,false,true,true,false],[],[false]⟩,
  12968311563538709404732200810128388595248815577879771184497720, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),
  (.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),(.fR,10),(.fR,9),
  (.fR,8),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),
  (.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,8),(.tR,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),
  (.l2,0)]⟩


private def e400 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[true,true,false]⟩, ⟨[false,false,true,true,false,false],[],[true,true]⟩,
  847176762913954797284478182688455829660143689556025151997128, [
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),
  (.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10),(.fR,9),(.tR,8),(.t2,7),
  (.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def chunk7 : List PadEdge := [
  e381,e382,e383,e384,e385,e386,e387,e388,e389,e390,e391,e392,e393,e394,e395,e396,e397,e398,e399,e400]

private theorem valid_chunk7 : chunk7.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk7 : chunk7.all (goodShape 6 0) = true := by decide

private def e401 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[false,true,true,true]⟩, ⟨[false,false,true,true,false,false],[],[false,true,false,false,true]⟩,
  23119844935335415769192634346913754525718878233398047475749416, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,12),
  (.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,13)]⟩


private def e402 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[true,true,true,false]⟩, ⟨[false,true,true,false,true,false],[],[true,true,true]⟩,
  15196939629890324381079286534254688548849333156384386148010856, [
  (.fR,11)]⟩


private def e403 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[true,true,false,false,true]⟩, ⟨[false,false,true,true,false,false],[],[true,false,false,true]⟩,
  17615985378066677254032389154943473153004998892039236138784640, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.fR,13),(.fR,12)]⟩


private def e404 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[false,true]⟩, ⟨[false,false,false,true,false,false],[],[true,true,false]⟩,
  11215525772791178267939461827458801189242064183947047610921358, [
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e405 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,true]⟩, ⟨[false,false,false,false,false,true],[],[false,true,true]⟩,
  9984319328348201184863615390103634470595054573174596585944368, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),
  (.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),
  (.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),
  (.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0)]⟩


private def e406 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[false,true,false]⟩, ⟨[false,false,false,true,false,false],[],[true,true,false]⟩,
  37670596746273468686667588397488886709928380064072391566059962, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e407 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[false,true,true,true]⟩, ⟨[false,false,false,true,false,false],[],[true,true,false,true,true]⟩,
  7828957790312904004860292295497366959951769482969120745373920, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e408 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,true,false,false]⟩, ⟨[false,true,true,false,true,true],[],[true,true,false]⟩,
  417403159078383490043360762256449849717528933748786574466968, [
  (.fR,11)]⟩


private def e409 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,true,true,true]⟩, ⟨[false,false,false,false,false,true],[],[false,true,false,false,true]⟩,
  40255697713574056834595268828298917931342293540408896646070568, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,13),
  (.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),
  (.l2,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),
  (.f2,1),(.l1,0),(.fR,14),(.fR,13)]⟩


private def e410 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[false,true,false,false,true]⟩, ⟨[true,true,false,false,true,true],[],[true,true,false,false,false]⟩,
  4954491225076100890405413312325424136558470627814557164348544, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),
  (.f1,1),(.l0,0),(.fR,13)]⟩


private def e411 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[false,true,false,true,false]⟩, ⟨[false,true,true,false,true,true],[],[false,true,false,true]⟩,
  8097903373331606950574259035625571006267264223937705283000848, [
  (.fR,12)]⟩


private def e412 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[false,true,false,true,true]⟩, ⟨[true,true,false,false,true,true],[],[true,true,true]⟩,
  25679452929492116692709129101114586401752929565211508770997944, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,13),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),
  (.t0,1),(.l1,0),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0)]⟩


private def e413 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[false,true,true,true,false]⟩, ⟨[false,false,false,true,false,false],[],[true,true,false,true,true]⟩,
  2958631661662686723504780208918648255890109522274084100096768, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e414 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[false,true,true,true,true]⟩, ⟨[true,true,false,false,true,true],[],[true,true,true,true,true]⟩,
  5056704813491412915936847383468597664839456753551674720366664, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),
  (.t0,1),(.l1,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),
  (.t0,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,14),(.fR,13)]⟩


private def e415 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,true,false,false,true]⟩, ⟨[false,false,true,true,false,true],[],[false,true,false,false]⟩,
  4290827751110909697736162286294844325799206760528515413290328, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.fR,13),(.fR,12)]⟩


private def e416 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,true,true,false,false]⟩, ⟨[false,true,true,false,true,true],[],[true,true,true]⟩,
  11463330151274370463842564396730301758167231265432264830744376, [
  (.fR,12),(.fR,11)]⟩


private def e417 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,false]⟩, ⟨[false,true,true,true,false,false],[],[true]⟩,
  363689674730385598545826480476616433196164337353547850207808, [
  (.fR,9)]⟩


private def e418 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[false,false,true]⟩, ⟨[false,false,false,true,false,true],[],[false,false,true]⟩,
  35041632903070651082614901207211294185017726331016136077355000, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,11)]⟩


private def e419 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[false,true,true]⟩, ⟨[false,false,false,true,false,true],[],[false,true,false,true]⟩,
  3799954072895386293483864083815712763884387456079741228912528, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e420 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,false,true]⟩, ⟨[false,false,false,true,false,true],[],[true,false,false,false]⟩,
  20090669477089653148463953184840323431920068853359758595809808, [
  (.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def chunk8 : List PadEdge := [
  e401,e402,e403,e404,e405,e406,e407,e408,e409,e410,e411,e412,e413,e414,e415,e416,e417,e418,e419,e420]

private theorem valid_chunk8 : chunk8.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk8 : chunk8.all (goodShape 6 0) = true := by decide

private def e421 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,true,false]⟩, ⟨[false,true,true,true,false,false],[],[true,true]⟩,
  7681658104441630610658753097724951037023176436241053939264335, [
  (.fR,10)]⟩


private def e422 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,true,true]⟩, ⟨[false,false,false,true,false,true],[],[true,false,true,true]⟩,
  26612274977171941801271476906551289101867180908507559541798888, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e423 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,false,false,true]⟩, ⟨[false,false,false,true,false,true],[],[false,true,true,true]⟩,
  30193571913934068851235942388850136247499496087821125789208488, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12)]⟩


private def e424 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,false,true,true]⟩, ⟨[false,false,false,true,false,true],[],[true,false,false,false,true]⟩,
  10819891538637896146915119425270086087448399869917557576709160, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e425 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,true,true,true]⟩, ⟨[false,false,false,true,false,true],[],[true,false,true,true,true]⟩,
  24428019745793741603145762302939528602009970461239716238838656, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e426 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[false,false,false,false,true]⟩, ⟨[false,false,false,true,false,true],[],[false,false,false,false,true]⟩,
  1033379389987168796260605175848217726941838960524808381550480, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13)]⟩


private def e427 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[false,true,false,false,true]⟩, ⟨[false,false,false,true,false,true],[],[false,false,true,true,true]⟩,
  154902859034589042789804003176789569496582963730850919031256, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13)]⟩


private def e428 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,false,true,false,true]⟩, ⟨[false,false,false,true,false,true],[],[true,false,false,false]⟩,
  13937939032561599215529870804843415283698212512664153991403768, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.fR,12)]⟩


private def e429 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,true,true,true,true]⟩, ⟨[false,false,true,false,true,false],[],[false,false,true,true]⟩,
  3647728529055590824959941577032932918072173726871049108437552, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),
  (.t0,1),(.l1,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),
  (.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.f1,9),(.f0,8),
  (.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,15),(.tR,14),(.f2,13),(.t1,12),
  (.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,15),
  (.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),
  (.f0,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),
  (.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12)]⟩


private def e430 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[]⟩, ⟨[false,false,false,true,true,false],[],[]⟩,
  17954587956302936528482863147734008864427270034280799613168664, [
  (.fR,7),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e431 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,false]⟩, ⟨[false,true,true,true,false,true],[],[true]⟩,
  39398389240285583777920917656352064191009416391765070949283200, [
  (.fR,9)]⟩


private def e432 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,true]⟩, ⟨[false,false,false,true,true,false],[],[false,false,true]⟩,
  12045175597240270659046018222743576174943493569732937513965200, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e433 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,true]⟩, ⟨[true,false,true,false,false,true],[],[false,true,false]⟩,
  44899509283895329125188526492257372139694016816454847345277848, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),
  (.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e434 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[false,true,false]⟩, ⟨[false,true,true,true,false,true],[],[false,true]⟩,
  47337916729062959521754211211978492139204829732678598454498294, [
  (.fR,10)]⟩


private def e435 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[false,true,true]⟩, ⟨[false,false,false,false,true,false],[],[true,true,true,false]⟩,
  15081966802516249890807888305010163771746403738698501749460008, [
  (.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),
  (.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),
  (.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),
  (.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),
  (.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e436 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,true,true]⟩, ⟨[false,false,false,true,true,false],[],[false,false,true,true]⟩,
  43335186675959606126724957548657966667938482291926611037042344, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e437 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[false,true,false,false]⟩, ⟨[false,true,true,true,false,true],[],[false,true]⟩,
  7268115947115878573540517585189364868115075215291092578404312, [
  (.fR,11),(.fR,10)]⟩


private def e438 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[false,true,true,true]⟩, ⟨[true,true,false,true,true,false],[],[false,false,false,false,true]⟩,
  5456927598127996939163188546659844325758863198888748126974728, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,13),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e439 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[false,true,true,true]⟩, ⟨[false,false,false,false,true,false],[],[true,true,false,false,true]⟩,
  17615985378066677254032389154943473153004998892039236138784640, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,13),
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,13)]⟩


private def e440 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,false,false,true]⟩, ⟨[true,true,false,true,true,false],[],[false,false,true,true,true]⟩,
  17709760595391148401250235318962635411428963839505287619741448, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12),
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,12),(.t2,11),
  (.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def chunk9 : List PadEdge := [
  e421,e422,e423,e424,e425,e426,e427,e428,e429,e430,e431,e432,e433,e434,e435,e436,e437,e438,e439,e440]

private theorem valid_chunk9 : chunk9.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk9 : chunk9.all (goodShape 6 0) = true := by decide

private def e441 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,true,true,true]⟩, ⟨[false,false,false,true,true,false],[],[false,false,true,true,true]⟩,
  10426818186867599300670835272520243147885024607325524544950536, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e442 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[false,true,true,true,false]⟩, ⟨[false,true,true,true,false,true],[],[false,true,true,true]⟩,
  16977635997819470812666723272873169169724250324394406108977672, [
  (.fR,12)]⟩


private def e443 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[false,true,true,true,true]⟩, ⟨[true,true,false,true,true,false],[],[false,false,false,false,true]⟩,
  5414869990344155552684810554838299135091709096097537741504016, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),
  (.t0,1),(.l1,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,14),(.fR,13)]⟩


private def e444 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,false,false,true,false]⟩, ⟨[false,true,true,true,false,true],[],[true,false,false,true]⟩,
  307816244622048081075390271432268185032688872908056293908336, [
  (.fR,12)]⟩


private def e445 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,false,true,true,false]⟩, ⟨[false,false,false,true,true,false],[],[false,false,false,false,true]⟩,
  1497033072025189268572203190405797812952690357929971307781200, [
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e446 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,true,false,true,true]⟩, ⟨[true,true,false,false,false,false],[],[true,false,false,true]⟩,
  18413430133646630707779675243022058913745154607958219761920904, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),
  (.t0,1),(.l1,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),
  (.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),
  (.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),
  (.f0,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),
  (.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,14),(.fR,13),
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e447 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[]⟩, ⟨[true,true,true,false,false,true],[],[]⟩,
  319364856453553208907255479616621297580186113987542220367782560, [
  (.fR,7),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),
  (.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),
  (.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e448 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[false]⟩, ⟨[true,true,true,false,false,true],[],[]⟩,
  82766266176499678607184154238700426442701422305489233752985232, [
  (.fR,8),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e449 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[true]⟩, ⟨[false,false,false,false,true,true],[],[true,true,true]⟩,
  20222611836722255814817742641933125765589446876280729876516816, [
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),
  (.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),
  (.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),
  (.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e450 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[false,false]⟩, ⟨[false,true,true,true,true,false],[],[false]⟩,
  68945755903801014288603417869376505608107967884114483453872880, [
  (.fR,9)]⟩


private def e451 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[true,true,false]⟩, ⟨[false,true,true,true,true,false],[],[true,true]⟩,
  1627567746331998895376288440483302691273200898358635016139312, [
  (.fR,10)]⟩


private def e452 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[false,true,true,true]⟩, ⟨[true,false,true,false,true,false],[],[false,false,false,false,true]⟩,
  19351906542288099891935235568798705967985046576838070248938248, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e453 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[true,true,true,false]⟩, ⟨[true,false,true,false,true,false],[],[true,false,false,true]⟩,
  29652859189077715867176044154081149453367480070200509069176064, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e454 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[false,false,false,false,true]⟩, ⟨[false,false,true,true,true,true],[],[true,false,true,true,false]⟩,
  14020130561421556591914788489365143765887171270926331187033528, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),
  (.l1,0)]⟩


private def e455 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[false,true,true,true,true]⟩, ⟨[true,true,false,true,true,true],[],[true,false,false,true,false]⟩,
  11383572261305920242712499536799648927831601342884556590215120, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),
  (.t0,1),(.l1,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,14),(.fR,13)]⟩


private def e456 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[true,false,false,false,true]⟩, ⟨[true,false,true,false,true,false],[],[false,false,true,false,false]⟩,
  31176787782569461565504800304574118277757564152904591838627728, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0)]⟩


private def e457 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[true,false,false,true,true]⟩, ⟨[true,false,true,false,true,false],[],[false,false,true,true,false]⟩,
  8541929172142089956999342369242106843313758221728125969905528, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e458 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[true,false,true,true,true]⟩, ⟨[false,false,false,false,true,true],[],[true,true]⟩,
  2499145774899591708255881312349956261364393962682991417218632, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),
  (.t0,1),(.l1,0),(.fR,14),(.fR,13),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e459 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[true,true,false,true,true]⟩, ⟨[true,false,true,false,true,false],[],[false,true,true,true,true]⟩,
  2591708692370511151062593897634596829590561831881872450163824, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e460 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[true,true,true,false,false]⟩, ⟨[false,true,true,true,true,false],[],[true,true,true,false]⟩,
  11501533089358875868084790943993058516978086400824744656648016, [
  (.fR,12)]⟩


private def chunk10 : List PadEdge := [
  e441,e442,e443,e444,e445,e446,e447,e448,e449,e450,e451,e452,e453,e454,e455,e456,e457,e458,e459,e460]

private theorem valid_chunk10 : chunk10.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk10 : chunk10.all (goodShape 6 0) = true := by decide

private def e461 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true]⟩, ⟨[true,false,true,false,true,true],[],[true,true]⟩,
  1167248618176563653162353337488671114409617656385309917713408, [
  (.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),
  (.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,10)]⟩


private def e462 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,true,false]⟩, ⟨[false,false,false,true,true,true],[],[true,true,false]⟩,
  6780067641132643418032455303894629870327189907211379837710776, [
  (.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e463 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true,false]⟩, ⟨[false,true,true,true,true,true],[],[true,true]⟩,
  506702694120273601752160251228876211865130075203670686087544, [
  (.fR,10)]⟩


private def e464 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,true,false,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,false,false]⟩,
  28886939942896946857206898355340754767701474062333076149560072, [
  (.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12)]⟩


private def e465 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,true,true,false]⟩, ⟨[false,true,true,true,true,true],[],[false,true,true]⟩,
  7106309407167871559337714003854957415101415266471999969255832, [
  (.fR,11)]⟩


private def e466 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,true,true,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,false,true,true]⟩,
  6753645224524061440069621565315601659852839654413496925734952, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e467 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,false,false,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,true,true,false]⟩,
  11471448164227719849733557599161040496424769021325900724457040, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e468 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,false,false,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,true,true]⟩,
  23367037296142440350486463724028075467285286133727937922434176, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12)]⟩


private def e469 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true,true,true]⟩, ⟨[true,false,true,false,true,true],[],[true,true,false,true,true]⟩,
  6104532496836404959666064418386913081513308879213623138162528, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e470 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,false,false,true,true]⟩, ⟨[false,true,false,false,false,false],[],[false,true,true,true]⟩,
  42743211125131000364089203884031624316796487135423950325015224, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0)]⟩


private def e471 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,false,true,true,true]⟩, ⟨[true,true,true,false,false,false],[],[true,true,false,false,true]⟩,
  30941143005022444810328616023592101980210791023549956864278952, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,13)]⟩


private def e472 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,false,true,true,true]⟩, ⟨[false,true,true,false,true,false],[],[true,false,false,true,true]⟩,
  9198231416589756885242790519873749947246969849735566186440392, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,14),(.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),
  (.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,13)]⟩


private def e473 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,true,false,false,true]⟩, ⟨[false,false,false,true,true,true],[],[true,false,true,true,true]⟩,
  1556961473718691057603361626140288047374248219209011575092888, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13)]⟩


private def e474 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,true,true,true,false]⟩, ⟨[false,true,true,true,true,true],[],[false,true,true,true]⟩,
  132004892456539294970436342500094476306208461844912704698704, [
  (.fR,12)]⟩


private def e475 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true,false,false,false]⟩, ⟨[false,true,true,true,true,true],[],[true,true,false]⟩,
  2564044044287843804369566112144184883080945729369544279757016, [
  (.fR,12),(.fR,11)]⟩


private def e476 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false]⟩, ⟨[true,false,false,false,false,false],[],[]⟩,
  9007469422452321242537094261438758264729101558091646159151168, [
  (.fR,8)]⟩


private def e477 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,false,true]⟩, ⟨[false,false,true,false,false,false],[],[false,false,true,false]⟩,
  10703751079502046836428578393993839697185993006519834970175844, [
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e478 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,false,false]⟩, ⟨[true,false,false,false,false,false],[],[true]⟩,
  2072916010727109610175264599745454385888079047096988017929904, [
  (.fR,10),(.fR,9)]⟩


private def e479 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,true,true]⟩, ⟨[false,false,true,false,false,false],[],[true,false,true,true]⟩,
  7410268216377771956793206299786601156038223370321183765298480, [
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e480 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,false,true,false]⟩, ⟨[false,false,true,false,false,false],[],[false,false,true,false]⟩,
  8448122794519908119938143279540231435778234639140286030088772, [
  (.fR,11),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def chunk11 : List PadEdge := [
  e461,e462,e463,e464,e465,e466,e467,e468,e469,e470,e471,e472,e473,e474,e475,e476,e477,e478,e479,e480]

private theorem valid_chunk11 : chunk11.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by decide

private theorem shape_chunk11 : chunk11.all (goodShape 6 0) = true := by decide

def chunks2 : List (List PadEdge) := [
  chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11]

theorem valid2 : chunks2.flatten.all (goodPadEdgeFor fixedBinaryZeroPadWord) = true := by
  simp only [
    chunks2,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,valid_chunk0,
    valid_chunk1,valid_chunk2,valid_chunk3,valid_chunk4,valid_chunk5,valid_chunk6,valid_chunk7,valid_chunk8,
    valid_chunk9,valid_chunk10,valid_chunk11]

theorem shape2 : chunks2.flatten.all (goodShape 6 0) = true := by
  simp only [
    chunks2,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,shape_chunk0,
    shape_chunk1,shape_chunk2,shape_chunk3,shape_chunk4,shape_chunk5,shape_chunk6,shape_chunk7,shape_chunk8,
    shape_chunk9,shape_chunk10,shape_chunk11]

end LogicUnity.Lanes.AstraC4.SourceBinaryPaddedRoutes
