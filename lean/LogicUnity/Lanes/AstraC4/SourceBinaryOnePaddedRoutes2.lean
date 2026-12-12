import LogicUnity.Lanes.AstraC4.PaddedBitModel

/-! Group 2 of the fixed binary-one pad certificate. -/

namespace LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def e261 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,false,false]⟩, ⟨[false,true,false,false,false,false],[],[true]⟩,
  175998846549264657051236752535753425741854204109074571559969712490314, [
  (.fR,10),(.fR,9)]⟩


private def e262 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,false,true]⟩, ⟨[false,false,true,true,false,true],[],[]⟩,
  75655448536653282801657553998370154495912593105850902550418554370840, [
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10),(.fR,9),
  (.tR,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,9),(.fR,8),(.fR,7),(.tR,6),
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0)]⟩


private def e263 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,true,false]⟩, ⟨[true,false,false,true,true,false],[],[false,false,false]⟩,
  632818229600318096008563826687061752361474576816261857304528765967788, [
  (.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),
  (.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),
  (.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),
  (.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e264 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,false,false,true]⟩, ⟨[true,true,true,false,false,false],[],[true,false,true]⟩,
  288961779853545480731352515873199295467291097111113509460418391363760, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11)]⟩


private def e265 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,false,true,true]⟩, ⟨[true,true,true,false,false,false],[],[true,true,false,true]⟩,
  204872103293994985651160175258926409819729184703275095688451252355282, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e266 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,false,true,true]⟩, ⟨[false,true,true,false,true,false],[],[true,true,true,true,false]⟩,
  156284036111116082546872198268988662691618686986140978443066258899122, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e267 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,false,true,true]⟩, ⟨[false,true,true,false,true,false],[],[true,true,true,true]⟩,
  595201130265025904288269194899649469548835175130549638071175550780252, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,12)]⟩


private def e268 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,false,false,false,true]⟩, ⟨[true,true,true,false,false,false],[],[true,false,false,true]⟩,
  263180632356475845573180865091097903544712040378863906530240019845776, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12)]⟩


private def e269 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,false,true,false,true]⟩, ⟨[true,true,true,false,false,false],[],[true,true,false,false,false]⟩,
  235162777671402882268677715350234629631438990056838196882490871602160, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e270 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,false,true,true,true]⟩, ⟨[true,true,true,false,false,false],[],[true,true,false,true,true]⟩,
  188253867854196492387323296545802406263312609896377408532975864391692, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e271 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true,false,false,true]⟩, ⟨[true,true,true,false,false,false],[],[true,true,true,true,false]⟩,
  34523753233904793233985826179741499005526924722642775285534083345084, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e272 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true,false,false,true]⟩, ⟨[true,true,true,false,false,false],[],[true,true,true,true]⟩,
  7800616456549797965292847422019287950796800625981441002363166186996, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12)]⟩


private def e273 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[false,true,true,false,false]⟩, ⟨[false,true,false,false,false,false],[],[false,true,true]⟩,
  112417310299636013359961294165219672311894150320848277810750479833680, [
  (.fR,12),(.fR,11)]⟩


private def e274 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,false,false,true,true]⟩, ⟨[false,true,true,false,true,false],[],[true,true,false,true,false]⟩,
  71113528152788957739812066216560526103119331867412265268915225161586, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13)]⟩


private def e275 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,false,false,true,true]⟩, ⟨[false,true,true,false,true,false],[],[true,true,false,true]⟩,
  102035268284367387669343798254605687804545833233329048734902602269174, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.fR,12)]⟩


private def e276 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,false,true,true,false]⟩, ⟨[false,true,true,false,true,false],[],[true,true,true,true,false]⟩,
  148370278717079093692837864867942385964197599323537614034141330316002, [
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e277 : PadEdge :=
  ⟨⟨[false,true,false,false,false,false],[],[true,true,false,true,true]⟩, ⟨[false,false,false,false,false,false],[],[true,false,true,true,true]⟩,
  449487818063550501893200657320491729780348737502612679612145776913890, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0),(.fR,13),(.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),
  (.f1,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),
  (.f1,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.t1,1),
  (.l2,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0)]⟩


private def e278 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false]⟩, ⟨[false,true,false,false,false,true],[],[]⟩,
  2557082290490647919374809795176004598682917381952227276005036241903314, [
  (.fR,8)]⟩


private def e279 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true]⟩, ⟨[true,true,true,false,true,false],[],[true]⟩,
  1589714619749338265445289012116345695152790726039969348102887713704634, [
  (.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e280 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,false]⟩, ⟨[false,true,false,false,false,true],[],[]⟩,
  338452364250960165420018060062785880121453029911287926708422958886126, [
  (.fR,9),(.fR,8)]⟩


private def chunk0 : List PadEdge := [
  e261,e262,e263,e264,e265,e266,e267,e268,e269,e270,e271,e272,e273,e274,e275,e276,e277,e278,e279,e280]

private theorem valid_chunk0 : chunk0.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk0 : chunk0.all (goodShape 6 0) = true := by decide

private def e281 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,false]⟩, ⟨[true,true,true,false,true,false],[],[true]⟩,
  115585569897704464233224353597029662732280305383065199348028527649886, [
  (.fR,9),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e282 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true,false]⟩, ⟨[false,true,false,false,false,true],[],[false,true]⟩,
  6042262661210979054841425602105462655958405342439519361851095715424, [
  (.fR,10)]⟩


private def e283 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true,true]⟩, ⟨[true,true,true,false,true,false],[],[false,false,true]⟩,
  231822387576286347574046241844081515097285178409377342231639330407650, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e284 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,false,true]⟩, ⟨[true,true,true,false,true,false],[],[true,false]⟩,
  502110446464224291320786319555063178242213136312660217165354967474264, [
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10)]⟩


private def e285 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,false,false,true]⟩, ⟨[false,true,true,false,true,true],[],[true,false,false]⟩,
  799389758439673427388330155030692867570124731354288649376622487049462, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),
  (.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,11)]⟩


private def e286 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true,false,false]⟩, ⟨[false,true,false,false,false,true],[],[false,true]⟩,
  254211429218287159002549325915649959694505281930464072192004361416286, [
  (.fR,11),(.fR,10)]⟩


private def e287 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true,true,false]⟩, ⟨[true,true,true,false,true,false],[],[false,false,true]⟩,
  2391109411233624467942069392594896428922346797547936828884211110481230, [
  (.fR,11),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e288 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true,true,true]⟩, ⟨[true,true,true,false,true,false],[],[false,false,true,true]⟩,
  624030563871685099213472157640490077655023155741895305188413504481028, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e289 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true,true,true]⟩, ⟨[false,true,true,false,true,true],[],[true,true,true,false,true]⟩,
  46644217419480166980352904377578896140201798894994681581517718281304, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e290 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,false,false,false]⟩, ⟨[false,true,false,false,false,true],[],[true,false]⟩,
  53436549648224586060023489967588860064299370752143435651388812558356, [
  (.fR,11),(.fR,10)]⟩


private def e291 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,false,false,true]⟩, ⟨[true,true,true,false,true,false],[],[false,true,true,false]⟩,
  296950730379085206637267578488877493532420723326348965627908479155696, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e292 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,true,false,false]⟩, ⟨[false,true,false,false,false,true],[],[true,true]⟩,
  1995946805148805930890722976781688129729225823091408726954278519648382, [
  (.fR,11),(.fR,10)]⟩


private def e293 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,true,false,true]⟩, ⟨[true,true,true,false,true,false],[],[true,true,false]⟩,
  270433025990810738938351168580000765402755045496022805903392732450912, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11)]⟩


private def e294 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,true,true,true]⟩, ⟨[true,true,true,false,true,false],[],[true,true,true,true]⟩,
  778159871631708862106903341565036294314487898634019969083860363349179, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e295 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,false,false,true,false]⟩, ⟨[false,true,true,false,true,true],[],[true,false,false,false]⟩,
  53436549648224586060023489967588860064299370752143435651388812558356, [
  (.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,11),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e296 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true,false,true,true]⟩, ⟨[true,true,true,false,true,false],[],[false,false,false,false,true]⟩,
  69500403298100649263086871553644065445551215683127664782286141066068, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e297 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true,true,false,true]⟩, ⟨[true,true,true,false,true,false],[],[false,false,true,false]⟩,
  40190052460204025647072420824585840912080685789953916731069544514380, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12)]⟩


private def e298 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[false,true,true,true,true]⟩, ⟨[false,false,true,false,false,true],[],[false,true,false,true,true]⟩,
  632127381307076845954661473791446284485621362403823220574486213559866, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),
  (.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.t1,10),
  (.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.fR,14),(.tR,13),(.t2,12),
  (.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.tR,14),
  (.f2,13),(.t1,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,15),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),
  (.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e299 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,false,false,true,true]⟩, ⟨[true,true,true,false,true,false],[],[false,true,true,false,true]⟩,
  69930479694199005584962323275744891222653282982239159100504954847162, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e300 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,true,false,false,false]⟩, ⟨[false,true,false,false,false,true],[],[true,true,false,false]⟩,
  2025322284652513481593089528995373883240530684745612349317306244971774, [
  (.fR,12)]⟩


private def chunk1 : List PadEdge := [
  e281,e282,e283,e284,e285,e286,e287,e288,e289,e290,e291,e292,e293,e294,e295,e296,e297,e298,e299,e300]

private theorem valid_chunk1 : chunk1.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk1 : chunk1.all (goodShape 6 0) = true := by decide

private def e301 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,true,false,false,false]⟩, ⟨[false,true,false,false,false,true],[],[true,true,false]⟩,
  49758480776276971647281696344890755616894851873573650025523942549824, [
  (.fR,12),(.fR,11)]⟩


private def e302 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,true,true,false,false]⟩, ⟨[false,true,false,false,false,true],[],[true,true,true,false]⟩,
  108127640500812019830321956233989459142995041182756838806889112948168, [
  (.fR,12)]⟩


private def e303 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,true,true,true,false]⟩, ⟨[true,true,true,false,true,false],[],[true,true,true,true]⟩,
  42971150472515891677274346107499742695059037521598045194057060718585, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e304 : PadEdge :=
  ⟨⟨[false,true,false,false,false,true],[],[true,true,true,true,true]⟩, ⟨[true,true,true,false,true,false],[],[true,true,true,true,true]⟩,
  186942046370471182560202885599225804203027448319190575049500198681818, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e305 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[]⟩, ⟨[false,true,false,false,false,false],[],[]⟩,
  2977810717699135676415094148874981696498033254977687662413565940402482, [
  (.tR,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,7),(.fR,6),(.fR,5),(.tR,4),(.t2,3),
  (.t2,2),(.t2,1),(.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e306 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[false,true]⟩, ⟨[false,true,false,false,false,false],[],[]⟩,
  2480911023153053825507840893567031381051936204875715542060752926453286, [
  (.tR,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,9),(.fR,8),(.fR,7),
  (.fR,6),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),
  (.l2,0)]⟩


private def e307 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[true,false]⟩, ⟨[false,true,false,false,true,false],[],[true]⟩,
  502110446464224291320786319555063178242213136312660217165354967474264, [
  (.fR,9)]⟩


private def e308 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[false,true,true]⟩, ⟨[false,false,false,true,false,true],[],[true,false,true]⟩,
  110124436694950357739581007714487415300652015995968509426655076265244, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),
  (.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,11),(.tR,10),(.f2,9),(.f1,8),
  (.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,11)]⟩


private def e309 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[false,false,false,true]⟩, ⟨[true,true,true,false,true,true],[],[true,false,true,false]⟩,
  34694058011246459561579860704127317548231203551176330021601326849940, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e310 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[true,false,true,true]⟩, ⟨[false,false,false,true,false,true],[],[true,true,false,true,true]⟩,
  619044598741132760184014027728449028816649068902494978581653697792698, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e311 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[true,false,true,true]⟩, ⟨[true,false,true,false,false,false],[],[true,true,false,false,true]⟩,
  70784216810643935821323709661156652417542598098827656147534070378794, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),
  (.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e312 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[true,true,true,false]⟩, ⟨[false,true,false,false,true,false],[],[true,true,true]⟩,
  170008488722720942707806405791087952103825346490868095121719425479326, [
  (.fR,11)]⟩


private def e313 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[false,false,true,false,true]⟩, ⟨[true,true,true,false,true,true],[],[true,true,false,false]⟩,
  3973840092386708713573600026824333197018825370629144801283551759390734, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12)]⟩


private def e314 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[false,false,true,true,true]⟩, ⟨[true,true,true,false,true,true],[],[true,true,false,true,true]⟩,
  720631636186434596094986964206432075080585508845065522272414730041166, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e315 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[true,true,false,false,true]⟩, ⟨[false,false,false,true,false,true],[],[true,true,true,false,true]⟩,
  6649714385416178140673657980342660325851583514063813888480886159950, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13)]⟩


private def e316 : PadEdge :=
  ⟨⟨[false,true,false,false,true,false],[],[true,true,true,true,false]⟩, ⟨[false,true,false,false,true,false],[],[true,true,true,true]⟩,
  121515110993101324613381019731443740160000261554902738791826814366030, [
  (.fR,12)]⟩


private def e317 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[]⟩, ⟨[true,true,true,true,false,true],[],[]⟩,
  2437424905753172986370307774060314869379965497861612073478362210779510, [
  (.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e318 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[]⟩, ⟨[false,false,false,true,true,false],[],[true,false]⟩,
  7524075369459625889421058928343975050677330337599752488152734953788386, [
  (.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),
  (.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e319 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,false]⟩, ⟨[false,true,false,false,true,true],[],[false]⟩,
  1744995137533157606982664027775970339594815324164217564948341999702434, [
  (.fR,9)]⟩


private def e320 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,false]⟩, ⟨[false,true,false,false,true,true],[],[]⟩,
  13046713454953688799661875939833738387271414215912322453403602640024758, [
  (.fR,9),(.fR,8)]⟩


private def chunk2 : List PadEdge := [
  e301,e302,e303,e304,e305,e306,e307,e308,e309,e310,e311,e312,e313,e314,e315,e316,e317,e318,e319,e320]

private theorem valid_chunk2 : chunk2.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk2 : chunk2.all (goodShape 6 0) = true := by decide

private def e321 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true]⟩, ⟨[false,false,false,true,true,false],[],[true,false,true,true]⟩,
  1074375165256684459593238867610289287084735228187361904197884805107834, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.t2,7),
  (.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),
  (.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e322 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,false,true]⟩, ⟨[false,false,false,true,true,false],[],[false,false,true,false]⟩,
  767054835940322084578315196345090677160227582889874069159955786161150, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),
  (.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),
  (.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e323 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,true]⟩, ⟨[true,true,true,true,false,true],[],[true,true,true]⟩,
  950499858915195651536954815963819983001743549642701988749552014470654, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e324 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,false,false,true]⟩, ⟨[false,true,false,false,false,false],[],[]⟩,
  197757555401780962193630764876101830526915333987950944811779311553920, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),
  (.tR,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,11),(.fR,10),
  (.fR,9),(.fR,8),(.fR,7),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e325 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,true,true,true]⟩, ⟨[true,true,true,true,false,true],[],[false,false,true,true]⟩,
  91459318895023714419429606152841451101627771316193137782480408542394, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e326 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,false,true,true]⟩, ⟨[true,true,true,true,false,true],[],[true,false,false,true]⟩,
  80612633511642587802786829641296333273174658044880178575590034795096, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e327 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,false,false]⟩, ⟨[false,true,false,false,true,true],[],[true,true]⟩,
  29375479503707550702366552213685753511304861654203622363027725323392, [
  (.fR,11),(.fR,10)]⟩


private def e328 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,false,true]⟩, ⟨[true,true,true,true,false,true],[],[true,true,false]⟩,
  103073643544159236117857530435520556486509460892683538236124201368180, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11)]⟩


private def e329 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,true,true]⟩, ⟨[true,true,true,true,false,true],[],[true,true,true,true]⟩,
  103356919378184652183001132021735118604289578129647230765226402852448, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e330 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,false,true,false,true]⟩, ⟨[false,false,false,true,true,false],[],[false,false,true]⟩,
  1306870010109464572468183282038531134250803873278689084711761033889102, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,11)]⟩


private def e331 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,true,false,true,true]⟩, ⟨[true,true,true,true,false,true],[],[false,false,false,false,true]⟩,
  276215328276615045882347871320021098710575221786447653508989375980322, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e332 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,true,false,true,true]⟩, ⟨[false,false,false,true,true,false],[],[false,false,true,true,true]⟩,
  650904982200740758099091053604294560906996977585659642006808834033120, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,13)]⟩


private def e333 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,true,true,false,true]⟩, ⟨[true,true,true,true,false,true],[],[false,false,true,false]⟩,
  71553198997446939626675561076010865953641327992524657440690962112696, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12)]⟩


private def e334 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,true,true,true,false]⟩, ⟨[true,true,true,true,false,true],[],[false,false,true,true]⟩,
  148370278717079093692837864867942385964197599323537614034141330316002, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e335 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[false,true,true,true,true]⟩, ⟨[true,true,true,true,false,true],[],[false,false,true,true,true]⟩,
  351658616512605295096207223819784656168452735491719170612253593300842, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e336 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,false,true,true,true]⟩, ⟨[true,true,true,true,false,true],[],[true,false,false,true,true]⟩,
  14252342822936513750821846416355038949139496157046590402828323513648, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e337 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,false,false,true]⟩, ⟨[true,true,true,true,false,true],[],[true,false,true,true]⟩,
  223836293514360315144534673883729474963357212492484098139983237689558, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.fR,12)]⟩


private def e338 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,false,true,false]⟩, ⟨[true,true,true,true,false,true],[],[true,true,false,false]⟩,
  71113528152788957739812066216560526103119331867412265268915225161586, [
  (.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e339 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,false,true,true]⟩, ⟨[true,true,true,true,false,true],[],[true,true,false,false,true]⟩,
  956668326578274383677022921179556042487757675823102032045685045420460, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e340 : PadEdge :=
  ⟨⟨[false,true,false,false,true,true],[],[true,true,true,false,false]⟩, ⟨[false,true,false,false,true,true],[],[true,true,true,false]⟩,
  10046498848876397121561071495609344455939748058024039320185815584194, [
  (.fR,12)]⟩


private def chunk3 : List PadEdge := [
  e321,e322,e323,e324,e325,e326,e327,e328,e329,e330,e331,e332,e333,e334,e335,e336,e337,e338,e339,e340]

private theorem valid_chunk3 : chunk3.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk3 : chunk3.all (goodShape 6 0) = true := by decide

private def e341 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[false]⟩, ⟨[false,true,false,true,false,false],[],[]⟩,
  258096179932356728664888809733724497302850544270559999780353107010434, [
  (.fR,8)]⟩


private def e342 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[false,false]⟩, ⟨[false,true,false,true,false,false],[],[]⟩,
  384209430645869723419624308540971289721176108385724724402968356741686, [
  (.fR,9),(.fR,8)]⟩


private def e343 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,true]⟩, ⟨[false,false,false,true,true,true],[],[false,true,true,false]⟩,
  708652956116923362759691410992601867228076554068457933526788170757984, [
  (.tR,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,9),(.t2,8),(.f2,7),
  (.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),
  (.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e344 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[false,true,false]⟩, ⟨[false,true,false,true,false,false],[],[false,true]⟩,
  33793778599448921066954232752087090574264080906941437440142107027796, [
  (.fR,10)]⟩


private def e345 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,false,true,true]⟩, ⟨[true,true,true,false,false,false],[],[true,false,true,true,true]⟩,
  2361462313488232920789984176041881348277001816005125222446541099271218, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,12),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),(.t2,11),
  (.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),
  (.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),(.f2,12),
  (.f1,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,13)]⟩


private def e346 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,true,false,false]⟩, ⟨[false,true,false,true,false,false],[],[true,true,false]⟩,
  36949422869782830075129450589062727122046514459277879487025106133260, [
  (.fR,11)]⟩


private def e347 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,true,false,true]⟩, ⟨[false,true,true,true,true,true],[],[false,false,true]⟩,
  1512463135315213639982506293620024865283926446942380723069888447281024, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e348 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,true,false,true]⟩, ⟨[false,false,false,true,true,true],[],[false,true,true,false]⟩,
  98901477059099784470484315941208395389111427587006254895142987513886, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,11),
  (.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,10),(.f2,9),
  (.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e349 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,true,true,true]⟩, ⟨[false,true,true,true,true,true],[],[false,false,true,true,true]⟩,
  88208329048727191273276948926268242457599552941719191088946090649294, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0)]⟩


private def e350 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[false,true,false,false,true]⟩, ⟨[true,true,true,true,true,false],[],[true,true,true,true,false]⟩,
  47886458763290574538898371445067889089904961741046506586628029394920, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e351 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,false,false,true,false]⟩, ⟨[false,true,false,true,false,false],[],[true,false,false,true]⟩,
  485138478539044447670995078787310974859587560503993183110857520771154, [
  (.fR,12)]⟩


private def e352 : PadEdge :=
  ⟨⟨[false,true,false,true,false,false],[],[true,false,true,true,true]⟩, ⟨[true,true,true,false,false,false],[],[true,false,true,true,true]⟩,
  263028244498381813003292272505301027163155594815594333628386753006652, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,13)]⟩


private def e353 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[]⟩, ⟨[true,false,false,false,false,false],[],[false]⟩,
  3107133455793962389978754877394575194888431456805388840143751720497358, [
  (.tR,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e354 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,true]⟩, ⟨[true,false,false,false,false,false],[],[]⟩,
  453351643027373442006675521447071644583430720837142555500251622860830, [
  (.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,10),(.fR,9),(.tR,8),
  (.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,8)]⟩


private def e355 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,true,true]⟩, ⟨[true,false,true,true,false,false],[],[false,false,false,true]⟩,
  29150108882731214372886992567179939769579085265199557769737079190084, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),
  (.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e356 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,false,false]⟩, ⟨[false,true,false,true,false,true],[],[true,false]⟩,
  388059576144974139308824327864275833411992161696976697477657493248628, [
  (.fR,10)]⟩


private def e357 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,false,true,true]⟩, ⟨[true,false,true,true,false,false],[],[false]⟩,
  77116152603786380206417394693838450028801979087213638069883630452332, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.f2,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,12),
  (.fR,11),(.tR,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,11),
  (.fR,10),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e358 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,false,false,false]⟩, ⟨[false,true,false,true,false,true],[],[true,false]⟩,
  122763340920505444125139365352639287433902538494461847732948376758810, [
  (.fR,11),(.fR,10)]⟩


private def e359 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,false,true,true]⟩, ⟨[true,false,false,false,false,false],[],[false,false,true,true,false]⟩,
  898093324786000315212911366247908186329383705422033011903839690334332, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e360 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,true,false,false]⟩, ⟨[false,true,false,true,false,true],[],[true,true,false]⟩,
  34164105283006127664682615627497798981072817408134385781890119028326, [
  (.fR,11)]⟩


private def chunk4 : List PadEdge := [
  e341,e342,e343,e344,e345,e346,e347,e348,e349,e350,e351,e352,e353,e354,e355,e356,e357,e358,e359,e360]

private theorem valid_chunk4 : chunk4.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk4 : chunk4.all (goodShape 6 0) = true := by decide

private def e361 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,true,true,true]⟩, ⟨[true,false,false,false,false,false],[],[false,true,true,true,true]⟩,
  153604673887764560682842604989293083829148601346191015615830824905693, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e362 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[false,true,true,true,true]⟩, ⟨[false,true,true,false,true,true],[],[false,false,true,false,true]⟩,
  592536110706054644066500378788975379765945031023638564559476599350020, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.t1,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),
  (.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),
  (.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,14),(.f2,13),(.t1,12),(.f2,11),
  (.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,14),(.fR,13),
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0)]⟩


private def e363 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,true,false,false,true]⟩, ⟨[true,false,false,false,false,false],[],[false,true,false,false,true]⟩,
  248663867557095962703060376822017724881411710457476891899727177943180, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0)]⟩


private def e364 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,true,false,true,false]⟩, ⟨[false,true,false,true,false,true],[],[true,true,false,true]⟩,
  539827676721829629428188604979086662123546463332691122305563865802818, [
  (.fR,12)]⟩


private def e365 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,true,false,true,false]⟩, ⟨[true,false,false,false,false,false],[],[false,true,true]⟩,
  41363710009942927287927520594264146456784907022457034382006109825224, [
  (.fR,12),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,12),(.fR,11),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e366 : PadEdge :=
  ⟨⟨[false,true,false,true,false,true],[],[true,true,true,true,false]⟩, ⟨[true,false,false,false,false,false],[],[false,true,true,true,true]⟩,
  156834352823797141022624817517882276129308830935565041532071838929971, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e367 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[false,true,true]⟩, ⟨[true,false,false,false,false,true],[],[false,false,true,false]⟩,
  111305409169883723853586758388308496398788930471411531642611288873320, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e368 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[false,true,true]⟩, ⟨[true,false,false,false,false,true],[],[false,false,true]⟩,
  1680705642872316201978231752354945614648525110159037242410419421254542, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def e369 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,true,true]⟩, ⟨[true,false,false,false,false,true],[],[true,false,true,true]⟩,
  1814131965171271702995715120594604540627580980554467070936485009832158, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),
  (.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e370 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[false,true,true,true]⟩, ⟨[true,false,false,false,false,true],[],[false,false,true,false,true]⟩,
  445190746483268158245030288808434488808923511775224996386005161127254, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e371 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,true,false,false]⟩, ⟨[false,true,false,true,true,false],[],[true,true,false]⟩,
  629004653696222858488373832186852194344984546579997577334110241623648, [
  (.fR,11)]⟩


private def e372 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,true,true,false]⟩, ⟨[false,true,false,true,true,false],[],[true,true,true]⟩,
  1351907085274380017658964318951010783581950428375599800716224085987040, [
  (.fR,11)]⟩


private def e373 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,true,true,true]⟩, ⟨[true,false,false,false,false,true],[],[true,false,true,true,true]⟩,
  320593200594736371064315392845796968103608401814149384505967667085082, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e374 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[false,true,true,true,true]⟩, ⟨[true,true,true,false,true,true],[],[false,false,false,true]⟩,
  243359667627663221462491640374650562997103215549532227136098851458840, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,14),(.f2,13),(.f1,12),(.f0,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),
  (.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),
  (.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,14),(.fR,13),(.fR,12),(.tR,11),
  (.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0)]⟩


private def e375 : PadEdge :=
  ⟨⟨[false,true,false,true,true,false],[],[true,true,true,false,true]⟩, ⟨[false,true,false,false,true,false],[],[false,false,true,false,true]⟩,
  4346948291259629981472619195235280679611082547699599137395550675108, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e376 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false]⟩, ⟨[false,false,false,false,false,true],[],[true]⟩,
  19437349461842883190457284540516720106615297631040582732970597187776454, [
  (.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e377 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,true]⟩, ⟨[false,false,false,false,false,true],[],[true,false,false]⟩,
  2145429470117764822434606207506679313758817833866792789236964194331754, [
  (.tR,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e378 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,false,true]⟩, ⟨[false,false,false,false,false,true],[],[false,true,true,false]⟩,
  465715172492534334174870356293874608771570071787739768761870794577506, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e379 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,false,true]⟩, ⟨[false,false,false,false,false,true],[],[false,true,true]⟩,
  671807938858613341483677018881299608460690163061242389117347204551088, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.fR,11)]⟩


private def e380 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,true,false]⟩, ⟨[false,true,false,true,true,true],[],[false,true]⟩,
  34694058011246459561579860704127317548231203551176330021601326849940, [
  (.fR,10)]⟩


private def chunk5 : List PadEdge := [
  e361,e362,e363,e364,e365,e366,e367,e368,e369,e370,e371,e372,e373,e374,e375,e376,e377,e378,e379,e380]

private theorem valid_chunk5 : chunk5.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk5 : chunk5.all (goodShape 6 0) = true := by decide

private def e381 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,true,true]⟩, ⟨[false,false,false,false,false,true],[],[true,false,false,true]⟩,
  488619467966393926308763604652170817273235940938528647368316780740148, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e382 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,false,true,true]⟩, ⟨[false,false,false,false,false,true],[],[false,true,true,false,true]⟩,
  541764831535128403359636991017177324490554519815505134444990465643108, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e383 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,false,false,false]⟩, ⟨[false,true,false,true,true,true],[],[true,false]⟩,
  53436549648224586060023489967588860064299370752143435651388812558356, [
  (.fR,11),(.fR,10)]⟩


private def e384 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,false,true,true]⟩, ⟨[false,false,false,false,false,true],[],[true,true,false,false,true]⟩,
  351386918705746761317836715502731642844418547971767066977949867691170, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e385 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,true,false,false]⟩, ⟨[false,true,false,true,true,true],[],[true,true,false]⟩,
  37987798129574678523643182769977595804010142118632368988246705232266, [
  (.fR,11)]⟩


private def e386 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,true,true,false]⟩, ⟨[false,true,false,true,true,true],[],[true,true,true]⟩,
  806527811458981731937436497733300813102836929177540106466052979429338, [
  (.fR,11)]⟩


private def e387 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,true,true,true]⟩, ⟨[false,false,false,false,false,true],[],[true,true,true,true,true]⟩,
  767644298325986654203844045999577223020507644027582899847872882046682, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e388 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,false,false,false,true]⟩, ⟨[false,false,false,false,false,true],[],[false,true,false,false,true]⟩,
  418214317646678022674543425329225092998541566027056312587352465297636, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13)]⟩


private def e389 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,false,false,false,true]⟩, ⟨[false,false,true,false,false,true],[],[true,false,true,true,true]⟩,
  457470525217487016725913112544105551101371568369455521616856494724000, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),
  (.l1,0)]⟩


private def e390 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,false,true,true,false]⟩, ⟨[false,true,false,true,true,true],[],[false,false,true,true]⟩,
  590154323951894966803216262597935235890171393063325879773995848362476, [
  (.fR,12)]⟩


private def e391 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,true,false,false,true]⟩, ⟨[true,false,false,false,true,false],[],[false,false,true,true,true]⟩,
  74154903529551957068751120841684324018360563247347343164517677904086, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0)]⟩


private def e392 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[false,true,false,true,true]⟩, ⟨[true,false,false,false,true,false],[],[false,true,false,false,true]⟩,
  102882993297505557349334909521231606987666289397366868610689307984094, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e393 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,true,true,false,true]⟩, ⟨[false,false,false,false,false,true],[],[true,true,true,true]⟩,
  46644217419480166980352904377578896140201798894994681581517718281304, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13),(.fR,12)]⟩


private def e394 : PadEdge :=
  ⟨⟨[false,true,false,true,true,true],[],[true,true,true,true,true]⟩, ⟨[true,false,true,false,false,true],[],[false,true,true,true]⟩,
  706829235450790199505372139789849915433568597703149734878318190760660, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,14),(.t2,13),(.t2,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),
  (.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,14),(.t2,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),
  (.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,15),(.t2,14),(.t2,13),(.t2,12),
  (.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,15),
  (.t2,14),(.t2,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),
  (.t2,2),(.t2,1),(.l2,0),(.tR,16),(.t2,15),(.f2,14),(.f1,13),(.f0,12),(.t0,11),(.t1,10),(.t2,9),(.t2,8),
  (.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,17),(.f2,16),(.t1,15),(.f2,14),
  (.t1,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,17),(.fR,16),(.fR,15),(.fR,14),(.fR,13),(.fR,12)]⟩


private def e395 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[false]⟩, ⟨[false,true,true,false,false,false],[],[]⟩,
  688924298385158436830760119634019298166066937023095200651978730498652, [
  (.fR,8)]⟩


private def e396 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[true,false]⟩, ⟨[false,true,true,false,false,false],[],[true]⟩,
  4833594547080448630377713571859453271841778512192190598803737255598938, [
  (.fR,9)]⟩


private def e397 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[false,false,true]⟩, ⟨[true,false,false,false,true,true],[],[false,true,true]⟩,
  939924853414374930057218037837082680343954827670293598941146058618276, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,11),(.tR,10),
  (.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e398 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[true,true,true]⟩, ⟨[false,false,false,false,true,false],[],[false,true,true,true]⟩,
  370629326712893465514061661240120323975842289137073869612190267870308, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e399 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[false,true,true,false]⟩, ⟨[false,true,true,false,false,false],[],[false,true,true]⟩,
  473801449340500353540401729826775635136669450221310532626113132836964, [
  (.fR,11)]⟩


private def e400 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[true,false,false,true]⟩, ⟨[false,false,false,false,true,false],[],[false,false,true,true]⟩,
  120519598412780609698214655663650233216874676687154710036681859777848, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12)]⟩


private def chunk6 : List PadEdge := [
  e381,e382,e383,e384,e385,e386,e387,e388,e389,e390,e391,e392,e393,e394,e395,e396,e397,e398,e399,e400]

private theorem valid_chunk6 : chunk6.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk6 : chunk6.all (goodShape 6 0) = true := by decide

private def e401 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[true,true,true,true]⟩, ⟨[false,false,false,false,true,false],[],[false,true,true,true,true]⟩,
  1777636642369351637433495658647899891957596818804270553214868248388057, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e402 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[false,true,true,false,true]⟩, ⟨[false,false,false,false,true,false],[],[false,false,false,true]⟩,
  33303609921898608166941921290839414497433595902617515774623475586108, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13),(.fR,12)]⟩


private def e403 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[true,false,true,true,true]⟩, ⟨[false,false,true,false,true,false],[],[true,true,true,true,true]⟩,
  77437924315729774582609146733423807454199157626282573286018507360332, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.fR,14),(.fR,13)]⟩


private def e404 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[true,false,true,true,true]⟩, ⟨[false,false,false,false,true,true],[],[false,false,true,false,true]⟩,
  810187475548663020256158220775239595936016763378731651093509992032852, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.fR,14),(.fR,13),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),
  (.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.f1,6),
  (.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.t1,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,15),(.f2,14),(.f1,13),
  (.f0,12),(.f0,11),(.t0,10),(.t1,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,15),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),
  (.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,15),(.tR,14),(.t2,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),
  (.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),
  (.f0,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,15),(.f2,14),
  (.t1,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.fR,16),(.fR,15),(.fR,14),(.fR,13)]⟩


private def e405 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[true,true,false,true,true]⟩, ⟨[true,true,false,false,false,false],[],[false,false,true,false]⟩,
  320778545466993806094648605394901592847576110263108670942743767534306, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.fR,13),(.fR,12)]⟩


private def e406 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[true,true,true,true,false]⟩, ⟨[false,false,false,false,true,false],[],[false,true,true,true,true]⟩,
  197818860388055578437795606278732903512162986481275250067380124683539, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def e407 : PadEdge :=
  ⟨⟨[false,true,true,false,false,false],[],[true,true,true,true,true]⟩, ⟨[true,true,true,true,true,false],[],[false,true,true,true]⟩,
  653999994291402811095366484151266236506882277079663670430011907169428, [
  (.tR,12),(.t2,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,14),(.t2,13),(.t2,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.t1,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),(.t0,9),(.f1,8),
  (.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,15),(.f2,14),(.t1,13),(.f2,12),
  (.t1,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,15),
  (.fR,14),(.fR,13),(.fR,12)]⟩


private def e408 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true]⟩, ⟨[false,false,true,false,true,true],[],[true,true]⟩,
  2289532452600240090239944213484405731158125686062439800187978561632054, [
  (.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),
  (.f0,2),(.t0,1),(.l1,0),(.fR,10)]⟩


private def e409 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,true]⟩, ⟨[false,false,true,false,true,true],[],[true,true,false,true]⟩,
  2009043887976087160676209435201305529288180580046870871412232087096174, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),
  (.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),
  (.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e410 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[false,true,false]⟩, ⟨[false,true,true,false,false,true],[],[false,true]⟩,
  34694058011246459561579860704127317548231203551176330021601326849940, [
  (.fR,10)]⟩


private def e411 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,false,false]⟩, ⟨[false,true,true,false,false,true],[],[true]⟩,
  647197864836472720888187289919799790378804610774961956640817079777806, [
  (.fR,10),(.fR,9)]⟩


private def e412 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,true,true]⟩, ⟨[false,false,true,false,true,true],[],[true,true,false,true,true]⟩,
  966105897736078652005958550343530651494660340177064180267147533753954, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),
  (.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e413 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,true,true]⟩, ⟨[true,true,false,false,false,true],[],[true,true,false,false,true]⟩,
  681565329884720937236663148835550181563252252039156778169205901507132, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),
  (.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),(.t2,9),
  (.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),
  (.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e414 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[false,true,true,true]⟩, ⟨[true,false,false,true,false,false],[],[true,true,true,false,true]⟩,
  52660234550285859718559084278450262337136117499848543768192733169360, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0)]⟩


private def e415 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[true,false,false,true]⟩, ⟨[false,false,true,false,true,true],[],[true,false,false,true]⟩,
  336262661656955700866122241347370809236373339534082755303270952915490, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,12),
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),
  (.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12)]⟩


private def e416 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[false,false,true,true,true]⟩, ⟨[false,true,true,false,true,false],[],[true,false,true,true,true]⟩,
  499671284107566115670477694212885779715699598129961784998101892689168, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.t0,10),(.f1,9),
  (.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),(.t2,11),
  (.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,15),(.fR,14),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,14),(.f2,13),(.f1,12),(.t0,11),(.f1,10),(.f0,9),(.t0,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,14),(.tR,13),(.t2,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),
  (.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,14),(.t2,13),(.f2,12),(.f1,11),(.f0,10),
  (.f0,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,14),(.f2,13),(.t1,12),
  (.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,15),
  (.fR,14),(.fR,13)]⟩


private def e417 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[false,true,false,true,true]⟩, ⟨[true,false,false,true,false,false],[],[true,true,false,false,true]⟩,
  194982988209493027139742631060596099333506459345576016841696335604302, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e418 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[false,true,false,true,true]⟩, ⟨[false,false,true,false,true,true],[],[false,true,false,true,true]⟩,
  95632321258053567241360546943114168941779598812951794554110041172084, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.fR,13)]⟩


private def e419 : PadEdge :=
  ⟨⟨[false,true,true,false,false,true],[],[false,true,true,false,true]⟩, ⟨[true,false,false,true,false,false],[],[true,true,true]⟩,
  32125670423712445353037592584864422527267350588425676912290069266244, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,11)]⟩


private def e420 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[false,false,true]⟩, ⟨[false,false,false,false,true,true],[],[true,true,true,false]⟩,
  1410002950894304821013934299234765332757457332649730609817990349834456, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0)]⟩


private def chunk7 : List PadEdge := [
  e401,e402,e403,e404,e405,e406,e407,e408,e409,e410,e411,e412,e413,e414,e415,e416,e417,e418,e419,e420]

private theorem valid_chunk7 : chunk7.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk7 : chunk7.all (goodShape 6 0) = true := by decide

private def e421 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[false,true,true,false]⟩, ⟨[false,true,true,false,true,false],[],[false,true,true]⟩,
  82858078320595748157436036046330834026104495844096571689772906114610, [
  (.fR,11)]⟩


private def e422 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[true,true,true,false]⟩, ⟨[false,true,true,false,true,false],[],[true,true,true]⟩,
  561235199237765389148337246261231402670163856039594359824516180091478, [
  (.fR,11)]⟩


private def e423 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[false,false,false,false,true]⟩, ⟨[false,false,false,false,true,true],[],[true,true,false,false,true]⟩,
  19744890540501729556817109113390592403985205960926480139023108381334, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13)]⟩


private def e424 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[false,false,false,false,true]⟩, ⟨[true,false,false,true,false,true],[],[true,false,true,true,false]⟩,
  397847618544041215128684159049303033901437815136923680637679002333180, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0)]⟩


private def e425 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[false,false,true,false,true]⟩, ⟨[false,false,false,false,true,true],[],[true,true,true,false]⟩,
  690107263583123027443257262610651395354411629743586987594854413620216, [
  (.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.fR,13),(.fR,12)]⟩


private def e426 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[false,false,true,true,false]⟩, ⟨[false,true,true,false,true,false],[],[false,false,true,true]⟩,
  44549413632493060473530997911963765023079301678800364458062746236058, [
  (.fR,12)]⟩


private def e427 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[false,true,false,true,true]⟩, ⟨[false,false,true,true,false,false],[],[false,false,false,false,true]⟩,
  153936429052874663069813103448275559329269330222745743567474356592262, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),
  (.t0,1),(.l1,0),(.fR,13)]⟩


private def e428 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[false,true,true,false,false]⟩, ⟨[false,true,true,false,true,false],[],[false,true,true]⟩,
  203833728034203137202646443078011541137765557043920606187229653256276, [
  (.fR,12),(.fR,11)]⟩


private def e429 : PadEdge :=
  ⟨⟨[false,true,true,false,true,false],[],[true,true,false,false,true]⟩, ⟨[false,false,true,true,false,false],[],[false,true,true,false,true]⟩,
  140645801346471997589445492752050099959194957926145635088508852222996, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,12),(.f2,11),(.f1,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.fR,13)]⟩


private def e430 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[]⟩, ⟨[false,false,false,true,false,false],[],[true]⟩,
  2541717221197410879310353758351124609720642486958626355791351854632536, [
  (.tR,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e431 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[false]⟩, ⟨[false,true,true,false,true,true],[],[]⟩,
  786753273413824018027413117033483132773427877288765321878858837898374, [
  (.fR,8)]⟩


private def e432 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,false,false]⟩, ⟨[false,true,true,false,true,true],[],[true,false]⟩,
  898393274987227465610042229841195045008441109162282266299168253787974, [
  (.fR,10)]⟩


private def e433 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,false,false]⟩, ⟨[false,true,true,false,true,true],[],[true]⟩,
  240707318966243314964127596493814866188780344670850009200380063332282, [
  (.fR,10),(.fR,9)]⟩


private def e434 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,true,false]⟩, ⟨[false,true,true,false,true,true],[],[true,true]⟩,
  819569390154199043956568185686167835427073783410572326777653785475288, [
  (.fR,10)]⟩


private def e435 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,true,true,false]⟩, ⟨[false,true,true,false,true,true],[],[true,true,true]⟩,
  370366224668778129246706191242580676829133473229678484690064459924580, [
  (.fR,11)]⟩


private def e436 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,true,true,false]⟩, ⟨[false,false,false,true,false,false],[],[true,true,true,true]⟩,
  487167634927701343527106570946558619650572927757790120917211921385482, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e437 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[false,false,false,false,true]⟩, ⟨[false,false,false,true,false,false],[],[false,true,false,false,true]⟩,
  83331354789479316172803126297418872298688830022062850186665063136790, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13)]⟩


private def e438 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[false,false,false,false,true]⟩, ⟨[true,false,false,true,true,false],[],[true,true,true,true,false]⟩,
  327093657309466025080790592812703488361004745605092088985621726750922, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0)]⟩


private def e439 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[false,true,true,true,false]⟩, ⟨[false,true,true,false,true,true],[],[false,true,true,true]⟩,
  260851036844820783662225869830897844338916966671534723842995570094010, [
  (.fR,12)]⟩


private def e440 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,false,false,false,false]⟩, ⟨[false,true,true,false,true,true],[],[true,false,false]⟩,
  438749497387904198514724036770454636161583974792568344098634182534070, [
  (.fR,12),(.fR,11)]⟩


private def chunk8 : List PadEdge := [
  e421,e422,e423,e424,e425,e426,e427,e428,e429,e430,e431,e432,e433,e434,e435,e436,e437,e438,e439,e440]

private theorem valid_chunk8 : chunk8.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk8 : chunk8.all (goodShape 6 0) = true := by decide

private def e441 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,false,true,true,true]⟩, ⟨[false,false,true,true,false,true],[],[false,false,false,false,true]⟩,
  547717644895913817151085900543338769991669079943681678759129217323514, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),
  (.t0,1),(.l1,0),(.fR,14),(.fR,13)]⟩


private def e442 : PadEdge :=
  ⟨⟨[false,true,true,false,true,true],[],[true,true,false,true,false]⟩, ⟨[false,true,true,false,true,true],[],[true,true,false,true]⟩,
  270433025990810738938351168580000765402755045496022805903392732450912, [
  (.fR,12)]⟩


private def e443 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[false]⟩, ⟨[false,true,true,true,false,false],[],[]⟩,
  87229805684761153809835073652370418263511878019940053221703937343038, [
  (.fR,8)]⟩


private def e444 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[false]⟩, ⟨[false,false,false,true,false,true],[],[false]⟩,
  306212846804685361258227134551962445421341223004333317219315868965286, [
  (.fR,8),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e445 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true]⟩, ⟨[false,false,false,true,false,true],[],[false,true]⟩,
  903908229057807925576801462116921322025321376168977543193223726009908, [
  (.tR,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e446 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[false,true,true]⟩, ⟨[false,false,false,true,false,true],[],[false,false,false,true]⟩,
  243359667627663221462491640374650562997103215549532227136098851458840, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e447 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,true,true]⟩, ⟨[false,false,false,true,false,true],[],[false,true,true,true]⟩,
  272722005696692645548135279695432274372011401200789209521375114989350, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e448 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,false,true,true]⟩, ⟨[false,false,false,true,false,true],[],[false,true,false,false,true]⟩,
  37313910267189388823957396943601901140800718930507142057025851913234, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e449 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,true,false,true]⟩, ⟨[false,false,false,true,false,true],[],[false,true,true,false]⟩,
  278299190500899278424040859268516507758101881312133831242385226996952, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12)]⟩


private def e450 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,true,true,false]⟩, ⟨[false,false,false,true,false,true],[],[false,true,true,true]⟩,
  109676125875581714055613647341754995384528547364531398496911648663426, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e451 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,true,true,true]⟩, ⟨[false,false,false,true,false,true],[],[false,true,true,true,true]⟩,
  504928797286718509471656265777923970955832422738839948150250105780877, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e452 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[false,false,false,false,true]⟩, ⟨[false,true,false,true,true,true],[],[true,true,false]⟩,
  1231472364771052831680411082085276150617248224061525149312950681638, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,12),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),
  (.l1,0),(.tR,12),(.f2,11),(.t1,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),
  (.l2,0)]⟩


private def e453 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,false,false,true,false]⟩, ⟨[false,true,true,true,false,false],[],[true,false,false,true]⟩,
  117960329177314475599495168817137346193466330113723367792461180548808, [
  (.fR,12)]⟩


private def e454 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,true,false,true,false]⟩, ⟨[false,true,true,true,false,false],[],[true,true,false,true]⟩,
  71113528152788957739812066216560526103119331867412265268915225161586, [
  (.fR,12)]⟩


private def e455 : PadEdge :=
  ⟨⟨[false,true,true,true,false,false],[],[true,true,true,true,false]⟩, ⟨[false,false,false,true,false,true],[],[false,true,true,true,true]⟩,
  323307257197671811575383740703474874296573011987953662176704488979603, [
  (.fR,12),(.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e456 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,true]⟩, ⟨[true,false,true,false,false,true],[],[false,true,true]⟩,
  2198025209226079667139787262990939615180279978461354225421035264466094, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),
  (.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e457 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,true]⟩, ⟨[true,true,false,true,true,false],[],[true,true,true,false]⟩,
  685256701359753926534970087788170937020835127573210108958932979466460, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),
  (.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.t0,6),(.t1,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0)]⟩


private def e458 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,false,false,false]⟩, ⟨[false,true,true,true,false,true],[],[true,false,false]⟩,
  53436549648224586060023489967588860064299370752143435651388812558356, [
  (.fR,11)]⟩


private def e459 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,true,true,true]⟩, ⟨[true,false,true,false,false,true],[],[false,true,true,true,true]⟩,
  633427999612207396284983435283533131145417886780328024328399257848192, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e460 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[false,false,false,false,true]⟩, ⟨[false,true,true,false,false,false],[],[true,false,false,true,true]⟩,
  57640351151597175489231179605590254682200672971235454987972600712074, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.t0,1),
  (.l1,0),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),
  (.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.t1,2),(.t2,1),
  (.l2,0),(.fR,13)]⟩


private def chunk9 : List PadEdge := [
  e441,e442,e443,e444,e445,e446,e447,e448,e449,e450,e451,e452,e453,e454,e455,e456,e457,e458,e459,e460]

private theorem valid_chunk9 : chunk9.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk9 : chunk9.all (goodShape 6 0) = true := by decide

private def e461 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[false,true,false,true,true]⟩, ⟨[true,true,false,true,true,false],[],[false,false,true,false,true]⟩,
  508727805497347513499175516684193803641156786060546472052795679928696, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.f0,10),(.f0,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),
  (.t0,1),(.l1,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.t2,3),
  (.f2,2),(.f1,1),(.l0,0)]⟩


private def e462 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,true,false,false,true]⟩, ⟨[true,false,true,false,false,true],[],[false,true,false,false,true]⟩,
  374256331628913136899682629043855191218962047013898570695556845359156, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0)]⟩


private def e463 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,true,false,true,true]⟩, ⟨[true,false,true,false,false,true],[],[false,true,false,true,true]⟩,
  215941341901592709719085066508969387027738854453119391098356623316158, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.f2,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e464 : PadEdge :=
  ⟨⟨[false,true,true,true,false,true],[],[true,true,true,true,false]⟩, ⟨[false,true,true,true,false,true],[],[true,true,true,true]⟩,
  922054362699939289180217919684595949383194668049636951396437169299535, [
  (.fR,12)]⟩


private def e465 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[false,false,true]⟩, ⟨[false,false,false,true,true,false],[],[true,true,true,false]⟩,
  250582748652619757619256405228642434077304422610103219946765442038676, [
  (.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e466 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[false,true,true]⟩, ⟨[true,false,true,false,true,false],[],[false,false,true]⟩,
  1705019074140803722063278954599338948345328773415963581438859410701126, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.f2,10),
  (.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def e467 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[false,true,true,false]⟩, ⟨[false,true,true,true,true,false],[],[false,true,true]⟩,
  544079838459782942224305245647659971956300715968802269341836620723728, [
  (.fR,11)]⟩


private def e468 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[false,true,true,true]⟩, ⟨[true,false,true,false,true,false],[],[false,false,true,false,true]⟩,
  1246602179123774864100644589114411397140501575814446598906621669796350, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e469 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[true,true,true,true]⟩, ⟨[true,false,true,false,true,false],[],[true,false,true,true,true]⟩,
  40285974469424265867495477656459752440375332017357104954677558842686, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,12),
  (.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e470 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[true,false,true,true,false]⟩, ⟨[false,true,true,true,true,false],[],[true,false,true,true]⟩,
  107100440989694101817768256831905681342291425747123436766562097200626, [
  (.fR,12)]⟩


private def e471 : PadEdge :=
  ⟨⟨[false,true,true,true,true,false],[],[true,true,false,true,false]⟩, ⟨[false,true,true,true,true,false],[],[true,true,false,true]⟩,
  270433025990810738938351168580000765402755045496022805903392732450912, [
  (.fR,12)]⟩


private def e472 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false]⟩, ⟨[false,true,true,true,true,true],[],[]⟩,
  124116433063799575105063448200823295551129634462048840170015620402380, [
  (.fR,8)]⟩


private def e473 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,false]⟩, ⟨[false,false,false,true,true,true],[],[true,true]⟩,
  1436763896166250107724961190713965978935180583422568727951103588737940, [
  (.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e474 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,true]⟩,
  4405298657255689477797524966791914778140695110236919687157534959711314, [
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e475 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,false,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,false,false]⟩,
  137875952633188299751693814864469043218957691560470427504946087577616, [
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e476 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,true,true]⟩,
  1875131345165420002257014980220954906402569340755440252954372709943436, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e477 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,false,false,true]⟩, ⟨[false,false,false,true,true,true],[],[false,true,false,true]⟩,
  45602112225882259268860875498548732470187881561581282324319539904920, [
  (.tR,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12)]⟩


private def e478 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,false,true,true]⟩, ⟨[false,false,false,true,true,true],[],[false,true,true,false,true]⟩,
  8099527276344361046608521566171015900474902193288563807195574681052, [
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e479 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,true,true,false]⟩, ⟨[false,true,true,true,true,true],[],[false,true,true]⟩,
  173980218797015142359435573650616153713576297616284702426416646425204, [
  (.fR,11)]⟩


private def e480 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,false,true,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,false,false,true]⟩,
  169697361759692324442381192917795904515666128891789355215668689790300, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def chunk10 : List PadEdge := [
  e461,e462,e463,e464,e465,e466,e467,e468,e469,e470,e471,e472,e473,e474,e475,e476,e477,e478,e479,e480]

private theorem valid_chunk10 : chunk10.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk10 : chunk10.all (goodShape 6 0) = true := by decide

private def e481 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true,false,false]⟩, ⟨[false,true,true,true,true,true],[],[true,true,false]⟩,
  246435019072696522550323634256207175432376699910519638123469357561952, [
  (.fR,11)]⟩


private def e482 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true,false,false]⟩, ⟨[false,true,true,true,true,true],[],[true,true]⟩,
  2635429148867256233016958146863792757359578439646132455157992216030906, [
  (.fR,11),(.fR,10)]⟩


private def e483 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true,false,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,true,false]⟩,
  537750926202245932531161140617256924759619208013982143303120667604806, [
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,12)]⟩


private def e484 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true,true,false]⟩, ⟨[false,false,false,true,true,true],[],[true,true,true,true]⟩,
  180335255046961958563314066484511721993947995213337119627378222964502, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e485 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true,true,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,true,true,true]⟩,
  1040368714171130689621025739273296378868509882842925004144113560591554, [
  (.tR,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0)]⟩


private def e486 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,true,false,false,true]⟩, ⟨[false,false,false,true,true,true],[],[false,true,true,true,true]⟩,
  83394615197596049348262673974761065216151048836328237865397708389684, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13)]⟩


private def e487 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,true,true,false,true]⟩, ⟨[false,false,false,true,true,true],[],[true,false,false,true]⟩,
  61211395325866657153358782712608688946000647870644105785064953325236, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.fR,12)]⟩


private def e488 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[false,true,true,true,false]⟩, ⟨[false,true,true,true,true,true],[],[false,true,true,true]⟩,
  148370278717079093692837864867942385964197599323537614034141330316002, [
  (.fR,12)]⟩


private def e489 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true,true,false,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,true,true,false]⟩,
  64552758224509755612468491664962599418456805443433739627376154194382, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13)]⟩


private def e490 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true,true,false,true]⟩, ⟨[false,false,false,true,true,true],[],[true,true,true,true]⟩,
  240635300841064623390385750773319640437680562347234990188911325939856, [
  (.tR,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,13),(.fR,12)]⟩


private def e491 : PadEdge :=
  ⟨⟨[false,true,true,true,true,true],[],[true,true,true,true,false]⟩, ⟨[false,true,true,true,true,true],[],[true,true,true,true]⟩,
  183139203835093851626329043405487308495816024754775853685380774849094, [
  (.fR,12)]⟩


private def e492 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[]⟩, ⟨[false,false,true,false,false,false],[],[false]⟩,
  2333946286672841567368650331305524572613748079774212510321807599813322, [
  (.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e493 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false]⟩, ⟨[true,false,false,false,false,false],[],[]⟩,
  3117247108874937163582172556353107163123141355738115255295572027388064, [
  (.fR,8)]⟩


private def e494 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true]⟩, ⟨[false,false,true,false,false,false],[],[false,true]⟩,
  387943826534183220975036180732394325774182211485353485165926859458152, [
  (.tR,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e495 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,true]⟩, ⟨[false,false,true,false,false,false],[],[false,false]⟩,
  246639037996165023485379288900768217580559210927455243627558473817778, [
  (.tR,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,10)]⟩


private def e496 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,true,true]⟩, ⟨[false,false,true,false,false,false],[],[false,true,true,true]⟩,
  6165520574472467607024077508603486713216472572754929237837949137334, [
  (.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e497 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,true,true,true]⟩, ⟨[true,false,true,true,false,false],[],[true,false,true,false,true]⟩,
  254211429218287159002549325915649959694505281930464072192004361416286, [
  (.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,12),
  (.t2,11),(.f2,10),(.f1,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0)]⟩


private def e498 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,false,false,true]⟩, ⟨[false,false,true,false,false,false],[],[false,false,true,true,false]⟩,
  498579279675789561975382868003953940612019312534926854845439913945304, [
  (.tR,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e499 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,false,true,true]⟩, ⟨[false,false,true,false,false,false],[],[false,true,false,false,true]⟩,
  256818146377929674708684001058675496741373773113231256700653233418778, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0)]⟩


private def e500 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,false,false,false,true]⟩, ⟨[true,false,true,true,false,false],[],[false,false,true,true,false]⟩,
  169347499184740463655959763412583151198877879575476668249364165328864, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0)]⟩


private def chunk11 : List PadEdge := [
  e481,e482,e483,e484,e485,e486,e487,e488,e489,e490,e491,e492,e493,e494,e495,e496,e497,e498,e499,e500]

private theorem valid_chunk11 : chunk11.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk11 : chunk11.all (goodShape 6 0) = true := by decide

private def e501 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,false,true,true,false]⟩, ⟨[true,false,false,false,false,false],[],[false,false,true,true]⟩,
  992479287172912878070562805891095163838198105262069330848912677798324, [
  (.fR,12)]⟩


private def e502 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[false,false,true,true,true]⟩, ⟨[false,true,true,false,true,true],[],[false,true,true,true,false]⟩,
  409221315561899877355063734698840230303114565995072337877136900410012, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.t1,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,14),(.tR,13),(.t2,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),
  (.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),
  (.t0,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,14),(.fR,13)]⟩


private def e503 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,false,false,true,true]⟩, ⟨[true,false,true,true,false,false],[],[true,true,false,true,false]⟩,
  71113528152788957739812066216560526103119331867412265268915225161586, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13)]⟩


private def e504 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,false,true,true,false]⟩, ⟨[true,false,false,false,false,false],[],[true,false,true,true]⟩,
  148370278717079093692837864867942385964197599323537614034141330316002, [
  (.fR,12)]⟩


private def e505 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,false,true,true,true]⟩, ⟨[false,true,false,false,false,true],[],[false,true,true,true,true]⟩,
  1138735083581817267201761164356713350314084688730160025390443421292622, [
  (.tR,12),(.t2,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.t2,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,13),(.f2,12),(.t1,11),(.t2,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,14),(.fR,13)]⟩


private def e506 : PadEdge :=
  ⟨⟨[true,false,false,false,false,false],[],[true,true,false,true,true]⟩, ⟨[true,true,true,false,true,false],[],[false,true,true,false,false]⟩,
  1675925353842122579977583683022016444018387138061131034843312068266850, [
  (.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.f1,11),(.t0,10),(.t1,9),(.f2,8),(.t1,7),(.f2,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13),(.tR,12),(.t2,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,13),(.f2,12),(.t1,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0),(.fR,13)]⟩


private def e507 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true]⟩, ⟨[false,true,false,false,true,false],[],[false,true]⟩,
  2622215811691072022997497785398657489245559205433613783599121312093660, [
  (.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),
  (.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),
  (.f2,2),(.t1,1),(.l2,0),(.fR,10)]⟩


private def e508 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,true,true]⟩, ⟨[true,false,true,true,false,true],[],[true,true,true]⟩,
  519132164807908592237455289289422122663731224865454448089331490005730, [
  (.tR,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),
  (.f1,9),(.t0,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,11)]⟩


private def e509 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true,false,false]⟩, ⟨[true,false,false,false,false,true],[],[true,false]⟩,
  381471977079677729029890482999650748701848123932443190254586385982146, [
  (.fR,10)]⟩


private def e510 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true,true,false]⟩, ⟨[true,false,false,false,false,true],[],[true,true]⟩,
  116652254111343823423505275687818268999570516151452862537385446075174, [
  (.fR,10)]⟩


private def e511 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true,false,true,true]⟩, ⟨[false,true,false,false,true,false],[],[false,false,true,false,true]⟩,
  4741278369489570354886465542420612967896952245513306774951852264024102, [
  (.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,12),
  (.f2,11),(.f1,10),(.t0,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,12),
  (.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e512 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true,true,true,false]⟩, ⟨[false,true,false,false,true,false],[],[false,true,false,true,true]⟩,
  901106771479986792656614575403185426704519190352165881126842829737424, [
  (.fR,11),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),
  (.t2,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.t2,10),
  (.t2,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0)]⟩


private def e513 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,false,false,false,true]⟩, ⟨[true,false,true,true,false,true],[],[false,true,true,true,false]⟩,
  148370278717079093692837864867942385964197599323537614034141330316002, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0)]⟩


private def e514 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,false,false,false,true]⟩, ⟨[true,false,true,true,false,true],[],[false,true,true,true]⟩,
  628894325499166493290003555051503329097744080739559385773051135416876, [
  (.tR,12),(.f2,11),(.f1,10),(.f0,9),(.f0,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,12)]⟩


private def e515 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,true,false,false,true]⟩, ⟨[true,false,true,true,false,true],[],[true,false,true,true,true]⟩,
  248600607148979229527600829144675531963949491643211504220994532690286, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.t2,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0)]⟩


private def e516 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[false,true,true,true,false]⟩, ⟨[true,false,false,false,false,true],[],[false,true,true,true]⟩,
  902647503571708390306345712299865753580196961485534769100948418893912, [
  (.fR,12)]⟩


private def e517 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true,false,false,true,true]⟩, ⟨[false,true,false,false,true,false],[],[false,false,false,true]⟩,
  201224754010712510485296168651219470941640196955218738061200361015764, [
  (.tR,12),(.t2,11),(.f2,10),(.f1,9),(.t0,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,13),(.f2,12),(.t1,11),(.t2,10),(.f2,9),(.t1,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,13),(.fR,12),(.tR,11),(.f2,10),(.f1,9),(.f0,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,12)]⟩


private def e518 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true,true,false,false,true]⟩, ⟨[false,true,false,false,true,false],[],[false,false,true,true,true]⟩,
  1270053549983535485134040125941711837008019988917439788393460847661348, [
  (.tR,12),(.f2,11),(.f1,10),(.t0,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,13),(.tR,12),(.t2,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.tR,12),(.f2,11),(.f1,10),(.t0,9),(.f1,8),(.f0,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),
  (.l2,0),(.fR,13)]⟩


private def e519 : PadEdge :=
  ⟨⟨[true,false,false,false,false,true],[],[true,true,true,true,false]⟩, ⟨[true,false,false,false,false,true],[],[true,true,true,true]⟩,
  121515110993101324613381019731443740160000261554902738791826814366030, [
  (.fR,12)]⟩


private def e520 : PadEdge :=
  ⟨⟨[true,false,false,false,true,false],[],[true]⟩, ⟨[false,true,false,false,true,true],[],[false,false]⟩,
  15130160956737806572064558027672494606987682569987827945060367598613318, [
  (.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),
  (.f2,2),(.t1,1),(.l2,0)]⟩


private def chunk12 : List PadEdge := [
  e501,e502,e503,e504,e505,e506,e507,e508,e509,e510,e511,e512,e513,e514,e515,e516,e517,e518,e519,e520]

private theorem valid_chunk12 : chunk12.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by decide

private theorem shape_chunk12 : chunk12.all (goodShape 6 0) = true := by decide

def chunks2 : List (List PadEdge) := [
  chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12]

theorem valid2 : chunks2.flatten.all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by
  simp only [
    chunks2,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,valid_chunk0,
    valid_chunk1,valid_chunk2,valid_chunk3,valid_chunk4,valid_chunk5,valid_chunk6,valid_chunk7,valid_chunk8,
    valid_chunk9,valid_chunk10,valid_chunk11,valid_chunk12]

theorem shape2 : chunks2.flatten.all (goodShape 6 0) = true := by
  simp only [
    chunks2,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_self,shape_chunk0,
    shape_chunk1,shape_chunk2,shape_chunk3,shape_chunk4,shape_chunk5,shape_chunk6,shape_chunk7,shape_chunk8,
    shape_chunk9,shape_chunk10,shape_chunk11,shape_chunk12]

end LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedRoutes
