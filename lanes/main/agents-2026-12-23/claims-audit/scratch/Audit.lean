import LogicUnity.CrossRepo.RoadCrossRootLimitMissed
import LogicUnity.CrossRepo.RoadCrossRootLimitIter
import LogicUnity.CrossRepo.RoadCrossRootLimitLetter
import LogicUnity.CrossRepo.RoadCrossRootLimitTwin
import LogicUnity.CrossRepo.RoadCrossRootLimitExpr
import LogicUnity.CrossRepo.RoadCrossRootLimitInner
import LogicUnity.CrossRepo.RoadCrossRootWindow
import LogicUnity.CrossRepo.RoadCrossRootIndices
import LogicUnity.CrossRepo.RoadCrossRootFeedback
import LogicUnity.CrossRepo.RoadCrossRootOrigin
import LogicUnity.CrossRepo.RoadCrossRootInc
import LogicUnity.CrossRepo.RoadCrossRootIncStep
import LogicUnity.CrossRepo.RoadCrossRootIncIndex
import LogicUnity.CrossRepo.RoadCrossRootIncSame
import LogicUnity.CrossRepo.RoadCrossRootIncSum
import LogicUnity.CrossRepo.RoadCrossRootIncFixed
import LogicUnity.CrossRepo.RoadCrossRootIncWord
import LogicUnity.CrossRepo.RoadCrossRootIncEps
import LogicUnity.CrossRepo.RoadCrossRootIncReader
import LogicUnity.CrossRepo.RoadCrossRootIncAll
import LogicUnity.CrossRepo.RoadCrossRootIncInner
import LogicUnity.CrossRepo.RoadCrossRootIncJunk
import LogicUnity.CrossRepo.RoadCrossRootIncStem
import LogicUnity.CrossRepo.RoadCrossRootIncSplit
import LogicUnity.CrossRepo.RoadCrossRootIncOmega
import LogicUnity.CrossRepo.RoadCrossRootWalk
import LogicUnity.CrossRepo.RoadCrossRootWalkCut
import LogicUnity.CrossRepo.RoadCrossRootWalkCompile
import LogicUnity.CrossRepo.RoadCrossRootWalkLimit
import LogicUnity.CrossRepo.RoadCrossRootWalkAll
import LogicUnity.CrossRepo.RoadCrossRootWalkEnd
import LogicUnity.CrossRepo.RoadCrossRootWalkName
import LogicUnity.CrossRepo.RoadCrossRootWalkSmall
import LogicUnity.CrossRepo.RoadCrossRootWalkParse
import LogicUnity.CrossRepo.RoadCrossRootWalkNameQ
import LogicUnity.CrossRepo.RoadCrossRootWalkParseComplete
import LogicUnity.CrossRepo.RoadCrossRootWalkInverse
import LogicUnity.CrossRepo.RoadCrossRootDigitsHalt
import LogicUnity.CrossRepo.RoadCrossRootDigitsSum
import LogicUnity.CrossRepo.RoadCrossRootComposeRName
import LogicUnity.CrossRepo.RoadCrossRootComposeRPlace
import LogicUnity.CrossRepo.RoadCrossRootComposeRRead
import LogicUnity.CrossRepo.RoadCrossRootComposeREntry
import LogicUnity.CrossRepo.RoadCrossRootComposeRIndex
import LogicUnity.CrossRepo.RoadCrossRootJointParts
import LogicUnity.CrossRepo.RoadCrossRootJointProgram
import LogicUnity.CrossRepo.RoadCrossRootJointRest
import LogicUnity.CrossRepo.RoadCrossRootJointWide
import LogicUnity.CrossRepo.RoadCrossRootSymRead
import LogicUnity.CrossRepo.RoadCrossRootSymName
import LogicUnity.CrossRepo.RoadCrossRootSymCode
import LogicUnity.CrossRepo.RoadCrossRootSymJoint
import GenSyn
import GenParse
import GenCut
import GenFast
import LogicUnity.CrossRepo.DotCrossRootGapAll
import GenJoint
import GenOrd
import GenExact
import GenRead
import MixLaw
import MixSyn
import MixAll
import MixJoint
import GenGap
import GenIff
import TreeAll
import TreeRead
import TreeOrd
import TreeJoint
import TreeFast
import PtrLaw
import PtrRead
import WriteTape
import OverStep
import OverEx
import NestRank
import NestEx
import HighRow
import HighEx
import AnyFlat
import AnyEx
import RepLaw
import SameLaw
import SameDrop
import SameNorm
import SameOrder
import SamePlan
import SameExp
import SameRank
import SameLex
import SameTwo
import SamePlain
import SameShort

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.missed_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transFirst_missed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limit_split
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limit_classified
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.allCode5
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.closingG_led
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.closingG_chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.self_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law5
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest5
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.SegE.close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inc_omega
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inner_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.window_exists
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.named_ready
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.spend_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.run_move
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.increment_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.step_increment_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.step_spend
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.exprG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.exprG_led
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.exprG_names
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.expr_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indexG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indexG_led
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.eps_words_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inner_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law7
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest7
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.snoc_not_mixed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.nameHead_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.same_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.sameG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.head_fixed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixed_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.incCnf_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.word_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.wordG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.written_fed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.epsG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.innerG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.epsC_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.innerC_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reader_composite
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law11
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest11
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reader_chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.idx_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.allW_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.one_function_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inner_gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.innerW_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law13
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest13
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.jstar_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.kstar_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.junk_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.junk_case
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.jstar_target
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.kstar_target
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.third_shape_junk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.nodel_limit_split
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_children
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_sup
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mstar
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mbody_root
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mstar_times
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mstar_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mstar_second
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.allCode13
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mbody_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameChild_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.ltName_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameFor
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameFor_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameFor_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.comparisonC
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.accepts_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.denotes_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_agrees
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.sameGR_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWR_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.endpointE_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.comparisonE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameR_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameR_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.pickQ_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.parseE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWP_free
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWP_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameQ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.parse_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWP_class_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.kinds_image
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.unK_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.stepS_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWS_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allW_bounded
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.digitsOf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.digitsOf_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.digitsOf_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.timesOmegaR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.addR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.backR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.timesOmegaR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.timesOmegaR_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.addR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.addR_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.backR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.backR_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameOfCut_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameOfCut_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameC
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameC_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameC_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.pTape_place
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.termName_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameR_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.term_exists
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.sum_parts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.omega_part
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.parts_induction
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameJ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.law_extends
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.translator_of_primes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.closure_larger
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.Prime.shape
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.SymBase
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.symD_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.SymBase.found
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.symC_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.symC_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Desc.unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.cmpT_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.covered13_extends
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameS_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.iterated_larger
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.twice_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Syn.reads
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readG_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.cutOf_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nameC_total
#print axioms LogicUnity.CrossRepo.DotCrossRootGapCompile.name_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.translator_rest
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpV_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.parts_of_describable
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameT_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.genC_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.deep_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Pass.close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.MRow.reads
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.small_row
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameM_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameU_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.describable_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.small_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.small_word
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.translator_restM
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.every_row
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeD_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpZ_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameZ_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.TreeBase.found
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Moves.ptr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameY_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeD
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeD_reads
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonG
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonG_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonG_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Pass.over
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.every_over
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Moves.nest
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.every_nest
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Moves.high
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.every_high
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Moves.cut
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mk_amount
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.every_cut
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Moves.rep
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Moves.same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.drop_word
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.drop_cap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.one_pointer
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.row_lt_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mix_row
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Moves.every
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.exN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Moves.all_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rows_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rows_lt_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rowE_lt_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rowE_order
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.plain_amount
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.plain_row
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.plain_top
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rows_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canon_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canon_sub
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canon_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rowE_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rowE_eq_iff
