import LogicUnity.CrossRepo.AppDyadicCritical
import Extra
import LogicUnity.CrossRepo.JointPinsFullLimitErase
import LogicUnity.CrossRepo.RealizeQiComparison
import LogicUnity.CrossRepo.RoadCrossRootMainStage0
import LogicUnity.CrossRepo.RoadCrossRootMainTrack
import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainFamily
import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainMove
import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainTypes
import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainValue
import LogicUnity.CrossRepo.RoadCrossRootMainTrackExt
import LogicUnity.CrossRepo.RoadCrossRootMainTrackExtFive
import LogicUnity.CrossRepo.RoadCrossRootMainTrackExtOrd
import LogicUnity.CrossRepo.RoadCrossRootMainTrackFamilies
import LogicUnity.CrossRepo.RoadCrossRootMainTrackOrd
import LogicUnity.CrossRepo.RoadCrossRootMainTrackOrdForms
import LogicUnity.CrossRepo.RoadCrossRootMainTrackOrdTests
import LogicUnity.CrossRepo.RoadCrossRootMainTrackPair
import LogicUnity.CrossRepo.RoadCrossRootMainTrackPairStay
import LogicUnity.CrossRepo.RoadCrossRootMainTrackRes
import LogicUnity.CrossRepo.RoadCrossRootMainTrackResCommon
import LogicUnity.CrossRepo.RoadCrossRootMainTrackResCore
import LogicUnity.CrossRepo.RoadCrossRootMainTrackResFrame
import LogicUnity.CrossRepo.RoadCrossRootMainTrackStatement
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTapes
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTests
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTorFamily
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTorLocate
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTorNames
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwo
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwoMove
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwrAction
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwrHeight

/-! Written by `names.py`: type and axioms of every name in brackets in `lanes/main/track-a/EXPOSITION.md`, in the order of the page. -/

#check @LogicUnity.CrossRepo.AppDyadicCritical.Leveled
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.Leveled
#check @LogicUnity.CrossRepo.RealizeQiComparison.index
#print axioms LogicUnity.CrossRepo.RealizeQiComparison.index
#check @LogicUnity.CrossRepo.RealizeQiComparison.zero_iff
#print axioms LogicUnity.CrossRepo.RealizeQiComparison.zero_iff
#check @LogicUnity.CrossRepo.MainTrack.point_eq
#print axioms LogicUnity.CrossRepo.MainTrack.point_eq
#check @LogicUnity.CrossRepo.MainTrack.point_mono
#print axioms LogicUnity.CrossRepo.MainTrack.point_mono
#check @LogicUnity.CrossRepo.MainTrack.point_fixed
#print axioms LogicUnity.CrossRepo.MainTrack.point_fixed
#check @LogicUnity.CrossRepo.MainTrack.Page.omit_zero
#print axioms LogicUnity.CrossRepo.MainTrack.Page.omit_zero
#check @LogicUnity.CrossRepo.MainTrack.Page.omit_one
#print axioms LogicUnity.CrossRepo.MainTrack.Page.omit_one
#check @LogicUnity.CrossRepo.MainTrack.slot_kappa
#print axioms LogicUnity.CrossRepo.MainTrack.slot_kappa
#check @LogicUnity.CrossRepo.MainTrack.Family
#print axioms LogicUnity.CrossRepo.MainTrack.Family
#check @LogicUnity.CrossRepo.MainTrack.Laws
#print axioms LogicUnity.CrossRepo.MainTrack.Laws
#check @LogicUnity.CrossRepo.MainTrack.Page.two_ways
#print axioms LogicUnity.CrossRepo.MainTrack.Page.two_ways
#check @LogicUnity.CrossRepo.MainTrack.Page.omit_three
#print axioms LogicUnity.CrossRepo.MainTrack.Page.omit_three
#check @LogicUnity.CrossRepo.MainTrack.Page.supp_three
#print axioms LogicUnity.CrossRepo.MainTrack.Page.supp_three
#check @LogicUnity.CrossRepo.MainTrack.pins
#print axioms LogicUnity.CrossRepo.MainTrack.pins
#check @LogicUnity.CrossRepo.MainTrack.tables
#print axioms LogicUnity.CrossRepo.MainTrack.tables
#check @LogicUnity.CrossRepo.MainTrack.idempotents
#print axioms LogicUnity.CrossRepo.MainTrack.idempotents
#check @LogicUnity.CrossRepo.MainTrack.critical
#print axioms LogicUnity.CrossRepo.MainTrack.critical
#check @LogicUnity.CrossRepo.MainTrack.Page.edge_one
#print axioms LogicUnity.CrossRepo.MainTrack.Page.edge_one
#check @LogicUnity.CrossRepo.MainTrack.four_laws
#print axioms LogicUnity.CrossRepo.MainTrack.four_laws
#check @LogicUnity.CrossRepo.MainTrack.literal_fails
#print axioms LogicUnity.CrossRepo.MainTrack.literal_fails
#check @LogicUnity.CrossRepo.MainTrack.IsMap
#print axioms LogicUnity.CrossRepo.MainTrack.IsMap
#check @LogicUnity.CrossRepo.MainTrack.laws_iff
#print axioms LogicUnity.CrossRepo.MainTrack.laws_iff
#check @LogicUnity.CrossRepo.MainTrack.four_unique
#print axioms LogicUnity.CrossRepo.MainTrack.four_unique
#check @LogicUnity.CrossRepo.MainTrack.four_common
#print axioms LogicUnity.CrossRepo.MainTrack.four_common
#check @LogicUnity.CrossRepo.MainTrack.Page.common_single
#print axioms LogicUnity.CrossRepo.MainTrack.Page.common_single
#check @LogicUnity.CrossRepo.MainTrack.Page.marks_in
#print axioms LogicUnity.CrossRepo.MainTrack.Page.marks_in
#check @LogicUnity.CrossRepo.MainTrack.pins_marks
#print axioms LogicUnity.CrossRepo.MainTrack.pins_marks
#check @LogicUnity.CrossRepo.MainTrack.tables_marks
#print axioms LogicUnity.CrossRepo.MainTrack.tables_marks
#check @LogicUnity.CrossRepo.MainTrack.idempotents_marks
#print axioms LogicUnity.CrossRepo.MainTrack.idempotents_marks
#check @LogicUnity.CrossRepo.MainTrack.three_same
#print axioms LogicUnity.CrossRepo.MainTrack.three_same
#check @LogicUnity.CrossRepo.MainTrack.movers_same
#print axioms LogicUnity.CrossRepo.MainTrack.movers_same
#check @LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Exact
#check @LogicUnity.CrossRepo.MainTrack.exact_iff
#print axioms LogicUnity.CrossRepo.MainTrack.exact_iff
#check @LogicUnity.CrossRepo.MainTrack.four_same_iff
#print axioms LogicUnity.CrossRepo.MainTrack.four_same_iff
#check @LogicUnity.CrossRepo.MainTrack.Page.back_iff
#print axioms LogicUnity.CrossRepo.MainTrack.Page.back_iff
#check @LogicUnity.CrossRepo.MainTrack.OrdFamily
#print axioms LogicUnity.CrossRepo.MainTrack.OrdFamily
#check @LogicUnity.CrossRepo.MainTrack.OrdLaws
#print axioms LogicUnity.CrossRepo.MainTrack.OrdLaws
#check @LogicUnity.CrossRepo.MainTrack.ordLaws_iff
#print axioms LogicUnity.CrossRepo.MainTrack.ordLaws_iff
#check @LogicUnity.CrossRepo.MainTrack.hasForm_iff
#print axioms LogicUnity.CrossRepo.MainTrack.hasForm_iff
#check @LogicUnity.CrossRepo.MainTrack.forms_not_unique
#print axioms LogicUnity.CrossRepo.MainTrack.forms_not_unique
#check @LogicUnity.CrossRepo.MainTrack.OrdFamily.Whole
#print axioms LogicUnity.CrossRepo.MainTrack.OrdFamily.Whole
#check @LogicUnity.CrossRepo.MainTrack.dilators_whole
#print axioms LogicUnity.CrossRepo.MainTrack.dilators_whole
#check @LogicUnity.CrossRepo.MainTrack.four_whole_iff
#print axioms LogicUnity.CrossRepo.MainTrack.four_whole_iff
#check @LogicUnity.CrossRepo.MainTrack.plain_words_fail
#print axioms LogicUnity.CrossRepo.MainTrack.plain_words_fail
#check @LogicUnity.CrossRepo.MainTrack.OrdLaws.wf_iff
#print axioms LogicUnity.CrossRepo.MainTrack.OrdLaws.wf_iff
#check @LogicUnity.CrossRepo.MainStage0.patterns_occur
#print axioms LogicUnity.CrossRepo.MainStage0.patterns_occur
#check @LogicUnity.CrossRepo.MainStage0.core_is_segment
#print axioms LogicUnity.CrossRepo.MainStage0.core_is_segment
#check @LogicUnity.CrossRepo.MainStage0.core_countable
#print axioms LogicUnity.CrossRepo.MainStage0.core_countable
#check @LogicUnity.CrossRepo.MainTrack.core_no_laws
#print axioms LogicUnity.CrossRepo.MainTrack.core_no_laws
#check @LogicUnity.CrossRepo.MainTrack.related_marks
#print axioms LogicUnity.CrossRepo.MainTrack.related_marks
#check @LogicUnity.CrossRepo.MainTrack.core_wall
#print axioms LogicUnity.CrossRepo.MainTrack.core_wall
#check @LogicUnity.CrossRepo.MainTrack.core_marks_stay
#print axioms LogicUnity.CrossRepo.MainTrack.core_marks_stay
#check @LogicUnity.CrossRepo.MainTrack.value_map
#print axioms LogicUnity.CrossRepo.MainTrack.value_map
#check @LogicUnity.CrossRepo.MainTrack.Frame
#print axioms LogicUnity.CrossRepo.MainTrack.Frame
#check @LogicUnity.CrossRepo.MainTrack.moved_frame
#print axioms LogicUnity.CrossRepo.MainTrack.moved_frame
#check @LogicUnity.CrossRepo.MainTrack.moved_keeps
#print axioms LogicUnity.CrossRepo.MainTrack.moved_keeps
#check @LogicUnity.CrossRepo.MainTrack.moved_related
#print axioms LogicUnity.CrossRepo.MainTrack.moved_related
#check @LogicUnity.CrossRepo.MainTrack.Chain.chained_action
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.chained_action
#check @LogicUnity.CrossRepo.MainTrack.Chain.chained_keeps
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.chained_keeps
#check @LogicUnity.CrossRepo.MainTrack.Chain.rule_action
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.rule_action
#check @LogicUnity.CrossRepo.MainTrack.Chain.block_chain
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.block_chain
#check @LogicUnity.CrossRepo.MainTrack.Chain.move_iff
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.move_iff
#check @LogicUnity.CrossRepo.MainTrack.Chain.post_wall
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.post_wall
#check @LogicUnity.CrossRepo.MainTrack.Chain.towered_action
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.towered_action
#check @LogicUnity.CrossRepo.MainTrack.Chain.towered_keeps
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.towered_keeps
#check @LogicUnity.CrossRepo.MainTrack.Twr.tower_rule
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.tower_rule
#check @LogicUnity.CrossRepo.MainTrack.Twr.low_iff
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.low_iff
#check @LogicUnity.CrossRepo.MainTrack.Twr.locate_iff
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.locate_iff
#check @LogicUnity.CrossRepo.MainTrack.Chain.foot
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.foot
#check @LogicUnity.CrossRepo.MainTrack.Chain.rung
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.rung
#check @LogicUnity.CrossRepo.MainTrack.Chain.rising_action
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.rising_action
#check @LogicUnity.CrossRepo.MainTrack.Chain.two_chain
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.two_chain
#check @LogicUnity.CrossRepo.MainTrack.lower_moves
#print axioms LogicUnity.CrossRepo.MainTrack.lower_moves
#check @LogicUnity.CrossRepo.MainTrack.upper_follows
#print axioms LogicUnity.CrossRepo.MainTrack.upper_follows
#check @LogicUnity.CrossRepo.MainTrack.Least
#print axioms LogicUnity.CrossRepo.MainTrack.Least
#check @LogicUnity.CrossRepo.MainTrack.one_mark
#print axioms LogicUnity.CrossRepo.MainTrack.one_mark
#check @LogicUnity.CrossRepo.MainTrack.one_mark_moves
#print axioms LogicUnity.CrossRepo.MainTrack.one_mark_moves
#check @LogicUnity.CrossRepo.MainTrack.Chain.one_mark_least
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.one_mark_least
#check @LogicUnity.CrossRepo.MainTrack.Chain.towered_pairs
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.towered_pairs
#check @LogicUnity.CrossRepo.MainTrack.Chain.slide_rel
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.slide_rel
#check @LogicUnity.CrossRepo.MainTrack.core_some_unreached
#print axioms LogicUnity.CrossRepo.MainTrack.core_some_unreached
#check @LogicUnity.CrossRepo.MainTrack.Chain.inner_unreached
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.inner_unreached
#check @LogicUnity.CrossRepo.MainTrack.any_ends
#print axioms LogicUnity.CrossRepo.MainTrack.any_ends
#check @LogicUnity.CrossRepo.MainTrack.LeastR
#print axioms LogicUnity.CrossRepo.MainTrack.LeastR
#check @LogicUnity.CrossRepo.MainTrack.five_new
#print axioms LogicUnity.CrossRepo.MainTrack.five_new
#check @LogicUnity.CrossRepo.MainTrack.Chain.towered_new
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.towered_new
#check @LogicUnity.CrossRepo.MainTrack.Chain.rising_laws
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.rising_laws
#check @LogicUnity.CrossRepo.MainTrack.Least.weaken
#print axioms LogicUnity.CrossRepo.MainTrack.Least.weaken
#check @LogicUnity.CrossRepo.MainTrack.arrows_unique
#print axioms LogicUnity.CrossRepo.MainTrack.arrows_unique
#check @LogicUnity.CrossRepo.MainTrack.Laws.leastR
#print axioms LogicUnity.CrossRepo.MainTrack.Laws.leastR
#check @LogicUnity.CrossRepo.MainTrack.any_blocks
#print axioms LogicUnity.CrossRepo.MainTrack.any_blocks
#check @LogicUnity.CrossRepo.MainTrack.ord_least_fails
#print axioms LogicUnity.CrossRepo.MainTrack.ord_least_fails
#check @LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_least_fails
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_least_fails
#check @LogicUnity.CrossRepo.MainTrack.Chain.chainOrd
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.chainOrd
#check @LogicUnity.CrossRepo.MainTrack.Twr.towerOrd
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.towerOrd
#check @LogicUnity.CrossRepo.MainTrack.Twr.common
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.common
#check @LogicUnity.CrossRepo.MainTrack.Chain.chainOrd_frame
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.chainOrd_frame
#check @LogicUnity.CrossRepo.MainTrack.Chain.chainOrd_whole
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.chainOrd_whole
#check @LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_frame
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_frame
#check @LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_whole
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_whole
#check @LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_reached
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_reached
#check @LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_wf
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.towerOrd_wf
#check @LogicUnity.CrossRepo.MainTrack.tail_no_name
#print axioms LogicUnity.CrossRepo.MainTrack.tail_no_name
