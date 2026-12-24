import LogicUnity.CrossRepo.BOPathPositionLV
import LogicUnity.CrossRepo.BOPathPositionLarge
import LogicUnity.CrossRepo.JointPinsRankProducts
import LogicUnity.CrossRepo.JointPinsRankQi
import LogicUnity.CrossRepo.PointerCoverFour
import LogicUnity.CrossRepo.PointerCoverMixed
import LogicUnity.CrossRepo.PointerCoverSharp
import LogicUnity.CrossRepo.PointerCoverTower
import LogicUnity.CrossRepo.PointerCoverTypeSegment
import LogicUnity.TrackA.RawBLP
import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
import LogicUnity.CrossRepo.RealizeTapeRecognition
import LogicUnity.CrossRepo.RoadCrossRootLiteral
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOcc
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOccFront
import LogicUnity.CrossRepo.RoadCrossRootMainStage0
import LogicUnity.CrossRepo.RoadCrossRootMainStage2b
import LogicUnity.CrossRepo.RoadCrossRootMainStage2c
import LogicUnity.CrossRepo.RoadCrossRootPlainRank
import LogicUnity.CrossRepo.RoadFiniteProofAudOrder
import LogicUnity.CrossRepo.RoadFiniteProofAudScope
import LogicUnity.CrossRepo.RoadFiniteProofUpChain
import LogicUnity.CrossRepo.RoadMixedPage
import LogicUnity.CrossRepo.RoadRankADiagonal
import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.RoadWeakBaseChain

/-! Written by `names.py`: type and axioms of the names in brackets in `lanes/main/mixed/EXPOSITION.md`, in the order of the page. -/

#check @LogicUnity.CrossRepo.RoadCrossRoot.Plain.valid_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.valid_iff
#check @LogicUnity.CrossRepo.RoadCrossRoot.Plain.plainRank_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.plainRank_iff
#check @LogicUnity.TrackA.Raw.hasRankRaw_unique
#print axioms LogicUnity.TrackA.Raw.hasRankRaw_unique
#check @LogicUnity.CrossRepo.MainStage2c.ranks_from_map
#print axioms LogicUnity.CrossRepo.MainStage2c.ranks_from_map
#check @LogicUnity.CrossRepo.MainStage2c.ranks_from_measure
#print axioms LogicUnity.CrossRepo.MainStage2c.ranks_from_measure
#check @LogicUnity.CrossRepo.MainStage0.core_is_segment
#print axioms LogicUnity.CrossRepo.MainStage0.core_is_segment
#check @LogicUnity.CrossRepo.MainStage0.core_countable
#print axioms LogicUnity.CrossRepo.MainStage0.core_countable
#check @LogicUnity.CrossRepo.MainStage0.height_is_buchholz
#print axioms LogicUnity.CrossRepo.MainStage0.height_is_buchholz
#check @LogicUnity.CrossRepo.MainStage0.height_is_wilken
#print axioms LogicUnity.CrossRepo.MainStage0.height_is_wilken
#check @LogicUnity.CrossRepo.MainStage2b.epsilon_member
#print axioms LogicUnity.CrossRepo.MainStage2b.epsilon_member
#check @LogicUnity.CrossRepo.PointerCover.Stack.Mixed.rank_raise
#print axioms LogicUnity.CrossRepo.PointerCover.Stack.Mixed.rank_raise
#check @LogicUnity.CrossRepo.BOPath.Above.Product.large_mem
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_mem
#check @LogicUnity.CrossRepo.BOPath.Above.Product.large_range
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_range
#check @LogicUnity.CrossRepo.BOPath.Above.Product.large_zero
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.large_zero
#check @LogicUnity.CrossRepo.PointerCover.Stack.Mixed.move_eq
#print axioms LogicUnity.CrossRepo.PointerCover.Stack.Mixed.move_eq
#check @LogicUnity.CrossRepo.RoadMixedPage.mixed_ranked
#print axioms LogicUnity.CrossRepo.RoadMixedPage.mixed_ranked
#check @LogicUnity.CrossRepo.MainStage2b.tape_recognized
#print axioms LogicUnity.CrossRepo.MainStage2b.tape_recognized
#check @LogicUnity.CrossRepo.MainBench.mixedOcc
#print axioms LogicUnity.CrossRepo.MainBench.mixedOcc
#check @LogicUnity.CrossRepo.MainStage2b.compare_answers
#print axioms LogicUnity.CrossRepo.MainStage2b.compare_answers
#check @LogicUnity.CrossRepo.MainStage2b.compare_right
#print axioms LogicUnity.CrossRepo.MainStage2b.compare_right
#check @LogicUnity.CrossRepo.MainBench.mixed_compare
#print axioms LogicUnity.CrossRepo.MainBench.mixed_compare
#check @LogicUnity.CrossRepo.MainBench.mixed_agree
#print axioms LogicUnity.CrossRepo.MainBench.mixed_agree
#check @LogicUnity.CrossRepo.MainStage2b.canonical_exists
#print axioms LogicUnity.CrossRepo.MainStage2b.canonical_exists
#check @LogicUnity.CrossRepo.MainStage2b.canonical_unique
#print axioms LogicUnity.CrossRepo.MainStage2b.canonical_unique
#check @LogicUnity.CrossRepo.MainStage2b.canonical_least_depth
#print axioms LogicUnity.CrossRepo.MainStage2b.canonical_least_depth
#check @LogicUnity.CrossRepo.MainStage2b.base_change
#print axioms LogicUnity.CrossRepo.MainStage2b.base_change
#check @LogicUnity.CrossRepo.MainStage2b.positions_type
#print axioms LogicUnity.CrossRepo.MainStage2b.positions_type
#check @LogicUnity.CrossRepo.MainStage2b.positions_type_all
#print axioms LogicUnity.CrossRepo.MainStage2b.positions_type_all
#check @LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration.type_low
#print axioms LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration.type_low
#check @LogicUnity.CrossRepo.PointerCover.Stack.height_least
#print axioms LogicUnity.CrossRepo.PointerCover.Stack.height_least
#check @LogicUnity.CrossRepo.PointerCover.Stack.Mixed.cofinal
#print axioms LogicUnity.CrossRepo.PointerCover.Stack.Mixed.cofinal
#check @LogicUnity.CrossRepo.RoadMixedPage.mixed_named
#print axioms LogicUnity.CrossRepo.RoadMixedPage.mixed_named
#check @LogicUnity.CrossRepo.MainStage2b.chain_name_domain
#print axioms LogicUnity.CrossRepo.MainStage2b.chain_name_domain
#check @LogicUnity.CrossRepo.MainStage2b.chain_name_exact
#print axioms LogicUnity.CrossRepo.MainStage2b.chain_name_exact
#check @LogicUnity.CrossRepo.MainStage2b.chain_name_equal
#print axioms LogicUnity.CrossRepo.MainStage2b.chain_name_equal
#check @LogicUnity.CrossRepo.MainStage2b.chain_name_order
#print axioms LogicUnity.CrossRepo.MainStage2b.chain_name_order
#check @LogicUnity.CrossRepo.RoadCrossRoot.spectrum
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.spectrum
#check @LogicUnity.CrossRepo.MainStage2b.chain_name_cofinal
#print axioms LogicUnity.CrossRepo.MainStage2b.chain_name_cofinal
#check @LogicUnity.CrossRepo.MainStage2b.runs_right
#print axioms LogicUnity.CrossRepo.MainStage2b.runs_right
#check @LogicUnity.CrossRepo.MainStage2b.runs_total
#print axioms LogicUnity.CrossRepo.MainStage2b.runs_total
#check @LogicUnity.CrossRepo.MainStage2b.run_example
#print axioms LogicUnity.CrossRepo.MainStage2b.run_example
#check @LogicUnity.CrossRepo.MainStage2b.tapes_wqo
#print axioms LogicUnity.CrossRepo.MainStage2b.tapes_wqo
#check @LogicUnity.CrossRepo.MainStage2b.tapes_wqo_monotone
#print axioms LogicUnity.CrossRepo.MainStage2b.tapes_wqo_monotone
#check @LogicUnity.CrossRepo.MainStage2b.beta_ranks
#print axioms LogicUnity.CrossRepo.MainStage2b.beta_ranks
#check @LogicUnity.CrossRepo.MainStage2b.beta_cut_free
#print axioms LogicUnity.CrossRepo.MainStage2b.beta_cut_free
#check @LogicUnity.CrossRepo.MainStage2b.beta_consistent
#print axioms LogicUnity.CrossRepo.MainStage2b.beta_consistent
#check @LogicUnity.CrossRepo.MainStage2b.beta_reversal
#print axioms LogicUnity.CrossRepo.MainStage2b.beta_reversal
#check @LogicUnity.CrossRepo.RoadMixedPage.succ_attained
#print axioms LogicUnity.CrossRepo.RoadMixedPage.succ_attained
#check @LogicUnity.CrossRepo.RoadMixedPage.missed_succ
#print axioms LogicUnity.CrossRepo.RoadMixedPage.missed_succ
#check @LogicUnity.CrossRepo.RoadMixedPage.heights_attained
#print axioms LogicUnity.CrossRepo.RoadMixedPage.heights_attained
#check @LogicUnity.CrossRepo.RoadMixedPage.missed_heights
#print axioms LogicUnity.CrossRepo.RoadMixedPage.missed_heights
#check @LogicUnity.CrossRepo.RoadRankA.attained
#print axioms LogicUnity.CrossRepo.RoadRankA.attained
#check @LogicUnity.CrossRepo.RoadRankA.peak_outside
#print axioms LogicUnity.CrossRepo.RoadRankA.peak_outside
#check @LogicUnity.CrossRepo.RoadRankA.peak_rows
#print axioms LogicUnity.CrossRepo.RoadRankA.peak_rows
#check @LogicUnity.CrossRepo.RoadRankA.all_room
#print axioms LogicUnity.CrossRepo.RoadRankA.all_room
#check @LogicUnity.CrossRepo.RealizeTapeRecognition.Admitted
#print axioms LogicUnity.CrossRepo.RealizeTapeRecognition.Admitted
#check @LogicUnity.CrossRepo.RealizeTapeRecognition.named
#print axioms LogicUnity.CrossRepo.RealizeTapeRecognition.named
#check @LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_total
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_total
#check @LogicUnity.CrossRepo.MainBench.mixed_occ
#print axioms LogicUnity.CrossRepo.MainBench.mixed_occ
#check @LogicUnity.CrossRepo.MainBench.mixed_front
#print axioms LogicUnity.CrossRepo.MainBench.mixed_front
#check @LogicUnity.CrossRepo.MainStage2b.stem_chart
#print axioms LogicUnity.CrossRepo.MainStage2b.stem_chart
#check @LogicUnity.CrossRepo.RoadStem256.mixed_fifth
#print axioms LogicUnity.CrossRepo.RoadStem256.mixed_fifth
#check @LogicUnity.CrossRepo.MainBench.MixedLeast
#print axioms LogicUnity.CrossRepo.MainBench.MixedLeast
#check @LogicUnity.CrossRepo.RealizeTapePointwise.Counter.no_least
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.no_least
#check @LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_no_least
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_no_least
#check @LogicUnity.CrossRepo.RoadMixedPage.counter_not_mixed
#print axioms LogicUnity.CrossRepo.RoadMixedPage.counter_not_mixed
#check @LogicUnity.CrossRepo.PointerCover.Stack.Four.wqo
#print axioms LogicUnity.CrossRepo.PointerCover.Stack.Four.wqo
#check @LogicUnity.CrossRepo.RoadFiniteProof.Up.covers_iff_emb
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Up.covers_iff_emb
#check @LogicUnity.CrossRepo.RoadFiniteProof.Aud.covers_clash_free
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Aud.covers_clash_free
#check @LogicUnity.CrossRepo.RoadFiniteProof.Aud.before_trans_free
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Aud.before_trans_free
#check @LogicUnity.CrossRepo.RoadFiniteProof.Aud.before_linear
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Aud.before_linear
#check @LogicUnity.CrossRepo.RoadFiniteProof.Aud.wo_of_tree_wqo_free
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Aud.wo_of_tree_wqo_free
#check @LogicUnity.CrossRepo.RoadFiniteProof.Aud.break_of_tree_pair
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Aud.break_of_tree_pair
#check @LogicUnity.CrossRepo.WeakBase.no_descent
#print axioms LogicUnity.CrossRepo.WeakBase.no_descent
