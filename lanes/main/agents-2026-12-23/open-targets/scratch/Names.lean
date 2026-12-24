import LogicUnity.CrossRepo.RoadRankBDecide
import LogicUnity.CrossRepo.GeminiRankWidthW
import LogicUnity.CrossRepo.GeminiRankWidthThreshold
import LogicUnity.CrossRepo.GeminiRankWidthFiveCompression
import LogicUnity.CrossRepo.RoadRankADiagonal
import LogicUnity.CrossRepo.GeminiWitnessForwardContest
import LogicUnity.CrossRepo.GeminiWitnessForwardBand
import LogicUnity.CrossRepo.RealizeCompletionReverseProof
import LogicUnity.CrossRepo.DotWitnessReverseLeast
import LogicUnity.CrossRepo.GeminiClosureIPosStages
import LogicUnity.CrossRepo.RoadCrossRootMainOpen
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootEpsZetaNames
import LogicUnity.CrossRepo.GeminiCrossRootNamesBridge
import LogicUnity.CrossRepo.GeminiCrossRootCompareGap
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed
import LogicUnity.CrossRepo.RoadMixedLeastSix
import LogicUnity.CrossRepo.RoadRecoverOne
import LogicUnity.CrossRepo.RoadRecoverApply
import LogicUnity.CrossRepo.RoadRecoverRank
import LogicUnity.CrossRepo.GeminiMeasBothOmega
import LogicUnity.CrossRepo.GeminiTrackALimitExact2
import LogicUnity.CrossRepo.RoadCrossRootMainTrackStatement
import LogicUnity.CrossRepo.RoadCrossRootMainPlainAleProof
import LogicUnity.CrossRepo.RoadCrossRootMainPlainClaProof
import LogicUnity.CrossRepo.RoadRecoverApplyFactors
import LogicUnity.CrossRepo.GeminiTrackALimitExact
import LogicUnity.CrossRepo.GeminiCrossRootFourRanked
import LogicUnity.CrossRepo.RoadMixedPage
import LogicUnity.CrossRepo.ClosureEStraddle
import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysProg
/-! Scratch of `open-targets`: finds the full names of everything cited on the page, and compares sentences with the definitions. -/
open Lean Elab Command
/-- For each short name: all declarations of the project that end in it. -/
elab "#where " ids:ident* : command => do
  let env ← getEnv
  let want := ids.toList.map (·.getId)
  let mut out : Std.HashMap Name (List Name) := {}
  for (n,c) in env.constants.toList do
    if n.isInternal then continue
    for w in want do
      if w.isSuffixOf n && (`LogicUnity).isPrefixOf n then
        let _ := c
        out := out.insert w (n :: out.getD w [])
  for w in want do logInfo m!"{w}: {out.getD w []}"
#where RoadRankB.Reaches reaches_iff_stableSup_le_allNarrowSup not_reaches_le_four stableSup allRankSup narrowSup calibrated_not_reaches all_room
#where DyadicTests.Universal Range.four Range.no_fork all_layouts failure_from window_four_iff window_at_firstFork_iff reverse_false target_least_projects_least
#where stageOneI leastCoreI Covers CoreI signed_gap_exact stageOneI_posStage_classification InteriorObstruction LastObstruction
#where Open.MainQuestion NamesC NamesA names_named names_ordK compare_ranks names_tabW namesC_of_zetaOm_gap namesC_iff_comparesOn namesA_iff_comparesOn mainQuestion_iff_comparesOn not_compareC not_compareA AllRanked RestDecided FourExact sevenT_spec
#where MixedLeast mixedLeast_iff stem_least mixed_fifth shortest_iff gain_six gain_floor floor_not_admitted four_far Counter.no_least
#where Observes ObservesNamed named_invariant app_observes_iff one_invariant separation cross_rank reduced_observes
#where compile_iff_nat compile_iff_ord occurs_iff Limit.Exact four_same_iff counterexample_lower_bound exact_iff_primitive_care two_kappas limit_compare_theta
#where short_prefix_rank_le_one coreBound_lt_narrowSup_five AstraA2.Stable AppDyadicCritical.Leveled Admitted ordK_ranks counter_not_mixed next_rows ThirdJoint ThirdAll CompareC CompareA OrdK OrdC OrdA NamedC tabS tabW
#where iterCore coreLimit stageOne_eq_coreLimit_iff_straddle four_unique three_same RealizeQiUniversality.root
