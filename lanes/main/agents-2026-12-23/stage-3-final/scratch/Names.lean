import Extra
import LogicUnity.CrossRepo.RoadCrossRootMainBenchBysIts
import LogicUnity.CrossRepo.RoadCrossRootMainBenchBysMap
import LogicUnity.CrossRepo.RoadCrossRootMainBenchBysSee
import LogicUnity.CrossRepo.RoadCrossRootMainBenchClaxDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosSub
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchCttTrick
import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchElfCst
import LogicUnity.CrossRepo.RoadCrossRootMainBenchElfIter
import LogicUnity.CrossRepo.RoadCrossRootMainBenchElfLift
import LogicUnity.CrossRepo.RoadCrossRootMainBenchEnxCeil
import LogicUnity.CrossRepo.RoadCrossRootMainBenchEnxLevel
import LogicUnity.CrossRepo.RoadCrossRootMainBenchLabDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMfrFront
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpMap
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMove
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpLevel
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpSub
import LogicUnity.CrossRepo.RoadCrossRootMainBenchNmvIff
import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpAdd
import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpExt
import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpGen
import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpMul
import LogicUnity.CrossRepo.RoadCrossRootMainBenchPclDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchRpcAbs
import LogicUnity.CrossRepo.RoadCrossRootMainBenchUipDir
import LogicUnity.CrossRepo.RoadCrossRootMainBenchUipLev
import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleSeed
import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndPlain
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdCard
import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemFail
import LogicUnity.CrossRepo.RoadCrossRootMainCoitGapPlain
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowBoth
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTruExample
import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothBench
import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothPat
import LogicUnity.CrossRepo.RoadCrossRootMainMeasClosDef
import LogicUnity.CrossRepo.RoadCrossRootMainMeasClosPat
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMemUndec
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovNat
import LogicUnity.CrossRepo.RoadCrossRootMainMeasOtName
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumComp
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumName
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumOrder
import LogicUnity.CrossRepo.RoadCrossRootMainPlainAleProof
import LogicUnity.CrossRepo.RoadCrossRootMainPlainClaProof
import LogicUnity.CrossRepo.RoadCrossRootMainPlainJMeas
import LogicUnity.CrossRepo.RoadCrossRootMainPlainLalProof
import LogicUnity.CrossRepo.RoadCrossRootMainPlainLong
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMeasBase
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMeasProof
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMoreProof
import LogicUnity.CrossRepo.RoadWeakBaseClosMain
import LogicUnity.CrossRepo.RoadWeakBaseCltCmp
import LogicUnity.CrossRepo.RoadWeakBaseCltMin
import LogicUnity.CrossRepo.RoadWeakBaseCltOcc
import LogicUnity.CrossRepo.RoadWeakBaseCltOrd
import LogicUnity.CrossRepo.RoadWeakBaseCltRec

/-! Written by `names.py`: type and axioms of the names in brackets in `lanes/main/stage-3/EXPOSITION.md`, in the order of the page. -/

#check @LogicUnity.CrossRepo.PlainMeas.all_levels
#print axioms LogicUnity.CrossRepo.PlainMeas.all_levels
#check @LogicUnity.CrossRepo.PlainMeas.measurable_iff
#print axioms LogicUnity.CrossRepo.PlainMeas.measurable_iff
#check @LogicUnity.CrossRepo.PlainMeas.one_measure_plus
#print axioms LogicUnity.CrossRepo.PlainMeas.one_measure_plus
#check @LogicUnity.CrossRepo.PlainMeas.limit_condensation_normal
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_condensation_normal
#check @LogicUnity.CrossRepo.PlainMeas.limit_iterates_exist
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_iterates_exist
#check @LogicUnity.CrossRepo.PlainMeas.iterates_unique
#print axioms LogicUnity.CrossRepo.PlainMeas.iterates_unique
#check @LogicUnity.CrossRepo.PlainMeas.limit_iterates_wf
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_iterates_wf
#check @LogicUnity.CrossRepo.PlainMeas.wf_long
#print axioms LogicUnity.CrossRepo.PlainMeas.wf_long
#check @LogicUnity.CrossRepo.PlainMeas.limit_ultrapower_level
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_ultrapower_level
#check @LogicUnity.CrossRepo.PlainMeas.limit_ultrapower_theta
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_ultrapower_theta
#check @LogicUnity.CrossRepo.PlainMeas.limit_compare_theta
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_compare_theta
#check @LogicUnity.CrossRepo.PlainMeas.limit_agree_club
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_agree_club
#check @LogicUnity.CrossRepo.PlainMeas.two_kappas
#print axioms LogicUnity.CrossRepo.PlainMeas.two_kappas
#check @LogicUnity.CrossRepo.MainCoitPart.Dir.Cld.Low.short_fails
#print axioms LogicUnity.CrossRepo.MainCoitPart.Dir.Cld.Low.short_fails
#check @LogicUnity.CrossRepo.PlainMeas.short_same_kappa
#print axioms LogicUnity.CrossRepo.PlainMeas.short_same_kappa
#check @LogicUnity.CrossRepo.MainCoitPart.Dir.Ale.map_sigma
#print axioms LogicUnity.CrossRepo.MainCoitPart.Dir.Ale.map_sigma
#check @LogicUnity.CrossRepo.PlainMeas.maps_elementary_card
#print axioms LogicUnity.CrossRepo.PlainMeas.maps_elementary_card
#check @LogicUnity.CrossRepo.MainCoitPart.Cert.exists_bad
#print axioms LogicUnity.CrossRepo.MainCoitPart.Cert.exists_bad
#check @LogicUnity.CrossRepo.MainCoitPart.inner_fails
#print axioms LogicUnity.CrossRepo.MainCoitPart.inner_fails
#check @LogicUnity.CrossRepo.PlainMeas.disagree_below
#print axioms LogicUnity.CrossRepo.PlainMeas.disagree_below
#check @LogicUnity.CrossRepo.PlainMeas.disagree_at_plus
#print axioms LogicUnity.CrossRepo.PlainMeas.disagree_at_plus
#check @LogicUnity.CrossRepo.PlainMeas.agree_exact
#print axioms LogicUnity.CrossRepo.PlainMeas.agree_exact
#check @LogicUnity.CrossRepo.PlainMeas.small_level
#print axioms LogicUnity.CrossRepo.PlainMeas.small_level
#check @LogicUnity.CrossRepo.MainCoitPart.Tru.small_level_exact
#print axioms LogicUnity.CrossRepo.MainCoitPart.Tru.small_level_exact
#check @LogicUnity.CrossRepo.MainCoitPart.Tru.countable_unique
#print axioms LogicUnity.CrossRepo.MainCoitPart.Tru.countable_unique
#check @LogicUnity.CrossRepo.MainMeasSum.sumDecided
#print axioms LogicUnity.CrossRepo.MainMeasSum.sumDecided
#check @LogicUnity.CrossRepo.MainMeasSum.all_named
#print axioms LogicUnity.CrossRepo.MainMeasSum.all_named
#check @LogicUnity.CrossRepo.MainMeasSum.cmp_iff
#print axioms LogicUnity.CrossRepo.MainMeasSum.cmp_iff
#check @LogicUnity.CrossRepo.MainBench.Level.Passes
#print axioms LogicUnity.CrossRepo.MainBench.Level.Passes
#check @LogicUnity.CrossRepo.MainBench.Level.Types
#print axioms LogicUnity.CrossRepo.MainBench.Level.Types
#check @LogicUnity.CrossRepo.MainBench.Level.Few
#print axioms LogicUnity.CrossRepo.MainBench.Level.Few
#check @LogicUnity.CrossRepo.MainBench.typ_no_least
#print axioms LogicUnity.CrossRepo.MainBench.typ_no_least
#check @LogicUnity.CrossRepo.MainBench.lab_not_least
#print axioms LogicUnity.CrossRepo.MainBench.lab_not_least
#check @LogicUnity.CrossRepo.MainBench.lab_front
#print axioms LogicUnity.CrossRepo.MainBench.lab_front
#check @LogicUnity.CrossRepo.MainMeasClos.Cl
#print axioms LogicUnity.CrossRepo.MainMeasClos.Cl
#check @LogicUnity.CrossRepo.MainMeasClos.in_hull
#print axioms LogicUnity.CrossRepo.MainMeasClos.in_hull
#check @LogicUnity.CrossRepo.MainBench.clos_passes
#print axioms LogicUnity.CrossRepo.MainBench.clos_passes
#check @LogicUnity.CrossRepo.MainBench.clos_few
#print axioms LogicUnity.CrossRepo.MainBench.clos_few
#check @LogicUnity.CrossRepo.MainBench.clos_rep
#print axioms LogicUnity.CrossRepo.MainBench.clos_rep
#check @LogicUnity.CrossRepo.MainBench.ax_iff
#print axioms LogicUnity.CrossRepo.MainBench.ax_iff
#check @LogicUnity.CrossRepo.MainBench.axl_occurs_iff
#print axioms LogicUnity.CrossRepo.MainBench.axl_occurs_iff
#check @LogicUnity.CrossRepo.MainBench.clos_names
#print axioms LogicUnity.CrossRepo.MainBench.clos_names
#check @LogicUnity.CrossRepo.MainBench.clos_const
#print axioms LogicUnity.CrossRepo.MainBench.clos_const
#check @LogicUnity.CrossRepo.MainBench.pcl_rep
#print axioms LogicUnity.CrossRepo.MainBench.pcl_rep
#check @LogicUnity.CrossRepo.MainBench.pcl_passes
#print axioms LogicUnity.CrossRepo.MainBench.pcl_passes
#check @LogicUnity.CrossRepo.MainCoitPart.undecidable
#print axioms LogicUnity.CrossRepo.MainCoitPart.undecidable
#check @LogicUnity.CrossRepo.MainMeasOt.type_nor
#print axioms LogicUnity.CrossRepo.MainMeasOt.type_nor
#check @LogicUnity.CrossRepo.WeakBase.rep_names
#print axioms LogicUnity.CrossRepo.WeakBase.rep_names
#check @LogicUnity.CrossRepo.WeakBase.occ_names
#print axioms LogicUnity.CrossRepo.WeakBase.occ_names
#check @LogicUnity.CrossRepo.WeakBase.leaD_ex
#print axioms LogicUnity.CrossRepo.WeakBase.leaD_ex
#check @LogicUnity.CrossRepo.WeakBase.cmp_names
#print axioms LogicUnity.CrossRepo.WeakBase.cmp_names
#check @LogicUnity.CrossRepo.WeakBase.agree_names
#print axioms LogicUnity.CrossRepo.WeakBase.agree_names
#check @LogicUnity.CrossRepo.WeakBase.rec_names
#print axioms LogicUnity.CrossRepo.WeakBase.rec_names
#check @LogicUnity.CrossRepo.WeakBase.wo_iff
#print axioms LogicUnity.CrossRepo.WeakBase.wo_iff
#check @LogicUnity.CrossRepo.WeakBase.ca_iff_clos
#print axioms LogicUnity.CrossRepo.WeakBase.ca_iff_clos
#check @LogicUnity.CrossRepo.WeakBase.min_iff
#print axioms LogicUnity.CrossRepo.WeakBase.min_iff
#check @LogicUnity.CrossRepo.MainMeasMov.one_mover
#print axioms LogicUnity.CrossRepo.MainMeasMov.one_mover
#check @LogicUnity.CrossRepo.MainBench.oneMover_not_passes
#print axioms LogicUnity.CrossRepo.MainBench.oneMover_not_passes
#check @LogicUnity.CrossRepo.MainMfr.movers_uniform
#print axioms LogicUnity.CrossRepo.MainMfr.movers_uniform
#check @LogicUnity.CrossRepo.MainMeasBoth.closedMovers_passes
#print axioms LogicUnity.CrossRepo.MainMeasBoth.closedMovers_passes
#check @Audit33.least_om
#print axioms Audit33.least_om
#check @LogicUnity.CrossRepo.MainBenchMrp.mrp_passes
#print axioms LogicUnity.CrossRepo.MainBenchMrp.mrp_passes
#check @LogicUnity.CrossRepo.MainBenchMrp.mrp_rep
#print axioms LogicUnity.CrossRepo.MainBenchMrp.mrp_rep
#check @LogicUnity.CrossRepo.MainBenchMrp.weak_orders
#print axioms LogicUnity.CrossRepo.MainBenchMrp.weak_orders
#check @LogicUnity.CrossRepo.MainBenchMrp.mmp_passes
#print axioms LogicUnity.CrossRepo.MainBenchMrp.mmp_passes
#check @LogicUnity.CrossRepo.MainBenchMrp.mmp_rep
#print axioms LogicUnity.CrossRepo.MainBenchMrp.mmp_rep
#check @LogicUnity.CrossRepo.MainBenchMrp.mmp_expand
#print axioms LogicUnity.CrossRepo.MainBenchMrp.mmp_expand
#check @LogicUnity.CrossRepo.MainBenchMrp.nmv_passes_iff
#print axioms LogicUnity.CrossRepo.MainBenchMrp.nmv_passes_iff
#check @LogicUnity.CrossRepo.MainBenchMrp.add_passes
#print axioms LogicUnity.CrossRepo.MainBenchMrp.add_passes
#check @LogicUnity.CrossRepo.MainBenchMrp.mul_passes
#print axioms LogicUnity.CrossRepo.MainBenchMrp.mul_passes
#check @LogicUnity.CrossRepo.MainBenchMrp.closed_rep
#print axioms LogicUnity.CrossRepo.MainBenchMrp.closed_rep
#check @LogicUnity.CrossRepo.MainBenchMrp.mul_news
#print axioms LogicUnity.CrossRepo.MainBenchMrp.mul_news
#check @LogicUnity.CrossRepo.MainBenchEnx.enx_passes
#print axioms LogicUnity.CrossRepo.MainBenchEnx.enx_passes
#check @LogicUnity.CrossRepo.MainBenchEnx.enx_rep
#print axioms LogicUnity.CrossRepo.MainBenchEnx.enx_rep
#check @LogicUnity.CrossRepo.MainBenchMrp.abs_iff
#print axioms LogicUnity.CrossRepo.MainBenchMrp.abs_iff
#check @LogicUnity.CrossRepo.MainBenchElf.lift
#print axioms LogicUnity.CrossRepo.MainBenchElf.lift
#check @LogicUnity.CrossRepo.MainBenchElf.tower_names
#print axioms LogicUnity.CrossRepo.MainBenchElf.tower_names
#check @LogicUnity.CrossRepo.MainBenchElf.tower_all
#print axioms LogicUnity.CrossRepo.MainBenchElf.tower_all
#check @LogicUnity.CrossRepo.MainBenchElf.any_ceiling
#print axioms LogicUnity.CrossRepo.MainBenchElf.any_ceiling
#check @LogicUnity.CrossRepo.MainBenchBys.points_only
#print axioms LogicUnity.CrossRepo.MainBenchBys.points_only
#check @LogicUnity.CrossRepo.MainBenchBys.same_truth
#print axioms LogicUnity.CrossRepo.MainBenchBys.same_truth
#check @LogicUnity.CrossRepo.MainBenchBys.param_iff
#print axioms LogicUnity.CrossRepo.MainBenchBys.param_iff
#check @LogicUnity.CrossRepo.MainBenchBys.rf_core
#print axioms LogicUnity.CrossRepo.MainBenchBys.rf_core
#check @LogicUnity.CrossRepo.MainBenchCtt.blk_passes
#print axioms LogicUnity.CrossRepo.MainBenchCtt.blk_passes
#check @LogicUnity.CrossRepo.MainBenchCtt.blk_types
#print axioms LogicUnity.CrossRepo.MainBenchCtt.blk_types
#check @LogicUnity.CrossRepo.MainBenchCtt.blk_few
#print axioms LogicUnity.CrossRepo.MainBenchCtt.blk_few
#check @LogicUnity.CrossRepo.MainBenchUip.ramsey_ord
#print axioms LogicUnity.CrossRepo.MainBenchUip.ramsey_ord
#check @LogicUnity.CrossRepo.MainBenchUip.ramsey_nor
#print axioms LogicUnity.CrossRepo.MainBenchUip.ramsey_nor
#check @LogicUnity.CrossRepo.PlainMeas.short_to_measure
#print axioms LogicUnity.CrossRepo.PlainMeas.short_to_measure
#check @LogicUnity.CrossRepo.MainMeasBoth.gen_least
#print axioms LogicUnity.CrossRepo.MainMeasBoth.gen_least
