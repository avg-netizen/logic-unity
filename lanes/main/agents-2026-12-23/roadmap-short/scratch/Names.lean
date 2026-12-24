import Extra
import LogicUnity.CrossRepo.RoadCrossRootMainBenchClaxDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosSub
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContTab
import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchExpDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchFinDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchLabDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMfrFront
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpLevel
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpOld
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpSub
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOrder
import LogicUnity.CrossRepo.RoadCrossRootMainBenchPclDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchPrdConst
import LogicUnity.CrossRepo.RoadCrossRootMainBenchPrdDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchStrTab
import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndPlain
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdCard
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdHold
import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisCtb
import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemFail
import LogicUnity.CrossRepo.RoadCrossRootMainCoitGapPlain
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowBoth
import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyPlainProof
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSamUnif
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepIter
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTruExample
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTruSet
import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothBench
import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothFill
import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothPat
import LogicUnity.CrossRepo.RoadCrossRootMainMeasCalcMove
import LogicUnity.CrossRepo.RoadCrossRootMainMeasClosDef
import LogicUnity.CrossRepo.RoadCrossRootMainMeasClosPat
import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinName
import LogicUnity.CrossRepo.RoadCrossRootMainMeasFrlMaps
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMemUndec
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovNat
import LogicUnity.CrossRepo.RoadCrossRootMainMeasOtName
import LogicUnity.CrossRepo.RoadCrossRootMainMeasOtProg
import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdEx
import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdFour
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumComp
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumName
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumOrder
import LogicUnity.CrossRepo.RoadCrossRootMainPlainAleProof
import LogicUnity.CrossRepo.RoadCrossRootMainPlainClaProof
import LogicUnity.CrossRepo.RoadCrossRootMainPlainIterProof
import LogicUnity.CrossRepo.RoadCrossRootMainPlainIterUnique
import LogicUnity.CrossRepo.RoadCrossRootMainPlainJJump
import LogicUnity.CrossRepo.RoadCrossRootMainPlainJLev
import LogicUnity.CrossRepo.RoadCrossRootMainPlainJMeas
import LogicUnity.CrossRepo.RoadCrossRootMainPlainJThm
import LogicUnity.CrossRepo.RoadCrossRootMainPlainLalProof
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
#check @LogicUnity.CrossRepo.PlainMeas.normal_up
#print axioms LogicUnity.CrossRepo.PlainMeas.normal_up
#check @LogicUnity.CrossRepo.PlainMeas.one_measure_plus
#print axioms LogicUnity.CrossRepo.PlainMeas.one_measure_plus
#check @LogicUnity.CrossRepo.PlainMeas.limit_condensation_same
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_condensation_same
#check @LogicUnity.CrossRepo.PlainMeas.limit_condensation_normal
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_condensation_normal
#check @LogicUnity.CrossRepo.PlainMeas.iterates_exist_all
#print axioms LogicUnity.CrossRepo.PlainMeas.iterates_exist_all
#check @LogicUnity.CrossRepo.PlainMeas.iterates_unique_all
#print axioms LogicUnity.CrossRepo.PlainMeas.iterates_unique_all
#check @LogicUnity.CrossRepo.PlainMeas.level_iterates_exist
#print axioms LogicUnity.CrossRepo.PlainMeas.level_iterates_exist
#check @LogicUnity.CrossRepo.PlainMeas.iterates_unique
#print axioms LogicUnity.CrossRepo.PlainMeas.iterates_unique
#check @LogicUnity.CrossRepo.PlainMeas.level_iterates_wf
#print axioms LogicUnity.CrossRepo.PlainMeas.level_iterates_wf
#check @LogicUnity.CrossRepo.PlainMeas.iterates_wf
#print axioms LogicUnity.CrossRepo.PlainMeas.iterates_wf
#check @LogicUnity.CrossRepo.PlainMeas.ultrapower_level
#print axioms LogicUnity.CrossRepo.PlainMeas.ultrapower_level
#check @LogicUnity.CrossRepo.PlainMeas.ultrapower_theta
#print axioms LogicUnity.CrossRepo.PlainMeas.ultrapower_theta
#check @LogicUnity.CrossRepo.PlainMeas.compare_theta
#print axioms LogicUnity.CrossRepo.PlainMeas.compare_theta
#check @LogicUnity.CrossRepo.PlainMeas.two_ordinals
#print axioms LogicUnity.CrossRepo.PlainMeas.two_ordinals
#check @LogicUnity.CrossRepo.PlainMeas.two_kappas
#print axioms LogicUnity.CrossRepo.PlainMeas.two_kappas
#check @LogicUnity.CrossRepo.MainCoitPart.Dir.Cld.Low.short_fails
#print axioms LogicUnity.CrossRepo.MainCoitPart.Dir.Cld.Low.short_fails
#check @LogicUnity.CrossRepo.PlainMeas.short_same_kappa
#print axioms LogicUnity.CrossRepo.PlainMeas.short_same_kappa
#check @LogicUnity.CrossRepo.PlainMeas.limit_iterates_exist
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_iterates_exist
#check @LogicUnity.CrossRepo.PlainMeas.limit_ultrapower_level
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_ultrapower_level
#check @LogicUnity.CrossRepo.PlainMeas.limit_ultrapower_theta
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_ultrapower_theta
#check @LogicUnity.CrossRepo.PlainMeas.limit_compare_theta
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_compare_theta
#check @LogicUnity.CrossRepo.PlainMeas.limit_agree_club
#print axioms LogicUnity.CrossRepo.PlainMeas.limit_agree_club
#check @LogicUnity.CrossRepo.MainCoitPart.map_sigma
#print axioms LogicUnity.CrossRepo.MainCoitPart.map_sigma
#check @LogicUnity.CrossRepo.PlainMeas.maps_elementary_card
#print axioms LogicUnity.CrossRepo.PlainMeas.maps_elementary_card
#check @LogicUnity.CrossRepo.MainCoitPart.inner_fails
#print axioms LogicUnity.CrossRepo.MainCoitPart.inner_fails
#check @LogicUnity.CrossRepo.MainCoitPart.reg_los
#print axioms LogicUnity.CrossRepo.MainCoitPart.reg_los
#check @LogicUnity.CrossRepo.MainCoitPart.Cert.exists_bad
#print axioms LogicUnity.CrossRepo.MainCoitPart.Cert.exists_bad
#check @LogicUnity.CrossRepo.MainCoitPart.Dis.levels_disagree_ae
#print axioms LogicUnity.CrossRepo.MainCoitPart.Dis.levels_disagree_ae
#check @LogicUnity.CrossRepo.MainCoitPart.Dis.levels_disagree_countable
#print axioms LogicUnity.CrossRepo.MainCoitPart.Dis.levels_disagree_countable
#check @LogicUnity.CrossRepo.PlainMeas.disagree_plus_l
#print axioms LogicUnity.CrossRepo.PlainMeas.disagree_plus_l
#check @LogicUnity.CrossRepo.PlainMeas.disagree_below
#print axioms LogicUnity.CrossRepo.PlainMeas.disagree_below
#check @LogicUnity.CrossRepo.PlainMeas.agree_exact
#print axioms LogicUnity.CrossRepo.PlainMeas.agree_exact
#check @LogicUnity.CrossRepo.PlainMeas.disagree_at_plus
#print axioms LogicUnity.CrossRepo.PlainMeas.disagree_at_plus
#check @LogicUnity.CrossRepo.PlainMeas.small_level
#print axioms LogicUnity.CrossRepo.PlainMeas.small_level
#check @LogicUnity.CrossRepo.PlainMeas.no_normal_countable
#print axioms LogicUnity.CrossRepo.PlainMeas.no_normal_countable
#check @LogicUnity.CrossRepo.PlainMeas.tails_countable
#print axioms LogicUnity.CrossRepo.PlainMeas.tails_countable
#check @LogicUnity.CrossRepo.MainCoitPart.Tru.small_level_exact
#print axioms LogicUnity.CrossRepo.MainCoitPart.Tru.small_level_exact
#check @LogicUnity.CrossRepo.MainCoitPart.Tru.truth_mem
#print axioms LogicUnity.CrossRepo.MainCoitPart.Tru.truth_mem
#check @LogicUnity.CrossRepo.MainCoitPart.Tru.truth_not
#print axioms LogicUnity.CrossRepo.MainCoitPart.Tru.truth_not
#check @LogicUnity.CrossRepo.MainCoitPart.Tru.countable_unique
#print axioms LogicUnity.CrossRepo.MainCoitPart.Tru.countable_unique
#check @LogicUnity.CrossRepo.MainCoitPart.Sam.no_unif_level
#print axioms LogicUnity.CrossRepo.MainCoitPart.Sam.no_unif_level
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
#check @LogicUnity.CrossRepo.MainBench.order_passes
#print axioms LogicUnity.CrossRepo.MainBench.order_passes
#check @LogicUnity.CrossRepo.MainBench.order_not_types
#print axioms LogicUnity.CrossRepo.MainBench.order_not_types
#check @LogicUnity.CrossRepo.MainBench.order_not_few
#print axioms LogicUnity.CrossRepo.MainBench.order_not_few
#check @LogicUnity.CrossRepo.MainBench.decomp_passes
#print axioms LogicUnity.CrossRepo.MainBench.decomp_passes
#check @LogicUnity.CrossRepo.MainBench.decomp_not_few
#print axioms LogicUnity.CrossRepo.MainBench.decomp_not_few
#check @LogicUnity.CrossRepo.MainBench.fin_passes
#print axioms LogicUnity.CrossRepo.MainBench.fin_passes
#check @LogicUnity.CrossRepo.MainBench.fin_lang
#print axioms LogicUnity.CrossRepo.MainBench.fin_lang
#check @LogicUnity.CrossRepo.MainBench.fin_not_types
#print axioms LogicUnity.CrossRepo.MainBench.fin_not_types
#check @LogicUnity.CrossRepo.MainBench.fin_few
#print axioms LogicUnity.CrossRepo.MainBench.fin_few
#check @LogicUnity.CrossRepo.MainBench.lab_not_least
#print axioms LogicUnity.CrossRepo.MainBench.lab_not_least
#check @LogicUnity.CrossRepo.MainBench.lab_types
#print axioms LogicUnity.CrossRepo.MainBench.lab_types
#check @LogicUnity.CrossRepo.MainBench.lab_few
#print axioms LogicUnity.CrossRepo.MainBench.lab_few
#check @LogicUnity.CrossRepo.MainBench.clos_passes
#print axioms LogicUnity.CrossRepo.MainBench.clos_passes
#check @LogicUnity.CrossRepo.MainBench.clos_types
#print axioms LogicUnity.CrossRepo.MainBench.clos_types
#check @LogicUnity.CrossRepo.MainBench.clos_not_types
#print axioms LogicUnity.CrossRepo.MainBench.clos_not_types
#check @LogicUnity.CrossRepo.MainBench.clos_few
#print axioms LogicUnity.CrossRepo.MainBench.clos_few
#check @LogicUnity.CrossRepo.MainBench.prd_passes
#print axioms LogicUnity.CrossRepo.MainBench.prd_passes
#check @LogicUnity.CrossRepo.MainBench.prd_lang
#print axioms LogicUnity.CrossRepo.MainBench.prd_lang
#check @LogicUnity.CrossRepo.MainBench.prd_few
#print axioms LogicUnity.CrossRepo.MainBench.prd_few
#check @LogicUnity.CrossRepo.MainMeasBoth.closedMovers_passes
#print axioms LogicUnity.CrossRepo.MainMeasBoth.closedMovers_passes
#check @LogicUnity.CrossRepo.MainBench.closedMovers_not_types
#print axioms LogicUnity.CrossRepo.MainBench.closedMovers_not_types
#check @LogicUnity.CrossRepo.MainBenchMrp.closedMovers_few
#print axioms LogicUnity.CrossRepo.MainBenchMrp.closedMovers_few
#check @LogicUnity.CrossRepo.MainBenchMrp.mrp_passes
#print axioms LogicUnity.CrossRepo.MainBenchMrp.mrp_passes
#check @LogicUnity.CrossRepo.MainBenchMrp.mrp_not_types
#print axioms LogicUnity.CrossRepo.MainBenchMrp.mrp_not_types
#check @LogicUnity.CrossRepo.MainBenchMrp.mrp_few
#print axioms LogicUnity.CrossRepo.MainBenchMrp.mrp_few
#check @LogicUnity.CrossRepo.MainBench.typ_no_least
#print axioms LogicUnity.CrossRepo.MainBench.typ_no_least
#check @LogicUnity.CrossRepo.MainBench.line_rat
#print axioms LogicUnity.CrossRepo.MainBench.line_rat
#check @LogicUnity.CrossRepo.MainBench.lab_front
#print axioms LogicUnity.CrossRepo.MainBench.lab_front
#check @LogicUnity.CrossRepo.MainMeasClos.Cl
#print axioms LogicUnity.CrossRepo.MainMeasClos.Cl
#check @LogicUnity.CrossRepo.MainMeasClos.in_hull
#print axioms LogicUnity.CrossRepo.MainMeasClos.in_hull
#check @LogicUnity.CrossRepo.MainBench.clos_rep
#print axioms LogicUnity.CrossRepo.MainBench.clos_rep
#check @LogicUnity.CrossRepo.MainBench.ax_iff
#print axioms LogicUnity.CrossRepo.MainBench.ax_iff
#check @LogicUnity.CrossRepo.MainBench.ax_rep
#print axioms LogicUnity.CrossRepo.MainBench.ax_rep
#check @LogicUnity.CrossRepo.MainBench.axl_occurs_iff
#print axioms LogicUnity.CrossRepo.MainBench.axl_occurs_iff
#check @LogicUnity.CrossRepo.MainBench.clos_sub
#print axioms LogicUnity.CrossRepo.MainBench.clos_sub
#check @LogicUnity.CrossRepo.MainBench.clos_names
#print axioms LogicUnity.CrossRepo.MainBench.clos_names
#check @LogicUnity.CrossRepo.MainBench.clos_const
#print axioms LogicUnity.CrossRepo.MainBench.clos_const
#check @LogicUnity.CrossRepo.MainMeasFin.times_named
#print axioms LogicUnity.CrossRepo.MainMeasFin.times_named
#check @LogicUnity.CrossRepo.MainMeasFin.times_point
#print axioms LogicUnity.CrossRepo.MainMeasFin.times_point
#check @LogicUnity.CrossRepo.MainMeasPrd.four_iff
#print axioms LogicUnity.CrossRepo.MainMeasPrd.four_iff
#check @LogicUnity.CrossRepo.MainBench.prd_need
#print axioms LogicUnity.CrossRepo.MainBench.prd_need
#check @LogicUnity.CrossRepo.MainMeasPrd.omega_needed
#print axioms LogicUnity.CrossRepo.MainMeasPrd.omega_needed
#check @LogicUnity.CrossRepo.MainBench.pcl_rep
#print axioms LogicUnity.CrossRepo.MainBench.pcl_rep
#check @LogicUnity.CrossRepo.MainBench.pcl_passes
#print axioms LogicUnity.CrossRepo.MainBench.pcl_passes
#check @LogicUnity.CrossRepo.MainMeasFrl.move_iff
#print axioms LogicUnity.CrossRepo.MainMeasFrl.move_iff
#check @LogicUnity.CrossRepo.MainMeasOt.Nor.iter
#print axioms LogicUnity.CrossRepo.MainMeasOt.Nor.iter
#check @LogicUnity.CrossRepo.MainMeasOt.wf_iff
#print axioms LogicUnity.CrossRepo.MainMeasOt.wf_iff
#check @LogicUnity.CrossRepo.MainMeasOt.type_nor
#print axioms LogicUnity.CrossRepo.MainMeasOt.type_nor
#check @LogicUnity.CrossRepo.MainMeasOt.down
#print axioms LogicUnity.CrossRepo.MainMeasOt.down
#check @LogicUnity.CrossRepo.MainMeasOt.up
#print axioms LogicUnity.CrossRepo.MainMeasOt.up
#check @LogicUnity.CrossRepo.WeakBase.wo_iff
#print axioms LogicUnity.CrossRepo.WeakBase.wo_iff
#check @LogicUnity.CrossRepo.MainMeasCalc.not_along_nat
#print axioms LogicUnity.CrossRepo.MainMeasCalc.not_along_nat
#check @LogicUnity.CrossRepo.MainMeasMov.one_mover
#print axioms LogicUnity.CrossRepo.MainMeasMov.one_mover
#check @LogicUnity.CrossRepo.MainMeasBoth.fill
#print axioms LogicUnity.CrossRepo.MainMeasBoth.fill
#check @Audit33.least_om
#print axioms Audit33.least_om
#check @LogicUnity.CrossRepo.MainMeasBoth.follows_iff
#print axioms LogicUnity.CrossRepo.MainMeasBoth.follows_iff
#check @LogicUnity.CrossRepo.MainMfr.movers_uniform
#print axioms LogicUnity.CrossRepo.MainMfr.movers_uniform
#check @LogicUnity.CrossRepo.MainBenchMrp.mrp_rep
#print axioms LogicUnity.CrossRepo.MainBenchMrp.mrp_rep
#check @LogicUnity.CrossRepo.MainBenchMrp.moves_pattern
#print axioms LogicUnity.CrossRepo.MainBenchMrp.moves_pattern
#check @LogicUnity.CrossRepo.MainCoitPart.undecidable
#print axioms LogicUnity.CrossRepo.MainCoitPart.undecidable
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
#check @LogicUnity.CrossRepo.MainBench.every_order
#print axioms LogicUnity.CrossRepo.MainBench.every_order
#check @LogicUnity.CrossRepo.MainBench.good_order
#print axioms LogicUnity.CrossRepo.MainBench.good_order
#check @LogicUnity.CrossRepo.WeakBase.ca_iff_clos
#print axioms LogicUnity.CrossRepo.WeakBase.ca_iff_clos
#check @LogicUnity.CrossRepo.WeakBase.min_iff
#print axioms LogicUnity.CrossRepo.WeakBase.min_iff
#check @LogicUnity.CrossRepo.MainMeasBoth.gen_least
#print axioms LogicUnity.CrossRepo.MainMeasBoth.gen_least
#check @LogicUnity.CrossRepo.PlainMeas.short_to_measure
#print axioms LogicUnity.CrossRepo.PlainMeas.short_to_measure
#check @LogicUnity.CrossRepo.PlainMeas.levels_agree
#print axioms LogicUnity.CrossRepo.PlainMeas.levels_agree
#check @LogicUnity.CrossRepo.PlainMeas.one_measure_J
#print axioms LogicUnity.CrossRepo.PlainMeas.one_measure_J
#check @LogicUnity.CrossRepo.PlainMeas.condensation_J
#print axioms LogicUnity.CrossRepo.PlainMeas.condensation_J
#check @LogicUnity.CrossRepo.PlainMeas.levels_differ
#print axioms LogicUnity.CrossRepo.PlainMeas.levels_differ
