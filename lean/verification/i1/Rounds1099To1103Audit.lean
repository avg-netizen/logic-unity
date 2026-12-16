import LogicUnity.CrossRepo.O15Gain2Ceiling
import LogicUnity.CrossRepo.O4Gain2PinN
import LogicUnity.CrossRepo.O5Gain2Level2
import LogicUnity.CrossRepo.O5Gain2Spine
import LogicUnity.CrossRepo.O5Gain2NextEps
import LogicUnity.CrossRepo.O6Gain2Spine
import LogicUnity.CrossRepo.RnBeyondCoreShiftWall
import LogicUnity.CrossRepo.RnSmallVeblenOrdinal
import LogicUnity.CrossRepo.RnCarlsonWilkenTracking
import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.TransfiniteVeblenCodeOrder
import LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder

/-! Combined axiom audit for A-R1099 (O1-O15 Gain 2) and A-R1100-1103 (reconciled Gemini batch). -/

-- A-R1099 (O1-O15 Gain 2)
#print axioms LogicUnity.CrossRepo.O5Gain2Level2.sup_Λ_lt_N
#print axioms LogicUnity.CrossRepo.O7Gain2.placement
#print axioms LogicUnity.CrossRepo.O7Gain2.liftBill_sup
#print axioms LogicUnity.CrossRepo.O7Gain2.stack_barrier
#print axioms LogicUnity.CrossRepo.O8Gain2.pointBarrier
#print axioms LogicUnity.CrossRepo.O8Gain2.liveBarrier
#print axioms LogicUnity.CrossRepo.O8Gain2.blockClean
#print axioms LogicUnity.CrossRepo.O8Gain2.feedRank
#print axioms LogicUnity.CrossRepo.O9Gain2.Tree.rank
#print axioms LogicUnity.CrossRepo.O9Gain2.complete
#print axioms LogicUnity.CrossRepo.O9Gain2.W.replay
#print axioms LogicUnity.CrossRepo.O10Gain2.feedEq
#print axioms LogicUnity.CrossRepo.O10Gain2.parentEq
#print axioms LogicUnity.CrossRepo.O11Gain2.parent
#print axioms LogicUnity.CrossRepo.O11Gain2.calibration
#print axioms LogicUnity.CrossRepo.O12Gain2.first
#print axioms LogicUnity.CrossRepo.O12Gain2.firstChild
#print axioms LogicUnity.CrossRepo.O12Gain2.zeroExact
#print axioms LogicUnity.CrossRepo.O13Gain2.psiSpec
#print axioms LogicUnity.CrossRepo.O13Gain2.rootEq
#print axioms LogicUnity.CrossRepo.O13Gain2.sandwich
#print axioms LogicUnity.CrossRepo.O14Gain2.howard
#print axioms LogicUnity.CrossRepo.O14Gain2.phiExact
#print axioms LogicUnity.CrossRepo.O14Gain2.seqExact
#print axioms LogicUnity.CrossRepo.O14Gain2.secondExact
#print axioms LogicUnity.CrossRepo.O14Gain2.rootExact
#print axioms LogicUnity.CrossRepo.O15Gain2.collapseOmega
#print axioms LogicUnity.CrossRepo.O15Gain2.gainStrict
#print axioms LogicUnity.CrossRepo.O15Gain2.blockExact
#print axioms LogicUnity.CrossRepo.O15Gain2.saturates
#print axioms LogicUnity.CrossRepo.O15Gain2.noPrice

-- A-R1100 (RnBeyondCoreShiftWall)
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw_not_rowTwo_above_Mw
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw_targets_iff
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.W0_shiftWall
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw1_add_coreBound_lt_third_source
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.agreement_through_succ_Lw1_add_coreBound

-- A-R1101 (RnSmallVeblenOrdinal)
#print axioms LogicUnity.CrossRepo.RnSmallVeblenOrdinal.svoStep_le_valueIndex_chain
#print axioms LogicUnity.CrossRepo.RnSmallVeblenOrdinal.smallVeblenOrdinal_le_canonicalAnswer
#print axioms LogicUnity.CrossRepo.RnSmallVeblenOrdinal.smallVeblenOrdinal_le_unmarkedOrderType

-- A-R1102 (RnCarlsonWilkenTracking + RnKappaRecursion)
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.not_rowTwo_of_min1
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.pureR2_rowOne_succ_iff
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.hardWall_isLimit_iff_isolated_rowTwo_pred
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.existsUnique_maxRowTwoChain
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_spec
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.lhVal_add
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_add
#print axioms LogicUnity.CrossRepo.RnKappaRecursion.isKappaIndex_coreBound

-- A-R1103 (TransfiniteVeblenCodeOrder + EffectiveSelfIndexedEpsilonOrder)
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeOrder.less_linear
#print axioms LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder.less_linear
#print axioms LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder.plus_assoc
#print axioms LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder.less_eps_iff_nextEpsilonIndex
