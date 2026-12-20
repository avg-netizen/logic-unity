import LogicUnity.CrossRepo.DotWilkenLimitDiagonalExact
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenLimitDiagonalAgreement
open DotWilkenLimitDiagonalExact DotWilkenLimitDiagonalRepaired
open DotWilkenLimitDiagonalDetector DotWilkenLimitDiagonalReflect
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeNativeCellFold (bar_bounds)
open DotWilkenLimitDiagonal DotWilkenLimitDiagonalRaw
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open DotAnswerCoreWall (on_grid native_kappa_gt_one)

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonTowerEnvelope DotWilkenBridgeBarAssembly
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeLimitStrictNative
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgePostDiagonalTransfinite
noncomputable section
set_option maxHeartbeats 12000000


open WilkenBridgePostDiagonalTransfiniteWalls
open RnKappaIndex (laws)
theorem limit_agreement {R : Rows} (hR : presents (·≤2) false R) :
    Agreement R limitVertex := by
  obtain ⟨M,L⟩ := limit_native_exact hR
  have G := grid_of_cap hR limitVertex_lt limitVertex_eps (M.trans limitVertex_mu.symm)
  rw [wall_iff_grid G,ExactWall,L,limitPeak,limit_repaired_wall]
  have Eq : muBase 1 limitVertex=limitQ limitVertex :=
    limitVertex_mu.trans (limit_edge_pow limitVertex_eps).symm
  rw [←Eq,←G.2.2 _ G.2.1.ge]

theorem limit_complete {R : Rows} (hR : presents (·≤2) false R) :
    let a := limitVertex
    IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ b^(ω+ω)≤muVal R b} a ∧
      muVal R a=a^(ω+ω) ∧ lhVal a=limitPeak R a ∧ Agreement R a :=
  ⟨limit_first hR,(limit_native_exact hR).1,(limit_native_exact hR).2,limit_agreement hR⟩

#print axioms limit_agreement
#print axioms limit_complete
end
end LogicUnity.CrossRepo.DotWilkenLimitDiagonalAgreement
