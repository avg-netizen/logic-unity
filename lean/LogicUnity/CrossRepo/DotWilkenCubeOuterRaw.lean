import LogicUnity.CrossRepo.DotWilkenCubeInnerOuterCut
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCubeOuterRaw
open DotWilkenLimitDiagonalRaw
open DotWilkenLimitDiagonal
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
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open RnCarlson2016Part1Sec2
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)

open DotWilkenMovingCoefficientRaw (wall_index_base_tail raw_length_append raw_root_with_length)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (raw_ack_aligned)

def outerExp (a c : O) : O := ackExp a+a*c
def outerGrid (a c : O) : O := a*outerExp a c

theorem outer_grid_form (a c : O) : outerGrid a c=a*ackExp a+a*(a*c) := by
  rw [outerGrid,outerExp,mul_add]

theorem outer_grid_lt_next {a c : O} (E : IsEps a) (C : c<a) :
    outerGrid a c<nextEps a := by
  have N := nextEps_isEps a
  have L := lt_nextEps a
  exact (epsMult₁₉ N).1 L ((principal_of_eps N)
    ((epsMult₁₉ N).1 L L) ((epsMult₁₉ N).1 L (C.trans L)))

theorem outer_tail_grid_lt_next {a c r : O} (E : IsEps a) (C : c<a) (R : r<a) :
    a*(outerExp a c+r)<nextEps a := by
  have N := nextEps_isEps a
  have L := lt_nextEps a
  exact (epsMult₁₉ N).1 L ((principal_of_eps N)
    ((principal_of_eps N) ((epsMult₁₉ N).1 L L) ((epsMult₁₉ N).1 L (C.trans L))) (R.trans L))

theorem outer_exp_limit {a : O} (E : IsEps a) {c : O} (P : 0<c) : IsSuccLimit (outerExp a c) :=
  isSuccLimit_add _ (Ordinal.isSuccLimit_mul_left (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos) P)

theorem raw_outer_grid {a c : O} (E : IsEps a) (P : 0<c) (B : c<a) :
    let g := outerGrid a c
    relKappa a g=g ∧ relativeWallIndex a g=g+a+logend c ∧
      ReachWall (rel1 a) g (g+a+logend c) := by
  induction c using Ordinal.lt_wf.induction with
  | h c IH =>
    dsimp only
    have ap := (one_lt_of_eps E).pos
    obtain ⟨u,η,C,_⟩ := RnCarlsonRecurrence.exists_add_opow_last c P
    have ep := opow_pos η omega0_pos
    have U : u<c := (lt_add_of_pos_right _ ep).trans_eq C.symm
    have ηa : η<a := ((Ordinal.right_le_opow η one_lt_omega0).trans
      (le_add_self.trans_eq C.symm)).trans_lt B
    let d := a*(ω:O)^(a+η)
    have DG : d=a*(a*(ω:O)^η) := by
      change a*(ω:O)^(a+η)=_
      rw [opow_add,show (ω:O)^a=a from E]
    have X : outerGrid a c=outerGrid a u+d := by
      rw [C,outer_grid_form,outer_grid_form,DG,mul_add a u,mul_add a (a*u),add_assoc]
    have XW := outer_grid_lt_next E B
    have GW := le_self_add.trans_lt (X.symm.trans_lt XW)
    have DW := le_add_self.trans_lt (X.symm.trans_lt XW)
    have LD : relativeWallIndex a d=d+(a+η) := by
      change relativeWallIndex a (a*(ω:O)^(a+η))=_
      rw [relativeWall_principal_grid E DW,wall_index_base_tail E ηa]
    have DPr : IsPrincipal (·+·) d := by
      change IsPrincipal (·+·) (a*(ω:O)^(a+η))
      rw [←show (ω:O)^a=a from E,←opow_add]
      exact isPrincipal_add_omega0_opow _
    have dge : a*a≤d := DG.symm ▸ mul_le_mul_right
      (mul_le_mul_right (one_le_iff_pos.2 ep) a |>.trans_eq' (mul_one a)) a
    have Small (x : O) (X : x<a) : a+x<d := by
      have H : a+a≤a*a := (Ordinal.mul_two a).symm.trans_le
        (mul_le_mul_right ((show (2:O)<ω by exact_mod_cast natCast_lt_omega0 2).le.trans
          (omega0_le_of_opow_self E)) _)
      exact ((add_lt_add_iff_left _).2 X).trans_le (H.trans dge)
    have Abs : relativeWallIndex a (outerGrid a u)+d=outerGrid a u+d := by
      rcases eq_zero_or_pos u with rfl|UP
      · have Z : outerGrid a 0=a*ackExp a := by simp [outerGrid,outerExp]
        have T : a*2<d := (isNormal_mul_right ap).strictMono
          ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)) |>.trans_le dge
        rw [Z,(raw_ack_aligned E).1,mul_add]
        rw [add_assoc,DPr.add_eq_right T]
      · obtain ⟨_,W,_⟩ := IH u U UP (U.trans B)
        rw [W]
        calc
          _ = outerGrid a u+((a+logend u)+d) := by simp only [add_assoc]
          _ = _ := by rw [DPr.add_eq_right (Small _ ((Wilken2021.logend_le_self u).trans_lt (U.trans B)))]
    have W : relativeWallIndex a (outerGrid a c)=outerGrid a c+a+η := by
      rw [X,relativeWall_add E (X.symm.trans_lt XW),LD,←add_assoc,Abs,←add_assoc]
    have Log : logend c=η := by
      rw [C,logend_add_tail ep,mu_log_pow]
    have F := raw_length_append E (ap.trans_le le_self_add) GW DW
    have Xe : a*(outerExp a u+(ω:O)^(a+η))=outerGrid a c := by
      rw [mul_add,←show outerGrid a u=a*outerExp a u from rfl,←show d=a*(ω:O)^(a+η) from rfl,←X]
    rw [Xe,wall_index_base_tail E ηa] at F
    obtain ⟨K,J⟩ := raw_root_with_length E XW ηa W F
    rw [Log]
    exact ⟨K,W,J⟩


#print axioms raw_outer_grid
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterRaw
