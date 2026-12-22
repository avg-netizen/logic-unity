import LogicUnity.CrossRepo.DotWilkenCubeOuterTail
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCubeOuterCaps
open DotWilkenMovingCoefficientCaps DotWilkenCompositeCoefficientCell
open DotWilkenMovingCoefficientTail
open DotWilkenMovingCoefficientRaw
open DotWilkenBridgeRankedCapWidth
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
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open DotWilkenCubeOuterRaw DotWilkenCubeOuterTail
def outerPadding (c r : O) : O := if 0<logend c ∧ r<ω then 1 else 0

def outerInnerBase (a c r : O) : O := outerExp a c+r+outerPadding c r

def outerInnerResid (c r : O) : O := if r=0 then logend c else logend r

theorem logend_pos_of_limit {r : O} (L : IsSuccLimit r) : 0<logend r := by
  obtain ⟨s,β,E,_⟩ := RnCarlsonRecurrence.exists_add_opow_last r L.pos
  have Log : logend r=β := by rw [E,logend_add_tail (opow_pos _ omega0_pos),mu_log_pow]
  rcases eq_zero_or_pos β with rfl|P
  · rw [opow_zero] at E
    exact False.elim ((lt_irrefl _) (E.trans_lt (L.add_one_lt ((lt_add_one s).trans_eq E.symm))))
  · exact Log.symm ▸ P

theorem outerPadding_succ (c r : O) : outerPadding c (r+1)=outerPadding c r := by
  have I : r+1<ω ↔ r<ω :=
    ⟨(lt_add_one r).trans,fun H=>isSuccLimit_omega0.add_one_lt H⟩
  simp only [outerPadding,I]

theorem inner_succ (a c r : O) : outerInnerBase a c (r+1)=outerInnerBase a c r+1 := by
  rw [outerInnerBase,outerInnerBase,outerPadding_succ,outerPadding]
  split <;> simp only [add_assoc,add_zero]

theorem cube_outer_base_raw_eq {a c : O} (E : IsEps a) (P : 0<c) (C : c<a) :
    relativeWallIndex a (a*outerExp a c)=a*(outerExp a c+1)+logend c := by
  rw [mul_add_one]
  exact (raw_outer_grid E P C).2.1

theorem cube_outer_base_nonterminal_exact {R : Rows} (hR : presents (·≤2) false R)
    {a c : O} (AA : a<A) (E : IsEps a) (P : 0<c) (C : c<a)
    (Q : (ω:O)^outerExp a c<muVal R a) :
    powerCap R a (outerExp a c)=a*(outerInnerBase a c 0+1) := by
  obtain ⟨X,Y⟩ := nonterminal_limit_cap_exact hR AA E (outer_exp_limit E P) Q
  have W := cube_outer_base_raw_eq E P C
  rcases eq_zero_or_pos (logend c) with Z|Z
  · have J : ∃ j,relativeWallIndex a (a*outerExp a c)=a*(j+1) := ⟨_,by rw [W,Z,add_zero]⟩
    rw [X J,W,Z,add_zero,outerInnerBase,add_zero,outerPadding,if_neg (fun H=>H.1.ne' Z),add_zero]
  · have J : ¬∃ j,relativeWallIndex a (a*outerExp a c)=a*(j+1) := by
      rintro ⟨j,J⟩
      have F : (a*(outerExp a c+1)+logend c)%a=0 := by rw [←W,J,mul_mod]
      rw [mul_add_mod_self,Ordinal.mod_eq_of_lt ((Wilken2021.logend_le_self c).trans_lt C)] at F
      exact Z.ne' F
    rw [Y J,W,add_assoc,(principal_of_eps E).add_eq_right ((Wilken2021.logend_le_self c).trans_lt C),
      outerInnerBase,add_zero,outerPadding,if_pos ⟨Z,omega0_pos⟩,mul_add_one a (outerExp a c+1)]

theorem cube_outer_base_terminal_exact_bounds {R : Rows} (hR : presents (·≤2) false R)
    {a c : O} (AA : a<A) (E : IsEps a) (P : 0<c) (C : c<a)
    (Q : muVal R a=(ω:O)^outerExp a c) :
    a*outerInnerBase a c 0+outerInnerResid c 0≤terminalCap R a (outerExp a c) ∧
      terminalCap R a (outerExp a c)<a*(outerInnerBase a c 0+1) := by
  have W := cube_outer_base_raw_eq E P C
  obtain ⟨w,Ew,Lo,Hi⟩ := terminal_limit_root_wall hR AA E (outer_exp_limit E P) Q.symm
  rcases eq_zero_or_pos (logend c) with Z|Z
  · exact ((terminal_limit_no_successor_grid hR AA E (outer_exp_limit E P) Q.symm)
      ⟨_,by rw [W,Z,add_zero]⟩).elim
  · rw [outerInnerBase,add_zero,outerPadding,if_pos ⟨Z,omega0_pos⟩,outerInnerResid,if_pos rfl]
    rw [Ew,W] at Lo Hi
    rw [add_assoc,(principal_of_eps E).add_eq_right ((Wilken2021.logend_le_self c).trans_lt C),
      ←mul_add_one] at Hi
    exact ⟨Lo,Hi⟩

theorem cube_outer_nonterminal_cap {R : Rows} (hR : presents (·≤2) false R)
    {a c : O} (AA : a<A) (E : IsEps a) (P : 0<c) (C : c<a) :
    ∀ r<a, (ω:O)^(outerExp a c+r)<muVal R a →
      powerCap R a (outerExp a c+r)=a*(outerInnerBase a c r+1) := by
  intro r
  induction r using Ordinal.lt_wf.induction with
  | h r IH =>
    intro B Q
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨s,rfl⟩|L
    · rw [add_zero] at Q ⊢
      exact cube_outer_base_nonterminal_exact hR AA E P C Q
    · rw [Order.succ_eq_add_one,←add_assoc] at Q
      rw [Order.succ_eq_add_one,←add_assoc,inner_succ]
      have U := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (outerExp a c+s))).trans Q
      rw [powerCap_succ hR AA E Q,IH s (Order.lt_succ s) ((Order.lt_succ s).trans B) U,
        mul_add_one a (outerInnerBase a c s+1)]
    · obtain ⟨_,Y⟩ := nonterminal_limit_cap_exact hR AA E (isSuccLimit_add _ L) Q
      have RW := cube_outer_tail_wall E P C B L
      have BP := (Wilken2021.logend_le_self r).trans_lt B
      have No : ¬∃ j,relativeWallIndex a (a*(outerExp a c+r))=a*(j+1) := by
        rintro ⟨j,J⟩
        have F : (a*(outerExp a c+r)+logend r)%a=0 := by rw [←RW,J,mul_mod]
        rw [mul_add_mod_self,Ordinal.mod_eq_of_lt BP] at F
        exact (logend_pos_of_limit L).ne' F
      rw [Y No,RW,add_assoc,(principal_of_eps E).add_eq_right BP,outerInnerBase,outerPadding,
        if_neg (fun J=>(omega0_le_of_isSuccLimit L).not_gt J.2),add_zero,mul_add_one]

theorem cube_outer_terminal_bounds {R : Rows} (hR : presents (·≤2) false R)
    {a c r : O} (AA : a<A) (E : IsEps a) (P : 0<c) (C : c<a) (B : r<a)
    (Q : muVal R a=(ω:O)^(outerExp a c+r)) :
    a*outerInnerBase a c r+outerInnerResid c r≤terminalCap R a (outerExp a c+r) ∧
      terminalCap R a (outerExp a c+r)<a*(outerInnerBase a c r+1) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨s,rfl⟩|L
  · rw [add_zero] at Q ⊢
    exact cube_outer_base_terminal_exact_bounds hR AA E P C Q
  · rw [Order.succ_eq_add_one,←add_assoc] at Q
    rw [Order.succ_eq_add_one,←add_assoc,inner_succ,outerInnerResid,if_neg (show s+1≠(0:O) from (lt_add_one s).bot_lt.ne'),
      finite_logend_add_one,add_zero]
    have U := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_eq Q.symm
    obtain ⟨r,R,H⟩ := terminal_succ_cap hR AA E Q.symm
    rw [H,cube_outer_nonterminal_cap hR AA E P C s ((Order.lt_succ s).trans B) U,
      mul_add_one a (outerInnerBase a c s+1)]
    exact ⟨le_self_add,(add_lt_add_iff_left _).2 R⟩
  · obtain ⟨w,W,Lo,Hi⟩ := terminal_limit_root_wall hR AA E (isSuccLimit_add _ L) Q.symm
    rw [W,cube_outer_tail_wall E P C B L] at Lo Hi
    rw [outerInnerResid,if_neg (show r≠(0:O) from L.pos.ne'),outerInnerBase,outerPadding,if_neg (fun J=>(omega0_le_of_isSuccLimit L).not_gt J.2),
      add_zero,mul_add_one]
    rw [add_assoc,(principal_of_eps E).add_eq_right ((Wilken2021.logend_le_self r).trans_lt B)] at Hi
    exact ⟨Lo,Hi⟩

#print axioms cube_outer_nonterminal_cap
#print axioms cube_outer_terminal_bounds
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterCaps
