import LogicUnity.CrossRepo.DotWilkenMovingCoefficientTail
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenMovingCoefficientCaps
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
theorem moving_exp_limit {a : O} (E : IsEps a) (c : O) : IsSuccLimit (movingExp a c) :=
  Ordinal.isSuccLimit_mul_left (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos)
    (omega0_pos.trans_le le_self_add)

theorem moving_cut_eq (a c r : O) :
    cutExp a (a*c+r)=movingExp a c+r := by
  rw [moving_exp_form,cutExp,add_assoc]

theorem moving_tail_start {a c : O} (E : IsEps a) (C : c<a) :
    relativeWallIndex a (cutGrid a (a*c))≤cutGrid a (a*c)+a+a := by
  have Q : cutGrid a (a*c)=movingGrid a c := by rw [cutGrid,movingGrid,moving_exp_form,cutExp]
  rcases eq_zero_or_pos c with rfl|P
  · rw [mul_zero,zero_cut_wall E]
    exact (add_le_add_iff_left _).2 (one_lt_of_eps E).le
  · rw [Q,(raw_moving_grid E P C).2.1]
    exact (add_le_add_iff_left _).2 ((Wilken2021.logend_le_self c).trans_lt C).le

theorem moving_tail_reach {a c r : O} (E : IsEps a) (C : c<a) (P : 0<r) (B : r<a) :
    let g := a*(movingExp a c+r)
    ReachWall (rel1 a) g (g+logend r) := by
  have A0 : a*c<nextEps a := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (C.trans (lt_nextEps a))
  simpa only [cutGrid,moving_cut_eq] using double_tail_reach E A0 (moving_tail_start E C) P B

theorem moving_tail_wall {a c r : O} (E : IsEps a) (C : c<a) (B : r<a) (L : IsSuccLimit r) :
    relativeWallIndex a (a*(movingExp a c+r))=a*(movingExp a c+r)+logend r := by
  have A0 : a*c<nextEps a := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (C.trans (lt_nextEps a))
  obtain ⟨β,F,_,_,_,W,_⟩ := double_tail_limit_grid E A0 (moving_tail_start E C) B L
  simpa only [cutGrid,moving_cut_eq,F] using W

theorem moving_base_cap_bound {R : Rows} (hR : presents (·≤2) false R)
    {a c : O} (AA : a<A) (E : IsEps a) (P : 0<c) (C : c<a)
    (Q : (ω:O)^movingExp a c<muVal R a) :
    powerCap R a (movingExp a c)≤a*(movingExp a c+1)+a := by
  have Raw : relativeWallIndex a (a*movingExp a c)=a*movingExp a c+a+logend c :=
    (raw_moving_grid E P C).2.1
  have B := (Wilken2021.logend_le_self c).trans_lt C
  obtain ⟨X,Y⟩ := nonterminal_limit_cap_exact hR AA E (moving_exp_limit E c) Q
  have L : relativeWallIndex a (a*movingExp a c)<a*(movingExp a c+1)+a := by
    rw [Raw,mul_add_one]
    exact (add_lt_add_iff_left _).2 B
  by_cases J : ∃ j,relativeWallIndex a (a*movingExp a c)=a*(j+1)
  · exact (X J).trans_le L.le
  · rw [Y J,Raw,mul_add_one,add_assoc _ (logend c) a,
      (principal_of_eps E).add_eq_right B]

theorem moving_cap_bound {R : Rows} (hR : presents (·≤2) false R)
    {a c : O} (AA : a<A) (E : IsEps a) (P : 0<c) (C : c<a) :
    ∀ r<a, (ω:O)^(movingExp a c+r)<muVal R a →
      powerCap R a (movingExp a c+r)≤a*(movingExp a c+r+1)+a := by
  intro r
  induction r using Ordinal.lt_wf.induction with
  | h r IH =>
    intro B Q
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨s,rfl⟩|L
    · rw [add_zero] at Q ⊢
      exact moving_base_cap_bound hR AA E P C Q
    · rw [Order.succ_eq_add_one,←add_assoc] at Q ⊢
      have H := IH s (Order.lt_succ s) ((Order.lt_succ s).trans B)
        (((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans Q)
      rw [powerCap_succ hR AA E Q]
      rw [mul_add_one a (movingExp a c+s+1)]
      exact add_le_add_left H a
    · have RW := moving_tail_wall E C B L
      obtain ⟨X,Y⟩ := nonterminal_limit_cap_exact hR AA E (isSuccLimit_add _ L) Q
      have B' := (Wilken2021.logend_le_self r).trans_lt B
      by_cases J : ∃ j,relativeWallIndex a (a*(movingExp a c+r))=a*(j+1)
      · rw [X J,RW,mul_add_one]
        exact ((add_le_add_iff_left _).2 B'.le).trans le_self_add
      · rw [Y J,RW,mul_add_one,add_assoc _ (logend r) a,(principal_of_eps E).add_eq_right B']
        exact le_self_add

theorem moving_terminal_cap_bound {R : Rows} (hR : presents (·≤2) false R)
    {a c r : O} (AA : a<A) (E : IsEps a) (P : 0<c) (C : c<a) (B : r<a)
    (Q : muVal R a=(ω:O)^(movingExp a c+r)) :
    terminalCap R a (movingExp a c+r)<a*(movingExp a c+r+1)+a := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨s,rfl⟩|L
  · rw [add_zero] at Q ⊢
    obtain ⟨w,W,_,H⟩ := terminal_limit_root_wall hR AA E (moving_exp_limit E c) Q.symm
    have Raw : relativeWallIndex a (a*movingExp a c)=a*movingExp a c+a+logend c :=
      (raw_moving_grid E P C).2.1
    rw [W,Raw,add_assoc _ (logend c) a,
      (principal_of_eps E).add_eq_right ((Wilken2021.logend_le_self c).trans_lt C)] at H
    rwa [mul_add_one]
  · rw [Order.succ_eq_add_one,←add_assoc] at Q ⊢
    have U := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_eq Q.symm
    obtain ⟨r,R,H⟩ := terminal_succ_cap hR AA E Q.symm
    rw [H,mul_add_one a (movingExp a c+s+1)]
    exact ((add_lt_add_iff_left _).2 R).trans_le (add_le_add_left
      (moving_cap_bound hR AA E P C s ((Order.lt_succ s).trans B) U) a)
  · obtain ⟨w,W,_,H⟩ := terminal_limit_root_wall hR AA E (isSuccLimit_add _ L) Q.symm
    rw [W,moving_tail_wall E C B L,add_assoc _ (logend r) a,
      (principal_of_eps E).add_eq_right ((Wilken2021.logend_le_self r).trans_lt B)] at H
    rw [mul_add_one]
    exact H.trans_le le_self_add

theorem moving_split {a u c : O} (E : IsEps a)
    (L : diagonalExp a≤u) (H : u<movingExp a c) :
    ∃ β,0<β ∧ β<c ∧ ∃ r<a,u=movingExp a β+r := by
  have ap := (one_lt_of_eps E).pos
  obtain ⟨s,S⟩ := exists_add_of_le ((le_self_add : a*ω≤diagonalExp a).trans L)
  have U : s<a*c := (add_lt_add_iff_left _).1 (S.symm.trans_lt (H.trans_eq (moving_exp_form a c)))
  let β := s/a
  let r := s%a
  have R : r<a := Ordinal.mod_lt _ ap.ne'
  have Eq : s=a*β+r := (Ordinal.div_add_mod s a).symm
  have F : β<c := (mul_lt_mul_iff_right₀ ap).1
    (le_self_add.trans_lt (Eq.symm.trans_lt U))
  have BP : 0<β := by
    rcases eq_zero_or_pos β with Z|BP
    · rw [Z,mul_zero,zero_add] at Eq
      have HH : a≤s := (add_le_add_iff_left _).1 (L.trans_eq S)
      exact (R.not_ge (Eq ▸ HH)).elim
    · exact BP
  exact ⟨β,BP,F,r,R,by rw [S,Eq,moving_exp_form,add_assoc]⟩

#print axioms moving_tail_reach
#print axioms moving_cap_bound
#print axioms moving_terminal_cap_bound
#print axioms moving_split
end
end LogicUnity.CrossRepo.DotWilkenMovingCoefficientCaps
