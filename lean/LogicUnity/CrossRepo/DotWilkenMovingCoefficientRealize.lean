import LogicUnity.CrossRepo.DotWilkenMovingCoefficientDetector
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenMovingCoefficientRealize
open DotWilkenMovingCoefficientDetector
open DotWilkenMovingCoefficientRead DotWilkenLimitDiagonalDetector
open DotWilkenMovingCoefficientCaps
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
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open RnKappaIndex (laws)
def markedQ (a η : O) : O := (ω:O)^movingExp a ((ω:O)^η)
def markedPoint (R : Rows) (a η : O) : O :=
  nuVal R a (markedQ a η)+a*(movingExp a ((ω:O)^η)+1)+lhVal η

theorem marked_moving_realize_at_root {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (EP : 0<η) (EA : η<a)
    (Q : markedQ a η≤muVal R a) {Y Z : Finset O}
    (YB : ∀ y∈Y,0<y ∧ y≤lhVal η) (ZB : ∀ z∈Z,0<z ∧ z<a) :
    let q := markedPoint R a η
    let x := nuVal R a (markedQ a η)
    (0<x ∧ MarkedMovingCarry R Y x q ∧
      ∃ g : O→O,SeedMap R Z g ∧ ∀ z∈Z,x<g z ∧ g z≤q) ∧
      q≤lhVal a ∧ (markedQ a η<muVal R a→q<lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let c := (ω:O)^η
  let e := movingExp a c
  let ξ := markedQ a η
  let v := nuVal R a ξ
  let p := v+a*e
  let t := v+a*(e+1)
  let k := kappaVal R η
  let q := markedPoint R a η
  have CA : c<a := ((isNormal_opow one_lt_omega0).strictMono EA).trans_eq E
  have CP : 0<c := opow_pos _ omega0_pos
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have VP : 0<v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have DV : a∣v := (congrArg (fun k=>k∣v) K).mp V.2.1
  have DT : a∣t := dvd_add DV (dvd_mul_right _ _)
  have Raw : relativeWallIndex a (a*e)=a*e+a+η ∧ ReachWall (rel1 a) (a*e) (a*e+a+η) := by
    have T := (raw_moving_grid E CP CA).2
    change _=a*e+a+logend ((ω:O)^η) ∧ ReachWall (rel1 a) (a*e) (a*e+a+logend ((ω:O)^η)) at T
    rw [mu_log_pow] at T
    exact T
  have EL := moving_exp_limit E c
  have RK : k<kappaVal R a := kappaVal_strictMono hR EA AA
  have Rr : lhVal η<a := (lhVal_lt_kappaVal_of_lt hR EA AA).trans_eq K
  have KE : t+k≤q := (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR (EA.trans AA))
  have TQ : t<q := lt_add_of_pos_right _ (EP.trans_le (le_kappaVal hR (EA.trans AA)) |>.trans_le
    (kappaVal_le_lhVal hR (EA.trans AA)))
  have Nonterm (I : ξ<muVal R a) : q<nuVal R a (ξ+1) := by
    have No : ¬∃ j,relativeWallIndex a (a*e)=a*(j+1) := by
      rintro ⟨j,J⟩
      have Z0 : (a*(e+1)+η)%a=0 := by
        rw [mul_add_one,←Raw.1,J,mul_mod]
      rw [mul_add_mod_self,Ordinal.mod_eq_of_lt EA] at Z0
      exact EP.ne' Z0
    have C := (nonterminal_limit_cap_exact hR AA E EL I).2 No
    rw [Raw.1,add_assoc _ η a,(principal_of_eps E).add_eq_right EA] at C
    have W : nuWidth R a ξ=a*e+a+a := by
      change nuWidth R a ((ω:O)^e)=_
      rw [←powerWidthIdx_mul hR AA E I,K]
      exact C
    have N := nuWidth_endpoint hR AA E I
    rw [W,←add_assoc,←mul_add_one] at N
    exact ((add_lt_add_iff_left t).2 Rr).trans_eq N
  have Bk : t+k∈blockJBar R a ξ := by
    unfold blockJBar
    rcases Q.lt_or_eq with I|I
    · rw [if_pos I]; exact ⟨le_self_add.trans le_self_add,KE.trans_lt (Nonterm I)⟩
    · rw [if_neg I.not_lt]
      obtain ⟨w,W,Lo,_⟩ := terminal_limit_root_wall hR AA E EL I
      rw [W,Raw.1,←mul_add_one] at Lo
      have G := (chart_adjunction hR AA E V.1.2).2 Lo
      rw [lift_mul_add EA,K] at G
      exact ⟨le_self_add.trans le_self_add,G⟩
  have Rk : R 1 (t+k) q := by
    obtain ⟨j,J⟩ := DT
    have X := (kappaVal_spec hR (EA.trans AA)).2.1.1
    change R 1 (t+kappaVal R η) (t+lhVal η)
    rw [J]
    simpa only [K] using (smallInterval_recurrence hR a1 AA ai j _ _
      (EP.trans_le (le_kappaVal hR (EA.trans AA))) (kappaVal_le_lhVal hR (EA.trans AA))
      (Rr.le.trans_eq K.symm)).1.2 X
  have B : q∈blockJBar R a ξ := by
    unfold blockJBar
    rcases Q.lt_or_eq with I|I
    · rw [if_pos I]; exact ⟨le_self_add.trans le_self_add,Nonterm I⟩
    · rw [if_neg I.not_lt]
      have R1 := (kappaVal_spec hR AA).2.1.1
      have SV : kappaVal R a≤t+k := V.1.1.trans (le_self_add.trans le_self_add)
      have R2 := (laws hR).between R1 SV (by rw [blockJBar,if_neg I.not_lt] at Bk; exact Bk.2)
      exact ⟨le_self_add.trans le_self_add,(kappaVal_spec hR AA).2.1.2 ((laws hR).trans R2 Rk)⟩
  let s := v+a*(edge a 1+1)
  have Cω : ω≤c := by
    change (ω:O)≤(ω:O)^η
    simpa only [opow_one] using (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 EP)
  have LE : edge a 1+1<e := by
    calc
      _ < edge a 1+a := (add_lt_add_iff_left _).2 a1
      _ = edge a 2 := (edge_succ a 1).symm
      _ < e := by
        change edge a 2<movingExp a c
        rw [edge,cutExp,moving_exp_form]
        exact (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono
          ((natCast_lt_omega0 2).trans_le Cω))
  have SP : s<p := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono LE)
  have PT : p<t := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one e))
  have C : CarryChain R v 0 s :=
    chain_in_bar hR AH E Q 0 (bar_bounds B le_self_add (SP.trans (PT.trans TQ)).le)
  have RT (j : O) (J : v+a*j≤q) : R 2 v (v+a*j) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds B le_self_add J,by rw [K]; exact dvd_add DV (dvd_mul_right _ _)⟩
  have Rp : R 1 p (t+k) := by
    have B' : v+kappaVal R a*(e+1)+kappaVal R η∈blockJBar R a ξ := by rw [K]; exact Bk
    have H := (native_grid_to_residual hR AA E Q (i:=e) (j:=e+1)
      (show 0<e from mul_pos a1.pos (omega0_pos.trans_le le_self_add)) RK B').1.2
    rw [kIndex_kappaVal hR (EA.trans AA),mul_add_one] at H
    change R 1 (v+a*e) (v+a*(e+1)+k)
    simpa only [K,mul_add_one] using H Raw.2.1
  refine ⟨⟨VP,⟨s,p,t,C,SP,PT,TQ,RT _ (PT.trans TQ).le,RT _ TQ.le,
    (laws hR).trans Rp Rk,bar_rowone hR a1 AA ai Q B, (t+·),
      shift_positive_seed_at_grid hR AA E K DT (fun y J=>⟨(YB y J).1,(YB y J).2.trans_lt Rr⟩),
      (fun y J=>⟨lt_add_of_pos_right _ (YB y J).1,(add_le_add_iff_left _).2 (YB y J).2⟩)⟩,
    (v+·),shift_positive_seed_at_grid hR AA E K DV ZB,?_⟩,
    ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2,
    fun I=>(Nonterm I).trans_le (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2⟩
  intro z J
  have G : a≤a*(e+1) := (mul_one a).symm.trans_le
    (mul_le_mul_right (one_le_iff_pos.2 (lt_add_one _).bot_lt) a)
  exact ⟨lt_add_of_pos_right _ (ZB z J).1,
    ((add_le_add_iff_left _).2 ((ZB z J).2.le.trans G)).trans TQ.le⟩


theorem marked_moving_realize {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (EP : 0<η) (EA : η<a)
    (Q : markedQ a η≤muVal R a) {Y Z : Finset O}
    (YB : ∀ y∈Y,0<y ∧ y≤lhVal η) (ZB : ∀ z∈Z,0<z ∧ z<a) :
    let q := markedPoint R a η
    (∃ x,0<x ∧ MarkedMovingCarry R Y x q ∧
      ∃ g : O→O,SeedMap R Z g ∧ ∀ z∈Z,x<g z ∧ g z≤q) ∧
      q≤lhVal a ∧ (markedQ a η<muVal R a→q<lhVal a) := by
  obtain ⟨P,W,S⟩ := marked_moving_realize_at_root hR AH E EP EA Q YB ZB
  exact ⟨⟨_,P⟩,W,S⟩

#print axioms marked_moving_realize_at_root
#print axioms marked_moving_realize
end
end LogicUnity.CrossRepo.DotWilkenMovingCoefficientRealize
