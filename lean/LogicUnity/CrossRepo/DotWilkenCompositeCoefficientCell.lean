import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientWord
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCell
open DotWilkenCompositeCoefficientWord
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
def coeffQ (a c : O) : O := (ω:O)^movingExp a c

def coeffHead (R : Rows) (a c β : O) : O := nuVal R a (coeffQ a c)+a*movingExp a β
def coeffNext (R : Rows) (a c β : O) : O := nuVal R a (coeffQ a c)+a*(movingExp a β+1)
def coeffPoint (R : Rows) (a c β ρ : O) : O := coeffNext R a c β+lhVal ρ
def coeffWall (R : Rows) (a c : O) : O := coeffPoint R a c c (logend c)

theorem coeff_next_before_later_grid {a β γ : O} (E : IsEps a) (L : β<γ) :
    a*(movingExp a β+1)+a ≤ a*movingExp a γ := by
  have A : (2:O) ≤ a := (show (2:O)≤ω by simpa only [Nat.cast_two] using (natCast_lt_omega0 2).le).trans
    (omega0_le_of_opow_self E)
  have F : movingExp a β+1+1 ≤ movingExp a γ := by
    calc
      _ = movingExp a β+2 := by rw [add_assoc]; norm_num
      _ ≤ movingExp a β+a := (add_le_add_iff_left _).2 A
      _ = movingExp a (β+1) := by rw [moving_exp_form,moving_exp_form,mul_add_one,add_assoc]
      _ ≤ _ := by
        rw [moving_exp_form,moving_exp_form]
        exact (add_le_add_iff_left (a*ω)).2 (mul_le_mul_right (add_one_le_of_lt L) a)
  rw [←mul_add_one]
  exact mul_le_mul_right F _

theorem coeff_width_exact {R : Rows} (hR : presents (·≤2) false R)
    {a c : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (CP : 0 < c) (CA : c < a)
    (L : 0 < logend c) (Q : coeffQ a c < muVal R a) :
    nuWidth R a (coeffQ a c)=a*(movingExp a c+1)+a := by
  let e := movingExp a c
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have RW : relativeWallIndex a (a*e)=a*e+a+logend c := (raw_moving_grid E CP CA).2.1
  have LA := (Wilken2021.logend_le_self c).trans_lt CA
  have No : ¬∃ j,relativeWallIndex a (a*e)=a*(j+1) := by
    rintro ⟨j,J⟩
    have Z : (a*(e+1)+logend c)%a=0 := by rw [mul_add_one,←RW,J,mul_mod]
    rw [mul_add_mod_self,Ordinal.mod_eq_of_lt LA] at Z
    exact L.ne' Z
  have T := (nonterminal_limit_cap_exact hR AA E (moving_exp_limit E c) Q).2 No
  rw [RW,add_assoc _ (logend c) a,(principal_of_eps E).add_eq_right LA] at T
  change nuWidth R a ((ω:O)^e)=_
  rw [←powerWidthIdx_mul hR AA E Q,K,mul_add_one]
  exact T

/-- Realize a marked carry at any positive prefix coefficient inside the
same bar of the full word, including its terminal prefix. -/
theorem composite_cell {R : Rows} (hR : presents (·≤2) false R)
    {a c β ρ : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (CP : 0 < c) (CA : c < a) (CL : 0 < logend c)
    (BP : 0<β) (BC : β ≤ c) (P : 0<ρ) (Eq : logend β=ρ)
    (Q : coeffQ a c ≤ muVal R a) :
    let v := nuVal R a (coeffQ a c)
    let p := coeffHead R a c β
    let t := coeffNext R a c β
    let e := coeffPoint R a c β ρ
    p < t ∧ t < e ∧ R 2 v p ∧ R 2 v t ∧ R 1 p e ∧
      e∈blockJBar R a (coeffQ a c) ∧ (coeffQ a c < muVal R a→e < lhVal a) := by
  let ξ := coeffQ a c
  let v := nuVal R a ξ
  let p := coeffHead R a c β
  let t := coeffNext R a c β
  let e := coeffPoint R a c β ρ
  let k := kappaVal R ρ
  let d := movingExp a β
  have BA := BC.trans_lt CA
  have RA := Eq ▸ (Wilken2021.logend_le_self β).trans_lt BA
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have DV : a∣v := (congrArg (fun k=>k∣v) K).mp V.2.1
  have DT : a∣t := dvd_add DV (dvd_mul_right _ _)
  have RL : lhVal ρ < a := (lhVal_lt_kappaVal_of_lt hR RA AA).trans_eq K
  have RK : k < kappaVal R a := kappaVal_strictMono hR RA AA
  have TK : t+k ≤ e := (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR (RA.trans AA))
  have PT : p < t := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one d))
  have TE : t < e := lt_add_of_pos_right _ ((P.trans_le (le_kappaVal hR (RA.trans AA))).trans_le
    (kappaVal_le_lhVal hR (RA.trans AA)))
  have Raw : relativeWallIndex a (a*d)=a*d+a+ρ ∧ ReachWall (rel1 a) (a*d) (a*d+a+ρ) := by
    have Raw := (raw_moving_grid E BP BA).2
    rw [Eq] at Raw
    exact Raw
  have Nt (NT : ξ < muVal R a) : e < nuVal R a (ξ+1) := by
    have W := nuWidth_endpoint hR AA E NT
    rw [coeff_width_exact hR AH E CP CA CL NT] at W
    have U : a*(d+1)+a ≤ a*(movingExp a c+1)+a :=
      add_le_add_left (mul_le_mul_right (add_le_add_left
        (by change movingExp a β≤movingExp a c; rw [moving_exp_form,moving_exp_form]; exact (add_le_add_iff_left _).2 (mul_le_mul_right BC _))
        1) _) _
    exact (((add_lt_add_iff_left t).2 RL).trans_le (by
      change v+a*(d+1)+a ≤ v+_
      rw [add_assoc]
      exact (add_le_add_iff_left _).2 U)).trans_eq W
  have BK : t+k∈blockJBar R a ξ := by
    unfold blockJBar
    rcases Q.lt_or_eq with NT|TT
    · rw [if_pos NT]; exact ⟨le_self_add.trans le_self_add,TK.trans_lt (Nt NT)⟩
    · rw [if_neg TT.not_lt]
      obtain ⟨w,W,Lo,_⟩ := terminal_limit_root_wall hR AA E (moving_exp_limit E c) TT
      have CW : relativeWallIndex a (a*movingExp a c)=a*movingExp a c+a+logend c := (raw_moving_grid E CP CA).2.1
      rw [W,CW,←mul_add_one] at Lo
      have J : a*(d+1)+ρ ≤ terminalCap R a (movingExp a c) := by
        rcases BC.lt_or_eq with B|Eq'
        · have U : a*movingExp a c≤a*(movingExp a c+1)+logend c :=
            (mul_le_mul_right (lt_add_one _).le _).trans le_self_add
          exact (((add_le_add_iff_left _).2 RA.le).trans (coeff_next_before_later_grid E B)).trans
            (U.trans Lo)
        · have DD : d=movingExp a c := congrArg (movingExp a) Eq'
          have EE := Eq'.symm ▸ Eq
          rwa [DD,←EE]
      have R := (chart_adjunction hR AA E V.1.2).2 J
      rw [lift_mul_add RA,K] at R
      exact ⟨le_self_add.trans le_self_add,R⟩
  have Rk : R 1 (t+k) e := by
    obtain ⟨j,J⟩ := DT
    have X := (kappaVal_spec hR (RA.trans AA)).2.1.1
    change R 1 (t+kappaVal R ρ) (t+lhVal ρ)
    rw [J]
    simpa only [K] using (smallInterval_recurrence hR a1 AA ai j _ _
      (P.trans_le (le_kappaVal hR (RA.trans AA))) (kappaVal_le_lhVal hR (RA.trans AA))
      (RL.le.trans_eq K.symm)).1.2 X
  have BE : e∈blockJBar R a ξ := by
    unfold blockJBar
    rcases Q.lt_or_eq with NT|TT
    · rw [if_pos NT]; exact ⟨le_self_add.trans le_self_add,Nt NT⟩
    · rw [if_neg TT.not_lt]
      have R1 := (kappaVal_spec hR AA).2.1.1
      have R2 := (laws hR).between R1 (V.1.1.trans (le_self_add.trans le_self_add))
        (by rw [blockJBar,if_neg TT.not_lt] at BK; exact BK.2)
      exact ⟨le_self_add.trans le_self_add,(kappaVal_spec hR AA).2.1.2 ((laws hR).trans R2 Rk)⟩
  have RT (j : O) (J : v+a*j ≤ e) : R 2 v (v+a*j) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds BE le_self_add J,by rw [K]; exact dvd_add DV (dvd_mul_right _ _)⟩
  have Rp : R 1 p (t+k) := by
    have B' : v+kappaVal R a*(d+1)+kappaVal R ρ∈blockJBar R a ξ := by rw [K]; exact BK
    have G := (native_grid_to_residual hR AA E Q (i:=d) (j:=d+1)
      (show 0 < d from mul_pos a1.pos (omega0_pos.trans_le le_self_add)) RK B').1.2
    rw [kIndex_kappaVal hR (RA.trans AA),mul_add_one] at G
    change R 1 (v+a*d) (v+a*(d+1)+k)
    simpa only [K,mul_add_one] using G Raw.2.1
  exact ⟨PT,TE,RT _ (PT.trans TE).le,RT _ TE.le,(laws hR).trans Rp Rk,BE,
    fun NT=>(Nt NT).trans_le (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt NT)).1.2⟩

#print axioms coeff_next_before_later_grid
#print axioms coeff_width_exact
#print axioms composite_cell
end
end LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCell
