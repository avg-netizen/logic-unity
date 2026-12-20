import LogicUnity.CrossRepo.WilkenLocationVertex

/-!
# Repeated principal terms in the repaired local total
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeGridCoordinates DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan
open DotWilkenBridgePostDiagonalRealize DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapDivisibility
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapRealize DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open AnswerCoreFirstChainThreshold
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open WilkenBridgePostDiagonalTransfiniteHosts
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeStackedRoofSyntax (Head RoofPredicate Transports)
open DotWilkenBridgeMixedAnchorTemplate DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily
open DotWilkenBridgeLimitWeakPhaseAnchor
open RnCanonicalValueLimit
open RnDepthTwo (Ex)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeNativeSecondTower (G)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open DotWilkenBridgePostDiagonalComparison
open WilkenBridgePostDiagonalRepairedWalls
open WilkenBridgePostDiagonalTransfiniteWalls
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero)
open private omega_lt_svo omega_lt_epsilon from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open FiniteArityVeblen (V Sec base_fixes V_lt_svo)
open HeightThetaSvo hiding O
open RnTernaryVeblen
open WilkenBridgeFiniteArityVeblenMu (svo_isEps ternary_veblen_wilken_mu_succ_finite)
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open WilkenBridgeAllEpsBelowBHOWalls (all_eps_below_BHO_wall_grid_dichotomy)
open DotWilkenBridgeSecondTowerTheta (Ω)
open Wilken2021W22Witness
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open WilkenBridgeBelowBHOPriorElimination
open private empty_tracking_zero_total from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
open WilkenBridgeFiniteArityVeblenMu hiding Ω
open FiniteArityVeblen (sec_props)
open DotWilkenBridgeMixedBranchLocal (local_sum_of_head_power)
open DotWilkenBridgeDiagonalCapRepaired (relative_diagonal_principal_tracking_total)
open DotWilkenBridgeRestartResidualArithmetic (base_grid_pair)
noncomputable section
set_option maxHeartbeats 6000000

/-- A local total in every legal state of a singleton scope at this argument. -/
def LocalValue (a x v : O) : Prop :=
  ∀ s : State primaryBlock, s.stack= .push .unit a → s.x=x → (localCountableFix s).total=v

theorem LocalValue.head {a e p q l r : O}
    (P : (ω:O)^e=p) (Q : 0<q) (U : p+q<p*ω)
    (left : LocalValue a p l) (right : LocalValue a q r) :
    LocalValue a (p+q) (l+r) := by
  intro s S X
  have C : s.x=(ω:O)^e+q := by rw [P,X]
  have B : s.x<(ω:O)^(e+1) := by rw [opow_add_one,P,X]; exact U
  exact local_sum_of_head_power s Q C B
    (fun t T Y=>left t (T.trans S) (Y.trans P)) (fun t T Y=>right t (T.trans S) Y)

theorem add_small_lt_omega_mul {p q : O} (L : q<p) : p+q<p*ω := by
  have H : p+p≤p*ω := by
    rw [←Ordinal.mul_two]
    exact mul_le_mul_right (natCast_lt_omega0 2).le p
  exact ((add_lt_add_iff_left p).2 L).trans_le H

theorem LocalValue.add_small {a e p q l r : O}
    (P : (ω:O)^e=p) (Q : q<p) (left : LocalValue a p l)
    (Z : q=0 → r=0) (right : 0<q→LocalValue a q r) :
    LocalValue a (p+q) (l+r) := by
  rcases eq_zero_or_pos q with h|h
  · rw [Z h,h,add_zero,add_zero]
    exact left
  exact LocalValue.head P h (add_small_lt_omega_mul Q) left (right h)

theorem square_principal {a : O} (E : IsEps a) :
    (ω:O)^(a+a)=a*a := by rw [opow_add,show (ω:O)^a=a from E]

theorem square_gap {a : O} (E : IsEps a) : a+1<a*a := by
  have L : a+1<a*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 (one_lt_of_eps E)
  have T : (2:O)<ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
  exact L.trans ((isNormal_mul_right (one_lt_of_eps E).pos).strictMono
    (T.trans_le (omega0_le_of_opow_self E)))

theorem repeated_short {p x : O} (X : x<p) (k : ℕ) : p*((k:O)+1)+x<p*ω := by
  have L : p*((k:O)+1)+x<p*((k:O)+1+1) := by
    rw [mul_add_one p ((k:O)+1)]
    exact (add_lt_add_iff_left _).2 X
  exact L.trans ((isNormal_mul_right X.bot_lt).strictMono
    (by simpa only [Nat.cast_succ] using natCast_lt_omega0 (k+1+1)))

theorem local_squares {a x v : O} (E : IsEps a) (H : a≤towerID 1)
    (X : x<a*a) (Z : x=0→v=0) (Y : 0<x→LocalValue a x v) (n : ℕ) :
    LocalValue a (a*a*((n:O)+1)+x) (a*a*((n:O)+1)+a+v) := by
  have P := square_principal E
  have T : LocalValue a (a*a) (a*a+a) := relative_diagonal_principal_tracking_total E H
  have A : a+a*a=a*a := by
    have L : IsPrincipal (·+·) (a*a) := P ▸ isPrincipal_add_omega0_opow (a+a)
    exact L.add_eq_right ((lt_add_one _).trans (square_gap E))
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_add,mul_one]
    exact LocalValue.add_small P X T Z Y
  | succ n IH =>
    have J : (1:O)+((n:O)+1)=((n+1:ℕ):O)+1 := by
      exact_mod_cast (by omega : 1+(n+1)=(n+1)+1)
    have pos := (mul_pos X.bot_lt (lt_add_one (n:O)).bot_lt).trans_le (le_self_add (b:=x))
    have B := repeated_short X (n+1)
    rw [←J,mul_add,mul_one,add_assoc] at B
    have U := LocalValue.head P pos B T IH
    rw [←J,mul_add,mul_one,add_assoc _ _ x]
    have abs : a+a*a*((n:O)+1)=a*a*((n:O)+1) := by
      have k : (1:O)+(n:O)=(n:O)+1 := by exact_mod_cast (by omega : 1+n=n+1)
      rw [←k,mul_add,mul_one,←add_assoc,A]
    rw [add_assoc (a*a) a,←add_assoc a _ v,←add_assoc a _ a,abs] at U
    simpa only [add_assoc] using U

#print axioms LocalValue.head
#print axioms add_small_lt_omega_mul
#print axioms LocalValue.add_small
#print axioms square_principal
#print axioms square_gap
#print axioms repeated_short
#print axioms local_squares
end
end LogicUnity.CrossRepo.WilkenLocation
