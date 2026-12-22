import LogicUnity.CrossRepo.DotWilkenDegreeExhaustDetector
import LogicUnity.CrossRepo.DotWilkenQuinaryVertexDetector
import LogicUnity.CrossRepo.DotWilkenLeadVertexDetector

namespace LogicUnity.CrossRepo.DotWilkenDegreeExhaustRealize
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open AnswerCoreFirstChainThreshold
open RnCarlsonRow2Recurrence RnKappaRecursion RnCarlsonRecurrence RnCarlsonIncompressible
open DotWilkenHeight
open DotWilkenBridgeNativeCellFold (bar_bounds)
open DotWilkenBridgeGridCoordinates
open DotWilkenBridgeDiagonalCapRaw (diagonalExp)
open WilkenLocation (edge edge_one)
open DotWilkenFiniteDegreeGrid DotWilkenLeadVertexRead DotWilkenLeadVertexDetector
open DotWilkenAckermannEndpointRaw (ackExp DoubleGrid)
open DotWilkenQuaternaryIntervalEndpoint (cube_double_in_bar)
open DotWilkenCubeOuterLeadingCut
open DotWilkenCubeOuterRaw (outer_exp_limit)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open DotWilkenBridgeRankedCapRaw (ReachWall)
open DotWilkenBridgeRankedCapWidth DotWilkenBridgeMixedCapGeometry
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgeEpsilonHullOrdinalOps
open FiniteArityVeblen (V)
open WilkenBridgeFiniteArityNativeLower (native_finite_arity_veblen_lower)
open WilkenBridgeFiniteArityVeblenMu (polyAt lastNonzero)
open private limPart_eq_zero_of_lt_omega from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
noncomputable section
set_option maxHeartbeats 8000000


open DotWilkenQuinaryVertexRead DotWilkenPolynomialGrid DotWilkenPolynomialFan
open DotWilkenQuinaryVertexDetector DotWilkenQuartExactCut DotWilkenMixedLeadingGeometry
open WilkenLocation (chain_in_bar)
open DotWilkenAckermannEndpointRaw (diagonal_before_ack_exp)


open DotWilkenDegreeExhaustDetector DotWilkenDegreeExhaustDigits DotWilkenDegreeExhaustNativeBound
open DotWilkenFiniteDegreeGrid 
open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)

def degreeQ (a : O) (N : ℕ) : O := (ω:O)^(degreeFactor a (N+1)+1)
def degreePeak (R : Rows) (a : O) (N : ℕ) : O :=
  nuVal R a (degreeQ a N)+a*(degreeFactor a (N+1)+↑(N+1))

theorem raw_first_degree_wall {a : O} (E : IsEps a) (N : ℕ) :
    let p := degreeFactor a (N+1)
    relativeWallIndex a (a*p)=a*(p+↑(N+1)) ∧ ReachWall (rel1 a) (a*p) (a*(p+↑(N+1))) := by
  have H := degree_grid_exact E (Nat.succ_pos N) (one_pos : (0:O) < 1) (one_lt_of_eps E)
  dsimp only at H
  rw [degreeGrid,mul_one,show logend (1:O)=0 by simpa only [zero_add] using finite_logend_add_one 0,
    add_zero,←mul_add] at H
  exact H.2

theorem degree_exp_limit {a : O} (E : IsEps a) (N : ℕ) : IsSuccLimit (degreeFactor a (N+1)) :=
  isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
    (mul_pos (one_lt_of_eps E).pos (by exact_mod_cast Nat.succ_pos N : (0:O)<↑(N+1))).ne'

theorem degree_q_admitted {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} {N : ℕ} (H : DegreeHost N R a) : degreeQ a N ≤ muVal R a := by
  obtain ⟨AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have W := (raw_first_degree_wall E N).1
  have J : ∃ j,relativeWallIndex a (a*degreeFactor a (N+1))=a*(j+1) := by
    refine ⟨degreeFactor a (N+1)+N,?_⟩
    rw [W,Nat.cast_succ,add_assoc]
  have Lt := Q.lt_of_ne fun X=>(terminal_limit_no_successor_grid hR AA E (degree_exp_limit E N) X) J
  obtain ⟨e,_,M⟩ := muVal_exists_opow hR AA E
  rw [degreeQ,M]
  exact (isNormal_opow one_lt_omega0).monotone
    (add_one_le_of_lt ((isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (Lt.trans_eq M)))
theorem degree_width_previous {R : Rows} (hR : presents (· ≤ 2) false R) {a : O} {N : ℕ}
    (AA : a < A) (E : IsEps a) (Q : (degreeQ a N) ≤ muVal R a) :
    powerCap R a (degreeFactor a (N+1))=a*(degreeFactor a (N+1)+↑(N+1)) := by
  have L := degree_exp_limit E N
  have NT0 : (ω:O)^degreeFactor a (N+1) < muVal R a :=
    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le Q
  have W := (raw_first_degree_wall E N).1
  have Z : ∃ j,relativeWallIndex a (a*degreeFactor a (N+1))=a*(j+1) :=
    ⟨degreeFactor a (N+1)+N,by rw [W,Nat.cast_succ,add_assoc]⟩
  exact ((nonterminal_limit_cap_exact hR AA E L NT0).1 Z).trans W


theorem degree_fan_in_bar {R : Rows} (hR : presents (· ≤ 2) false R) {a ξ : O} {N : ℕ}
    (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (NB : 2 ≤ N) (Q : ξ ≤ muVal R a)
    (B : nuVal R a ξ+a*(degreeFactor a (N+1)+↑(N+1))∈blockJBar R a ξ) :
    AnchoredGridFan R (N+1) (nuVal R a ξ) (nuVal R a ξ+a*(degreeFactor a (N+1)+↑(N+1))) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  let p := v+a*degreeFactor a (N+1)
  let q := v+a*(degreeFactor a (N+1)+↑(N+1))
  let s := v+a*(edge a 1+1)
  have L : edge a 1+1 < degreeFactor a (N+1) := by
    rw [edge_one]
    exact (add_one_le_of_lt (diagonal_before_ack_exp E)).trans_lt (le_self_add.trans_lt (cube_seed_below_degree E NB))
  have S : s < p := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono L)
  have Pq : p ≤ q := (add_le_add_iff_left _).2 (mul_le_mul_right le_self_add a)
  have F := native_fan_realize_at_grid hR AH E Q (i:=degreeFactor a (N+1)) (N+1) B
  have C := chain_in_bar hR AH E Q 0 (bar_bounds B le_self_add (S.le.trans Pq))
  have RP : R 1 p q := by
    have B' : v+kappaVal R a*(degreeFactor a (N+1)+↑(N+1))+kappaVal R 0∈blockJBar R a ξ := by
      rw [K,kappaVal_zero hR,add_zero]; exact B
    have G := degree_factor_pos a (N+1)
    have M := (native_grid_to_residual hR AA E Q (i:=degreeFactor a (N+1)) (j:=degreeFactor a (N+1)+↑(N+1)) G
      (kappaVal_strictMono hR a1.pos AA) B').1.2
    rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero] at M
    exact (by simpa only [K,p,q] using M (raw_first_degree_wall E N).2.1)
  exact ⟨s,p,le_self_add,C,S,F,RP,bar_rowone hR a1 AA ai Q B⟩
theorem degree_peak_witness {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} {N : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (NB : 2 ≤ N) (Q : (degreeQ a N) ≤ muVal R a) :
    (∃ x,0 < x ∧ AnchoredGridFan R (N+1) x (degreePeak R a N)) ∧ degreePeak R a N ≤ lhVal a ∧
      ((degreeQ a N) < muVal R a→degreePeak R a N < lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let ξ := (degreeQ a N)
  let v := nuVal R a ξ
  let q := degreePeak R a N
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have VP : 0 < v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have W := degree_width_previous hR AA E Q
  have Strict (H : ξ < muVal R a) : q < nuVal R a (ξ+1) := by
    have P := (powerCap_succ hR AA E (η:=degreeFactor a (N+1)) H).trans (congrArg (·+a) W)
    have Wn : nuWidth R a ξ=a*(degreeFactor a (N+1)+↑(N+1))+a := by
      rw [show ξ=(ω:O)^(degreeFactor a (N+1)+1) from rfl,←powerWidthIdx_mul hR AA E, K]
      exact P
      exact H
    have D := nuWidth_endpoint hR AA E H
    rw [Wn,←add_assoc] at D
    exact (lt_add_of_pos_right q a1.pos).trans_eq D
  have B : q∈blockJBar R a ξ := by
    unfold blockJBar
    rcases Q.lt_or_eq with L|L
    · rw [if_pos L]
      exact ⟨le_self_add,Strict L⟩
    · rw [if_neg L.not_lt]
      have T : (ω:O)^(degreeFactor a (N+1)+1)=muVal R a := L
      obtain ⟨r,RA,Rb⟩ := terminal_succ_cap hR AA E T
      have Lo : a*(degreeFactor a (N+1)+↑(N+1)) ≤ terminalCap R a (degreeFactor a (N+1)+1) := by rw [Rb,W]; exact le_self_add
      have H : a*(degreeFactor a (N+1)+↑(N+1)) ≤ lowerChart R a v (lhVal a) := Lo
      have H' := (chart_adjunction hR AA E V.1.2).2 H
      rw [←add_zero (a*(degreeFactor a (N+1)+↑(N+1))),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero] at H'
      exact ⟨le_self_add,H'⟩
  exact ⟨⟨v,VP,degree_fan_in_bar hR AH E NB Q B⟩,
    ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2,
    fun I=>(Strict I).trans_le (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2⟩


theorem exact_at_first_degree_host {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} {N : ℕ} (NB : 2 ≤ N) (H : DegreeHost N R a)
    (First : ∀ b < a,¬DegreeHost N R b) :
    muVal R a=degreeQ a N ∧ lhVal a=degreePeak R a N := by
  have HH := H
  obtain ⟨AH,E,_⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Q := degree_q_admitted hR HH
  obtain ⟨P,TL,Strict⟩ := degree_peak_witness hR AH E NB Q
  have Reach : R 1 a (lhVal a) := by
    have G := (kappaVal_spec hR AA).2.1.1
    rwa [K] at G
  have No : ¬degreePeak R a N < lhVal a := by
    intro T
    obtain ⟨t,TA,x,X,J⟩ := reflect_anchored_fan hR Reach T P
    obtain ⟨b,BT,B⟩ := degree_fan_forces_host hR (TA.trans_le AH) X NB J
    exact First _ (BT.trans TA) B
  exact ⟨Q.antisymm' (le_of_not_gt fun U=>No (Strict U)),TL.antisymm (le_of_not_gt No) |>.symm⟩

#print axioms degree_peak_witness
#print axioms exact_at_first_degree_host
end
end LogicUnity.CrossRepo.DotWilkenDegreeExhaustRealize
