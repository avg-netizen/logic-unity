import LogicUnity.CrossRepo.DotWilkenQuinaryVertexDetector
import LogicUnity.CrossRepo.DotWilkenLeadVertexDetector

namespace LogicUnity.CrossRepo.DotWilkenQuinaryVertexNative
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

def quinaryExp (a : O) : O := headExp a a
def quinaryQ (a : O) : O := (ω:O)^(quinaryExp a+1)
def quinaryPeak (R : Rows) (a : O) : O := nuVal R a (quinaryQ a)+a*(quinaryExp a+3)

theorem raw_quinary_wall {a : O} (E : IsEps a) :
    relativeWallIndex a (a*quinaryExp a)=a*(quinaryExp a+3) ∧
      ReachWall (rel1 a) (a*quinaryExp a) (a*(quinaryExp a+3)) := by
  have OK : PolyOK a 3 (([]:List Term)++[(3,1)]) := by
    rintro t T
    simp at T
    subst t
    exact ⟨by norm_num,le_rfl,one_lt_of_eps E⟩
  have H := (polynomial_last_positive E OK (one_pos : (0:O) < 1)).2
  have J : polysum a 0 [(3,1)]=quinaryExp a := by
    rw [polysum,polysum,zero_add,mul_one,factor_three E,quinaryExp]
  rw [show ([]:List Term)++[(3,1)]=[(3,1)] by rfl,J,
    show logend (1:O)=0 by simpa only [zero_add] using finite_logend_add_one 0,
    add_zero,Nat.cast_ofNat,←mul_add] at H
  exact H
theorem quinary_admitted {R : Rows} (hR : presents (· ≤ 2) false R)
    {i : O} (B : nextArity i ≤ nativeChainIndex 1) : quinaryQ (nextArity i) ≤ muVal R (nextArity i) := by
  let a := nextArity i
  have E := nextArity_eps i
  have A := one_lt_of_eps E
  have C : ∀ c∈([1,0,0]:List O),c < a := by
    intro c L
    simp only [List.mem_cons,List.not_mem_nil,or_false] at L
    rcases L with rfl|rfl|rfl
    · exact A
    · exact A.pos
    · exact A.pos
  have L := native_finite_arity_veblen_lower hR ([1,0,0]:List O) 0 i (c:=1) (by simp [lastNonzero])
    C A.pos B
  have NL : ¬IsSuccLimit (1:O) := fun T=>one_lt_omega0.not_ge (omega0_le_of_isSuccLimit T)
  change (ω:O)^(polyAt a [1,0,0] (limPart 0)+(if (0:O) < ω ∧ ¬IsSuccLimit (1:O) then 1 else 0)+0%ω) ≤ muVal R a at L
  have P : polyAt a [1,0,0] 0=quinaryExp a := by
    simp [polyAt,quinaryExp,headExp,ackExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one,mul_assoc]
  rw [if_pos ⟨omega0_pos,NL⟩,limPart_eq_zero_of_lt_omega omega0_pos,
    Ordinal.mod_eq_of_lt omega0_pos,add_zero,P] at L
  exact L

theorem quinary_width_previous {R : Rows} (hR : presents (· ≤ 2) false R) {a : O}
    (AA : a < A) (E : IsEps a) (Q : quinaryQ a ≤ muVal R a) :
    powerCap R a (quinaryExp a)=a*(quinaryExp a+3) := by
  have L : IsSuccLimit (quinaryExp a) := by
    exact head_limit E (one_lt_of_eps E).pos
  have N : (ω:O)^quinaryExp a < muVal R a :=
    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le Q
  have W := (raw_quinary_wall E).1
  have Z : ∃ j,relativeWallIndex a (a*quinaryExp a)=a*(j+1) :=
    ⟨quinaryExp a+2,by rw [W,add_assoc,show (2:O)+1=3 by norm_num]⟩
  exact ((nonterminal_limit_cap_exact hR AA E L N).1 Z).trans W


theorem quinary_fan_in_bar {R : Rows} (hR : presents (· ≤ 2) false R) {a ξ : O}
    (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : ξ ≤ muVal R a)
    (B : nuVal R a ξ+a*(quinaryExp a+3)∈blockJBar R a ξ) :
    AnchoredGridFan R 3 (nuVal R a ξ) (nuVal R a ξ+a*(quinaryExp a+3)) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  let p := v+a*quinaryExp a
  let q := v+a*(quinaryExp a+3)
  let s := v+a*(edge a 1+1)
  have L : edge a 1+1 < quinaryExp a := by
    rw [edge_one]
    have G := head_limit E (one_lt_of_eps E).pos
    exact G.add_one_lt ((diagonal_before_ack_exp E).trans_le (head_above (one_lt_of_eps E).pos))
  have S : s < p := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono L)
  have Pq : p ≤ q := (add_le_add_iff_left _).2 (mul_le_mul_right le_self_add a)
  have F := native_fan_realize_at_grid hR AH E Q (i:=quinaryExp a) 3 B
  have C := chain_in_bar hR AH E Q 0 (bar_bounds B le_self_add (S.le.trans Pq))
  have RP : R 1 p q := by
    have B' : v+kappaVal R a*(quinaryExp a+3)+kappaVal R 0∈blockJBar R a ξ := by
      rw [K,kappaVal_zero hR,add_zero]; exact B
    have G : 0 < quinaryExp a := mul_pos (mul_pos a1.pos a1.pos) a1.pos
    have M := (native_grid_to_residual hR AA E Q (i:=quinaryExp a) (j:=quinaryExp a+3) G
      (kappaVal_strictMono hR a1.pos AA) B').1.2
    rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero] at M
    exact (by simpa only [K,p,q] using M (raw_quinary_wall E).2.1)
  exact ⟨s,p,le_self_add,C,S,F,RP,bar_rowone hR a1 AA ai Q B⟩
theorem quinary_peak_witness {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : quinaryQ a ≤ muVal R a) :
    (∃ x,0 < x ∧ AnchoredGridFan R 3 x (quinaryPeak R a)) ∧ quinaryPeak R a ≤ lhVal a ∧
      (quinaryQ a < muVal R a→quinaryPeak R a < lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let ξ := quinaryQ a
  let v := nuVal R a ξ
  let q := quinaryPeak R a
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have VP : 0 < v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have W := quinary_width_previous hR AA E Q
  have Strict (H : ξ < muVal R a) : q < nuVal R a (ξ+1) := by
    have P := (powerCap_succ hR AA E (η:=quinaryExp a) H).trans (congrArg (·+a) W)
    have Wn : nuWidth R a ξ=a*(quinaryExp a+3)+a := by
      rw [show ξ=(ω:O)^(quinaryExp a+1) from rfl,←powerWidthIdx_mul hR AA E, K]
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
      have T : (ω:O)^(quinaryExp a+1)=muVal R a := L
      obtain ⟨r,RA,Rb⟩ := terminal_succ_cap hR AA E T
      have Lo : a*(quinaryExp a+3) ≤ terminalCap R a (quinaryExp a+1) := by rw [Rb,W]; exact le_self_add
      have H : a*(quinaryExp a+3) ≤ lowerChart R a v (lhVal a) := Lo
      have H' := (chart_adjunction hR AA E V.1.2).2 H
      rw [←add_zero (a*(quinaryExp a+3)),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero] at H'
      exact ⟨le_self_add,H'⟩
  exact ⟨⟨v,VP,quinary_fan_in_bar hR AH E Q B⟩,
    ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2,
    fun I=>(Strict I).trans_le (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2⟩

theorem nextArity_min {a : O} (M : a∈Set.range nextArity) : nextArityVertex ≤ a := by
  obtain ⟨i,I⟩ := M
  have N : IsNormal nextArity := by rw [nextArity_deriv]; exact isNormal_deriv _
  exact (N.monotone zero_le).trans_eq I

theorem native_quinary_vertex_exact {R : Rows} (hR : presents (· ≤ 2) false R) :
    muVal R nextArityVertex=quinaryQ nextArityVertex ∧ lhVal nextArityVertex=quinaryPeak R nextArityVertex := by
  let a := nextArityVertex
  have AH := nextArity_vertex_lt
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have E := nextArity_eps 0
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have Q : quinaryQ a ≤ muVal R a := quinary_admitted hR AH.le
  obtain ⟨P,TL,Strict⟩ := quinary_peak_witness hR AH.le E Q
  have Reach : R 1 a (lhVal a) := by
    have G := (kappaVal_spec hR AA).2.1.1
    rwa [K] at G
  have No : ¬quinaryPeak R a < lhVal a := by
    intro T
    obtain ⟨t,TA,x,X,J⟩ := reflect_anchored_fan hR Reach T P
    obtain ⟨b,BT,H⟩ := quinary_fan_forces_arity hR (TA.trans AH) X J
    exact (BT.trans TA).not_ge (nextArity_min H)
  exact ⟨Q.antisymm' (le_of_not_gt fun U=>No (Strict U)),TL.antisymm (le_of_not_gt No) |>.symm⟩

#print axioms raw_quinary_wall
#print axioms native_quinary_vertex_exact
end
end LogicUnity.CrossRepo.DotWilkenQuinaryVertexNative
