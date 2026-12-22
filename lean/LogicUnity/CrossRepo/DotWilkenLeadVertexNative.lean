import LogicUnity.CrossRepo.DotWilkenLeadVertexDetector

namespace LogicUnity.CrossRepo.DotWilkenLeadVertexNative
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open AnswerCoreFirstChainThreshold
open RnCarlsonRow2Recurrence RnKappaRecursion RnCarlsonRecurrence RnCarlsonIncompressible
open DotWilkenHeight
open DotWilkenBridgeNativeCellFold (bar_bounds)
open DotWilkenBridgeGridCoordinates
open DotWilkenBridgeDiagonalCapRaw (diagonalExp)
open WilkenLocation (edge_one)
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

def leadExp (a : O) : O := ackExp a*2
def leadQ (a : O) : O := (ω:O)^(leadExp a+1)
def leadPeak (R : Rows) (a : O) : O := nuVal R a (leadQ a)+a*(leadExp a+2)

theorem lead_grid_eq (a : O) (E : IsEps a) : degreeGrid a 2 2=a*leadExp a := by
  have T : (↑(2:ℕ):O)=2 := by norm_num
  rw [degreeGrid,degreeFactor,T,Ordinal.mul_two a,opow_add,E,leadExp,ackExp]

theorem raw_lead_wall {a : O} (E : IsEps a) :
    relativeWallIndex a (a*leadExp a)=a*(leadExp a+2) ∧
      ReachWall (rel1 a) (a*leadExp a) (a*(leadExp a+2)) := by
  have B : (2:O) < a := (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)
  have H := degree_grid_exact E (show 0<(2:ℕ) by decide) (show (0:O) < 2 by norm_num) B
  dsimp only at H
  rw [lead_grid_eq _ E,show logend (2:O)=0 by
    rw [show (2:O)=1+1 by norm_num]; exact finite_logend_add_one 1,
    add_zero,show (↑(2:ℕ):O)=2 by norm_num,←mul_add] at H
  exact H.2

theorem lead_admitted {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (B : nextLead i ≤ nativeChainIndex 1) : leadQ (nextLead i) ≤ muVal R (nextLead i) := by
  let a := nextLead i
  have E := nextLead_eps i
  have A := one_lt_of_eps E
  have D : (2:O) < a := (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)
  have C : ∀ c∈([2,0]:List O),c < a := by
    intro c L
    simp only [List.mem_cons,List.not_mem_nil,or_false] at L
    rcases L with rfl|rfl
    · exact D
    · exact A.pos
  have L := native_finite_arity_veblen_lower hR ([2,0]:List O) 0 i (c:=2) (by simp [lastNonzero]) C A.pos B
  have NL : ¬IsSuccLimit (2:O) := fun T=>(natCast_lt_omega0 2).not_ge (omega0_le_of_isSuccLimit T)
  change (ω:O)^(polyAt a [2,0] (limPart 0)+(if (0:O) < ω ∧ ¬IsSuccLimit (2:O) then 1 else 0)+0%ω) ≤ muVal R a at L
  have P : polyAt a [2,0] 0=leadExp a := by
    simp [polyAt,leadExp,ackExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one]
  rw [if_pos ⟨omega0_pos,NL⟩,limPart_eq_zero_of_lt_omega omega0_pos,P,
    Ordinal.mod_eq_of_lt omega0_pos,add_zero] at L
  exact L

theorem lead_width_previous {R : Rows} (hR : presents (·≤2) false R) {a : O}
    (AA : a<A) (E : IsEps a) (Q : leadQ a ≤ muVal R a) :
    powerCap R a (leadExp a)=a*(leadExp a+2) := by
  have L : IsSuccLimit (leadExp a) := by
    rw [leadExp,←raw_lead_exp]
    exact outer_exp_limit E (one_lt_of_eps E).pos
  have N : (ω:O)^leadExp a < muVal R a :=
    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le Q
  have W := (raw_lead_wall E).1
  have Z : ∃ j,relativeWallIndex a (a*leadExp a)=a*(j+1) :=
    ⟨leadExp a+1,by rw [W,add_assoc,show (1:O)+1=2 by norm_num]⟩
  exact ((nonterminal_limit_cap_exact hR AA E L N).1 Z).trans W

theorem lead_cube_in_bar {R : Rows} (hR : presents (·≤2) false R) {a ξ : O}
    (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : ξ ≤ muVal R a)
    (B : nuVal R a ξ+a*(leadExp a+2)∈blockJBar R a ξ) :
    LeadCarry R (nuVal R a ξ) (nuVal R a ξ+a*(leadExp a+2)) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  let p := v+a*(ackExp a+2)
  let u := v+a*leadExp a
  let t := v+a*(leadExp a+1)
  let q := v+a*(leadExp a+2)
  have T : (2:O) < ackExp a :=
    ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)).trans_le
      ((mul_one a).symm.trans_le (mul_le_mul_right a1.le a))
  have PU : p < u := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono
    (by rw [leadExp,Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 T))
  have UT : u < t := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one _))
  have TQ : t < q := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono
    ((add_lt_add_iff_left _).2 (by norm_num : (1:O) < 2)))
  have F : DoubleGrid R v p := cube_double_in_bar hR AH E Q (bar_bounds B le_self_add (PU.trans (UT.trans TQ)).le)
  have Va : a∣v := (congrArg (fun k=>k∣v) K).mp (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have RT (j : O) (L : v+a*j ≤ q) : R 2 v (v+a*j) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds B le_self_add L,by rw [K]; exact dvd_add Va (dvd_mul_right _ _)⟩
  have RP : R 1 u q := by
    have B' : v+kappaVal R a*(leadExp a+2)+kappaVal R 0∈blockJBar R a ξ := by
      rw [K,kappaVal_zero hR,add_zero]; exact B
    have G : 0 < leadExp a := by
      unfold leadExp ackExp
      exact mul_pos (mul_pos a1.pos a1.pos) (by norm_num)
    have M := (native_grid_to_residual hR AA E Q (i:=leadExp a) (j:=leadExp a+2) G
      (kappaVal_strictMono hR a1.pos AA) B').1.2
    rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero] at M
    exact (by simpa only [K,u,q] using M (raw_lead_wall E).2.1)
  exact ⟨p,u,t,F,PU,UT,TQ,RT _ (UT.trans TQ).le,RT _ TQ.le,RT _ le_rfl,RP⟩

theorem lead_peak_witness {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : leadQ a ≤ muVal R a) :
    (∃ x,0 < x ∧ LeadCarry R x (leadPeak R a)) ∧ leadPeak R a ≤ lhVal a ∧
      (leadQ a < muVal R a→leadPeak R a < lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let ξ := leadQ a
  let v := nuVal R a ξ
  let q := leadPeak R a
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have VP : 0 < v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have W := lead_width_previous hR AA E Q
  have Strict (H : ξ < muVal R a) : q < nuVal R a (ξ+1) := by
    have P := (powerCap_succ hR AA E (η:=leadExp a) H).trans (congrArg (·+a) W)
    have Wn : nuWidth R a ξ=a*(leadExp a+2)+a := by
      rw [show ξ=(ω:O)^(leadExp a+1) from rfl,←powerWidthIdx_mul hR AA E, K]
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
      have T : (ω:O)^(leadExp a+1)=muVal R a := L
      obtain ⟨r,RA,Rb⟩ := terminal_succ_cap hR AA E T
      have Lo : a*(leadExp a+2) ≤ terminalCap R a (leadExp a+1) := by rw [Rb,W]; exact le_self_add
      have H : a*(leadExp a+2) ≤ lowerChart R a v (lhVal a) := Lo
      have H' := (chart_adjunction hR AA E V.1.2).2 H
      rw [←add_zero (a*(leadExp a+2)),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero] at H'
      exact ⟨le_self_add,H'⟩
  exact ⟨⟨v,VP,lead_cube_in_bar hR AH E Q B⟩,
    ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2,
    fun I=>(Strict I).trans_le (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2⟩

theorem nextLead_min {a : O} (M : a∈Set.range nextLead) : nextLeadVertex ≤ a := by
  obtain ⟨i,I⟩ := M
  have N : IsNormal nextLead := by rw [nextLead_deriv]; exact isNormal_deriv _
  exact (N.monotone zero_le).trans_eq I

theorem native_lead_vertex_exact {R : Rows} (hR : presents (·≤2) false R) :
    muVal R nextLeadVertex=leadQ nextLeadVertex ∧ lhVal nextLeadVertex=leadPeak R nextLeadVertex := by
  let a := nextLeadVertex
  have AH := nextLeadVertex_lt
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have E := nextLead_eps 0
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have Q : leadQ a ≤ muVal R a := lead_admitted hR AH.le
  obtain ⟨P,TL,Strict⟩ := lead_peak_witness hR AH.le E Q
  have Reach : R 1 a (lhVal a) := by
    have G := (kappaVal_spec hR AA).2.1.1
    rwa [K] at G
  have No : ¬leadPeak R a < lhVal a := by
    intro T
    obtain ⟨t,TA,x,X,J⟩ := reflect_lead_carry hR Reach T P
    obtain ⟨b,BT,H⟩ := lead_carry_forces_next hR (TA.trans AH) X J
    exact (BT.trans TA).not_ge (nextLead_min H)
  exact ⟨Q.antisymm' (le_of_not_gt fun U=>No (Strict U)),TL.antisymm (le_of_not_gt No) |>.symm⟩

#print axioms raw_lead_wall
#print axioms lead_peak_witness
#print axioms native_lead_vertex_exact
end
end LogicUnity.CrossRepo.DotWilkenLeadVertexNative
