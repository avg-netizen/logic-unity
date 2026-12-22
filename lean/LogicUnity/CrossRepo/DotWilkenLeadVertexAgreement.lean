import LogicUnity.CrossRepo.DotWilkenLeadVertexNative

namespace LogicUnity.CrossRepo.DotWilkenLeadVertexAgreement
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open AnswerCoreFirstChainThreshold
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointRepaired (cube_local)
open DotWilkenCubeOuterLeadingCut DotWilkenLeadVertexNative
open DotWilkenBridgeEpsilonHullOrdinalOps
open WilkenLocation (LocalValue Agreement ExactWall wall_of_local grid_of_cap)
open WilkenInterval (CompleteBelow finite_parameters)
open WilkenBridgeFiniteArityVeblenMu (polyAt lastNonzero)
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf)
open Wilken2021W98RecursiveEmptyScopeKappa
open private limPart_eq_zero_of_lt_omega from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
noncomputable section
set_option maxHeartbeats 8000000

theorem repaired_lead_lambda :
    muBase 1 nextLeadVertex=leadQ nextLeadVertex ∧
      lambdaOp stdΩ (baseΩ nextLeadVertex) nextLeadVertex=nextLeadVertex*leadExp nextLeadVertex := by
  let a := nextLeadVertex
  have E := nextLead_eps 0
  have B := nextLeadVertex_lt.trans_eq HeightChainUpper.host
  have H : a<oneInf stdΩ := by simpa only [infOp,baseΩ_one] using eps_first_sector_bho_inf B.le
  have T : (2:O) < a := (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)
  have C : ∀ c∈([2,0]:List O),c < a := by
    intro c L
    simp only [List.mem_cons,List.not_mem_nil,or_false] at L
    rcases L with rfl|rfl
    · exact T
    · exact (one_lt_of_eps E).pos
  obtain ⟨⟨c,Cc,M⟩,L⟩ := finite_parameters (d:=(2:O)) (by norm_num) [0] 0 0 H C
    (one_lt_of_eps E).pos (one_lt_of_eps E).pos
  have S : c=(2:O) := by simpa [lastNonzero] using Cc.symm
  subst c
  have NL : ¬IsSuccLimit (2:O) :=
    fun Q=>(natCast_lt_omega0 2).not_ge (omega0_le_of_isSuccLimit Q)
  have P : polyAt a [2,0] 0=leadExp a := by
    simp [polyAt,ackExp,leadExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one]
  have G : polyAt a [2,0,0] 0=a*leadExp a := by
    simp [polyAt,ackExp,leadExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one,mul_add,mul_assoc]
  change muBase 1 a=(ω:O)^(polyAt a [2,0] (limPart 0)+
    ((if (0:O)<ω ∧ ¬IsSuccLimit (2:O) then (1:ℕ) else 0):O)+0%ω) at M
  rw [if_pos ⟨omega0_pos,NL⟩,limPart_eq_zero_of_lt_omega omega0_pos,Nat.cast_one,
    Ordinal.mod_eq_of_lt omega0_pos,add_zero,P] at M
  change lambdaOp stdΩ (baseΩ a) a=polyAt a [2,0,0] 0+logend 0 at L
  rw [G,show logend (0:O)=0 by simp [logend],add_zero] at L
  exact ⟨M,L⟩

theorem local_lead_cube {a : O} (E : IsEps a) (H : a≤towerID 1) :
    LocalValue a (a*leadExp a) (a*(leadExp a+2)) := by
  let p := a*ackExp a
  have PP : (ω:O)^(a+(a+a))=p := by
    change (ω:O)^(a+(a+a))=a*ackExp a
    rw [opow_add,opow_add,E,ackExp]
  have AP := (one_lt_of_eps E).pos
  have P : 0 < p := mul_pos AP (mul_pos AP AP)
  have S : p+p<p*ω := by
    rw [←Ordinal.mul_two]
    exact (isNormal_mul_right P).strictMono (natCast_lt_omega0 2)
  have T := LocalValue.head PP P S (cube_local E H) (cube_local E H)
  have X : a*2 < p := (isNormal_mul_right AP).strictMono
    (((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)).trans_le
     ((mul_one a).symm.trans_le (mul_le_mul_right (one_lt_of_eps E).le a)))
  have Abs : a*2+p=p := (PP ▸ isPrincipal_add_omega0_opow (a+(a+a))).add_eq_right X
  have Y : a*(ackExp a+2)+a*(ackExp a+2)=a*(leadExp a+2) := by
    change a*(ackExp a+2)+a*(ackExp a+2)=a*(ackExp a*2+2)
    rw [Ordinal.mul_two (ackExp a),mul_add a (ackExp a+ackExp a),mul_add a (ackExp a) (ackExp a),
      mul_add a (ackExp a) 2,add_assoc,add_assoc,←add_assoc (a*2),Abs,←add_assoc]
  have Z : p+p=a*leadExp a := by rw [leadExp,Ordinal.mul_two,mul_add]
  rwa [Z,Y] at T

theorem repaired_lead_vertex_exact :
    muBase 1 nextLeadVertex=leadQ nextLeadVertex ∧
      (trackingPair [] nextLeadVertex).total=fixedOps.nu [nextLeadVertex] (muBase 1 nextLeadVertex)+
        nextLeadVertex*(leadExp nextLeadVertex+2) := by
  let a := nextLeadVertex
  have E := nextLead_eps 0
  have B := nextLeadVertex_lt.trans_eq HeightChainUpper.host
  obtain ⟨M,L⟩ := repaired_lead_lambda
  have P : 1 < muBase 1 a := by
    rw [M,leadQ]
    exact one_lt_opow.2 ⟨one_lt_omega0,(lt_add_one _).bot_lt.ne'⟩
  refine ⟨M,?_⟩
  apply wall_of_local E B P
  intro s S X
  exact local_lead_cube E B.le s S (X.trans L)

theorem lead_vertex_agreement {R : Rows} (hR : presents (·≤2) false R) :
    Agreement R nextLeadVertex := by
  obtain ⟨N,H⟩ := native_lead_vertex_exact hR
  obtain ⟨M,W⟩ := repaired_lead_vertex_exact
  have G := grid_of_cap hR nextLeadVertex_lt (nextLead_eps 0) (N.trans M.symm)
  have V := G.2.2 (leadQ nextLeadVertex) N.ge
  refine ⟨G.1,G.2.1,G.2.2,?_⟩
  rw [H,W,leadPeak,V,M]

theorem through_next_leading_vertex {R : Rows} (hR : presents (·≤2) false R) :
    ∀ a≤nextLeadVertex,kappaVal R a=fixedOps.kappa [] a ∧ ExactWall a ∧ (IsEps a→Agreement R a) := by
  intro a H
  rcases H.lt_or_eq with B|rfl
  · exact below_nextLead_vertex hR a B
  · have X := lead_vertex_agreement hR
    exact ⟨X.1,X.2.2.2,fun _=>X⟩

#print axioms repaired_lead_vertex_exact
#print axioms through_next_leading_vertex
end
end LogicUnity.CrossRepo.DotWilkenLeadVertexAgreement
