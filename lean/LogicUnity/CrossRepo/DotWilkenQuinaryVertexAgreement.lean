import LogicUnity.CrossRepo.DotWilkenQuinaryVertexNative

namespace LogicUnity.CrossRepo.DotWilkenQuinaryVertexAgreement
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open AnswerCoreFirstChainThreshold
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointRepaired (cube_local)
open DotWilkenQuartExactCut DotWilkenQuartExactCoverage DotWilkenQuinaryVertexNative
open DotWilkenQuinaryVertexRead DotWilkenQuartExactLocal DotWilkenMixedLeadingGeometry
open DotWilkenFiniteDegreeGrid
open private empty_tracking_zero_total from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
open DotWilkenBridgeEpsilonHullOrdinalOps
open WilkenLocation (LocalValue Agreement ExactWall wall_of_local grid_of_cap)
open WilkenInterval (CompleteBelow finite_parameters)
open WilkenBridgeFiniteArityVeblenMu (polyAt lastNonzero)
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf)
open Wilken2021W98RecursiveEmptyScopeKappa
open private limPart_eq_zero_of_lt_omega from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
noncomputable section
set_option maxHeartbeats 8000000

theorem repaired_quinary_lambda :
    muBase 1 nextArityVertex=quinaryQ nextArityVertex ∧
      lambdaOp stdΩ (baseΩ nextArityVertex) nextArityVertex=nextArityVertex*quinaryExp nextArityVertex := by
  let a := nextArityVertex
  have E := nextArity_eps 0
  have B := nextArity_vertex_lt.trans_eq HeightChainUpper.host
  have H : a<oneInf stdΩ := by simpa only [infOp,baseΩ_one] using eps_first_sector_bho_inf B.le
  have T : (2:O) < a := (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)
  have C : ∀ c∈([1,0,0]:List O),c < a := by
    intro c L
    simp only [List.mem_cons,List.not_mem_nil,or_false] at L
    rcases L with rfl|rfl|rfl
    · exact one_lt_of_eps E
    · exact (one_lt_of_eps E).pos
    · exact (one_lt_of_eps E).pos
  obtain ⟨⟨c,Cc,M⟩,L⟩ := finite_parameters (d:=(1:O)) one_pos [0,0] 0 0 H C
    (one_lt_of_eps E).pos (one_lt_of_eps E).pos
  have S : c=(1:O) := by simpa [lastNonzero] using Cc.symm
  subst c
  have NL : ¬IsSuccLimit (1:O) :=
    fun Q=>one_lt_omega0.not_ge (omega0_le_of_isSuccLimit Q)
  have P : polyAt a [1,0,0] 0=quinaryExp a := by
    simp [polyAt,ackExp,quinaryExp,headExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one]
  have G : polyAt a [1,0,0,0] 0=a*quinaryExp a := by
    simp [polyAt,ackExp,quinaryExp,headExp,show (3:O)=2+1 by norm_num,show (2:O)=1+1 by norm_num,opow_add_one,opow_one,mul_add,mul_assoc]
  change muBase 1 a=(ω:O)^(polyAt a [1,0,0] (limPart 0)+
    ((if (0:O)<ω ∧ ¬IsSuccLimit (1:O) then (1:ℕ) else 0):O)+0%ω) at M
  rw [if_pos ⟨omega0_pos,NL⟩,limPart_eq_zero_of_lt_omega omega0_pos,Nat.cast_one,
    Ordinal.mod_eq_of_lt omega0_pos,add_zero,P] at M
  change lambdaOp stdΩ (baseΩ a) a=polyAt a [1,0,0,0] 0+logend 0 at L
  rw [G,show logend (0:O)=0 by simp [logend],add_zero] at L
  exact ⟨M,L⟩

theorem local_quinary_grid {a : O} (E : IsEps a) (H : a ≤ towerID 1) :
    LocalValue a (a*quinaryExp a) (a*(quinaryExp a+3)) := by
  have J := local_degree_head E H (show 0<(3:ℕ) by decide) (η:=0) (one_lt_of_eps E).pos
  rw [opow_zero,mul_one,show degreeUnit a 3=a*quinaryExp a by rw [degreeUnit,factor_three E,quinaryExp],
    empty_tracking_zero_total,add_zero,Nat.cast_ofNat,←mul_add] at J
  exact J
theorem repaired_quinary_vertex_exact :
    muBase 1 nextArityVertex=quinaryQ nextArityVertex ∧
      (trackingPair [] nextArityVertex).total=fixedOps.nu [nextArityVertex] (muBase 1 nextArityVertex)+
        nextArityVertex*(quinaryExp nextArityVertex+3) := by
  let a := nextArityVertex
  have E := nextArity_eps 0
  have B := nextArity_vertex_lt.trans_eq HeightChainUpper.host
  obtain ⟨M,L⟩ := repaired_quinary_lambda
  have P : 1 < muBase 1 a := by
    rw [M,quinaryQ]
    exact one_lt_opow.2 ⟨one_lt_omega0,(lt_add_one _).bot_lt.ne'⟩
  refine ⟨M,?_⟩
  apply wall_of_local E B P
  intro s S X
  exact local_quinary_grid E B.le s S (X.trans L)

theorem quinary_vertex_agreement {R : Rows} (hR : presents (·≤2) false R) :
    Agreement R nextArityVertex := by
  obtain ⟨N,H⟩ := native_quinary_vertex_exact hR
  obtain ⟨M,W⟩ := repaired_quinary_vertex_exact
  have G := grid_of_cap hR nextArity_vertex_lt (nextArity_eps 0) (N.trans M.symm)
  have V := G.2.2 (quinaryQ nextArityVertex) N.ge
  refine ⟨G.1,G.2.1,G.2.2,?_⟩
  rw [H,W,quinaryPeak,V,M]

theorem through_next_arity_vertex {R : Rows} (hR : presents (·≤2) false R) :
    ∀ a≤nextArityVertex,kappaVal R a=fixedOps.kappa [] a ∧ ExactWall a ∧ (IsEps a→Agreement R a) := by
  intro a H
  rcases H.lt_or_eq with B|rfl
  · exact below_nextArity_vertex hR a B
  · have X := quinary_vertex_agreement hR
    exact ⟨X.1,X.2.2.2,fun _=>X⟩

#print axioms repaired_quinary_vertex_exact
#print axioms through_next_arity_vertex
end
end LogicUnity.CrossRepo.DotWilkenQuinaryVertexAgreement
