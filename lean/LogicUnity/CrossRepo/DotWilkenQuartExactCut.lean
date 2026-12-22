import LogicUnity.CrossRepo.DotWilkenQuartExactComparison

namespace LogicUnity.CrossRepo.DotWilkenQuartExactCut
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenLeadingInnerMode DotWilkenMixedLeadingGeometry DotWilkenLeadOrderClosed
open DotWilkenLeadOrderArithmetic DotWilkenLeadOrderLocation
open DotWilkenQuartExactComparison
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannFirstLocation (HighHost high_power_eq moving_exp_self)
open DotWilkenQuaternaryCubeLocation (high_iff_cube_family)
open DotWilkenQuaternaryCubeArithmetic (cubeFamily)
open DotWilkenBridgeEpsilonHullOrdinalOps
open RnTernaryVeblen (F F_normal F_pos)
open FiniteArityVeblen (V Sec sec_zero sec_props V_zeros base_fixes)
open LogicUnity.Lanes.AstraA6 (mem_range_finiteVeblen_leading leadingCoordinates finiteVeblen finiteVeblen_block)
open WilkenBridgeFiniteArityVeblenMu (polyAt lastNonzero svo_isEps)
open WilkenBridgeFiniteArityNativeLower (native_finite_arity_veblen_lower)
open private limPart_eq_zero_of_lt_omega from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
noncomputable section
set_option maxHeartbeats 10000000

def nextArity (i : O) : O := V F [1,0,0,0] i
def nextArityVertex : O := nextArity 0

theorem quart_diag_normal : IsNormal (fun k=>quartBase k 0) :=
  RnSmallVeblenOrdinal.sec_diag_normal 2 F_normal F_pos

theorem nextArity_deriv : nextArity=deriv (fun k=>quartBase k 0) := by
  have Q : nextArity=Sec 3 F 1 := by
    funext i
    change V F (1::List.replicate 3 0) i=Sec 3 F 1 i
    have N := sec_props 3 F_normal F_pos 1
    rw [FiniteArityVeblen.V_cons,List.length_replicate,V_zeros N.1 N.2.1]
  rw [Q,show (1:O)=0+1 by simp,RnSmallVeblenOrdinal.sec_succ_eq 2 F_normal F_pos 0,
    sec_zero 3 F_normal F_pos]
  rfl

theorem nextArity_eps (i : O) : IsEps (nextArity i) :=
  base_fixes F_normal F_pos one_pos [0,0,0] i

theorem nextArity_vertex_lt : nextArityVertex < nativeChainIndex 1 := by
  have B : nextArityVertex < LogicUnity.Lanes.AstraA6.smallVeblenOrdinal := by
    change V F [1,0,0,0] 0 < LogicUnity.Lanes.AstraA6.smallVeblenOrdinal
    apply FiniteArityVeblen.V_lt_svo
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl|rfl)
      · exact one_lt_of_eps svo_isEps
      · exact (one_lt_of_eps svo_isEps).pos
      · exact (one_lt_of_eps svo_isEps).pos
      · exact (one_lt_of_eps svo_isEps).pos
    · exact (one_lt_of_eps svo_isEps).pos
  rw [HeightChainUpper.host,towerID_eq_thetaSup]
  exact B.trans (HeightThetaSvo.svo_lt_bigTheta_std_two_three_zero.trans
    HeightThetaSvo.bigTheta_std_two_three_zero_lt_thetaSup)

def NextArityHost (R : Rows) (a : O) : Prop :=
  a ≤ nativeChainIndex 1 ∧ IsEps a ∧ (ω:O)^headExp a a ≤ muVal R a

theorem nextArity_admitted {R : Rows} (hR : presents (· ≤ 2) false R)
    {i : O} (B : nextArity i ≤ nativeChainIndex 1) : NextArityHost R (nextArity i) := by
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
  have P : polyAt a [1,0,0] 0=headExp a a := by
    simp [polyAt,headExp,ackExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one,mul_assoc]
  rw [if_pos ⟨omega0_pos,NL⟩,limPart_eq_zero_of_lt_omega omega0_pos,
    Ordinal.mod_eq_of_lt omega0_pos,add_zero,P] at L
  exact ⟨B,E,((isNormal_opow one_lt_omega0).monotone le_self_add).trans L⟩

theorem one_quart_from_high {R : Rows} (hR : presents (· ≤ 2) false R) {a : O}
    (H : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : (ω:O)^ackExp a ≤ muVal R a) :
    a∈Set.range (quartBase 1) := by
  rw [quart_base_one]
  apply (high_iff_cube_family hR H).1
  exact ⟨H,E,by simpa only [ackExp,←moving_exp_self E,high_power_eq E] using Q⟩

theorem nextArity_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (B : a ≤ nativeChainIndex 1) : NextArityHost R a↔a∈Set.range nextArity := by
  refine ⟨?_,fun ⟨i,J⟩=>J ▸ nextArity_admitted hR (J.trans_le B)⟩
  rintro ⟨_,E,Q⟩
  have A := one_lt_of_eps E
  have L := NativeMuFirstLevel.eps_limit E A.pos
  have X (k : O) (K : k < a) : quartBase k 0 ≤ a := by
    have M : a∈Set.range (quartBase k) := by
      rcases lt_trichotomy k 1 with S|S|S
      · have Z := (Order.lt_one_iff).1 S
        rw [Z,quartBase,sec_zero 2 F_normal F_pos]
        exact ⟨a,E⟩
      · rw [S]
        apply one_quart_from_high hR B E
        exact ((isNormal_opow one_lt_omega0).monotone (head_above A.pos)).trans Q
      · have T : (2:O) ≤ k := by
          rw [show (2:O)=1+1 by norm_num]
          exact add_one_le_of_lt S
        apply quart_head_readback hR k a
        exact ⟨T,K,A.pos,B,E,(by
          rw [mixExp,mul_zero,add_zero]
          exact ((isNormal_opow one_lt_omega0).monotone (mul_le_mul_right K.le _)).trans Q)⟩
    obtain ⟨i,I⟩ := M
    exact ((quart_base_normal k).monotone zero_le).trans_eq I
  have S : quartBase a 0 ≤ a := by
    change (fun k=>quartBase k 0) a ≤ a
    calc
      _ = _ := quart_diag_normal.apply_of_isSuccLimit L
      _ ≤ _ := Ordinal.iSup_le fun k=>X k.1 k.2
  rw [nextArity_deriv,mem_range_deriv quart_diag_normal]
  exact S.antisymm (quart_diag_normal.strictMono.id_le a)

#print axioms nextArity_iff
end
end LogicUnity.CrossRepo.DotWilkenQuartExactCut
