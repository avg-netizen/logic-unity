import LogicUnity.CrossRepo.DotWilkenCubeInnerComplete

/-! The next quaternary outer threshold: exact location and the full lower open interval. -/
namespace LogicUnity.CrossRepo.DotWilkenCubeInnerOuterCut
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenCubeInnerGeometry DotWilkenCubeInnerComplete
open DotWilkenQuaternaryIntervalRepair (cubePhase cubePhase_eps cubeMode)
open DotWilkenQuaternaryIntervalComplete (all_lower_arity_wall_step)
open DotWilkenQuaternaryCubeArithmetic (cubeFamily cube_family_normal cube_family_eps)
open DotWilkenQuaternaryCubeLocation (high_iff_cube_family)
open DotWilkenQuaternaryCubeComplete (cube_overshoot_iff_next_family)
open DotWilkenQuaternaryCubeRank (cubeHost_high)
open DotWilkenAckermannFirstLocation (HighHost)
open DotWilkenAckermannEndpointRaw (ackExp)
open WilkenLocation (modeExp_lt Agreement ExactWall)
open RnTernaryVeblen (F F_normal F_pos)
open FiniteArityVeblen (V Sec sec_props sec_zero base_fixes V_lt_svo)
open WilkenBridgeFiniteArityVeblenMu (lastNonzero polyAt svo_isEps)
open WilkenBridgeFiniteArityNativeLower (native_finite_arity_veblen_lower)
open private limPart_eq_zero_of_lt_omega from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
open WilkenInterval (CompleteBelow assemble last_level)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open HeightThetaSvo hiding O
noncomputable section
set_option maxHeartbeats 5100000

def cubeOuter : O→O := deriv (fun δ=>cubePhase δ 0)

theorem cube_outer_diag_normal : IsNormal (fun δ=>cubePhase δ 0) := by
  have Eq : (fun δ : O=>cubePhase δ 0)=(fun δ=>veblenWith cubeFamily δ 0) := by
    funext δ
    rw [cubePhase_fun]
  rw [Eq]
  exact isNormal_veblenWith_zero cube_family_normal (one_lt_of_eps (cube_family_eps 0)).pos

theorem cubeOuter_eq (i : O) : cubeOuter i=V F [1,1,0] i := by
  have C : Sec 2 F 1=cubeFamily := by
    have S : Sec 1 (Sec 2 F 1) 0=Sec 2 F 1 :=
      sec_zero 1 (sec_props 2 F_normal F_pos 1).1 (sec_props 2 F_normal F_pos 1).2.1
    exact S.symm.trans (by
      change Sec 1 (Sec 2 F 1) 0=_
      calc
        _ = veblenWith (Sec 1 (Sec 2 F 1) 0) 0 := by rw [veblenWith_zero]
        _ = _ := rfl)
  have Q : V F [1,1,0] i=Sec 1 (Sec 2 F 1) 1 i := by
    change veblenWith (Sec 1 (Sec 2 F 1) 1) 0 i=_
    rw [veblenWith_zero]
  rw [Q,C,show (1:O)=0+1 by simp,RnSmallVeblenOrdinal.sec_succ_eq 0 cube_family_normal
    (one_lt_of_eps (cube_family_eps 0)).pos,sec_zero 1 cube_family_normal (one_lt_of_eps (cube_family_eps 0)).pos]
  have T : (fun δ : O=>Sec 0 cubeFamily δ 0)=(fun δ=>cubePhase δ 0) := by
    funext δ
    rw [FiniteArityVeblen.sec_zero_len,cubePhase_fun]
  rw [T]
  rfl

theorem cubeOuter_eps (i : O) : IsEps (cubeOuter i) := by
  rw [cubeOuter_eq]
  exact base_fixes F_normal F_pos one_pos [1,0] i

def CubeOuterHost (R : Rows) (a : O) : Prop :=
  a≤nativeChainIndex 1 ∧ IsEps a ∧ (ω:O)^(ackExp a+a)≤muVal R a

theorem cube_outer_lower {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (H : cubeOuter i≤nativeChainIndex 1) : CubeOuterHost R (cubeOuter i) := by
  let a := cubeOuter i
  have E := cubeOuter_eps i
  have X : V F [1,1,0] i=a := (cubeOuter_eq i).symm
  have C : ∀ c∈([1,1]:List O),c<V F [1,1,0] i := by
    rw [X]
    intro c L
    simp only [List.mem_cons,List.not_mem_nil,or_false] at L
    rcases L with rfl|rfl <;> exact one_lt_of_eps E
  have D : (0:O)<V F [1,1,0] i := X.symm ▸ (one_lt_of_eps E).pos
  have S : V F [1,1,0] i≤nativeChainIndex 1 := X.symm ▸ H
  have L := native_finite_arity_veblen_lower hR ([1,1]:List O) 0 i (c:=1)
    (by simp [lastNonzero]) C D S
  change (ω:O)^(polyAt (V F [1,1,0] i) [1,1] (limPart 0)+
    (if (0:O)<ω ∧ ¬IsSuccLimit (1:O) then 1 else 0)+0%ω)≤muVal R (V F [1,1,0] i) at L
  have NL : ¬IsSuccLimit (1:O) := fun J=>one_lt_omega0.not_ge (omega0_le_of_isSuccLimit J)
  have P : polyAt a [1,1] 0=ackExp a+a := by
    simp [polyAt,ackExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one]
  rw [X,if_pos ⟨omega0_pos,NL⟩,limPart_eq_zero_of_lt_omega omega0_pos,P,
    Ordinal.mod_eq_of_lt omega0_pos,add_zero] at L
  exact ⟨H,E,((isNormal_opow one_lt_omega0).monotone le_self_add).trans L⟩

theorem cube_outer_iff {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (H : a≤nativeChainIndex 1) :
    CubeOuterHost R a ↔ a∈Set.range cubeOuter := by
  refine ⟨?_,fun ⟨i,J⟩=>J ▸ cube_outer_lower hR (J.trans_le H)⟩
  rintro ⟨_,E,Q⟩
  have U (δ : O) (D : δ<a) : a∈Set.range (cubePhase δ) := by
    apply (cinner_host_iff_range hR H D).1
    refine ⟨D,H,E,?_⟩
    exact ((isNormal_opow one_lt_omega0).monotone ((add_le_add_iff_left _).2 (modeExp_lt E D).le)).trans Q
  have P : a∈Set.range (cubePhase a) := by
    rw [cubePhase_fun]
    apply (mem_range_veblenWith cube_family_normal (one_lt_of_eps E).pos.ne').2
    intro δ D
    have X := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D
    have G := U (δ+1) X
    rw [cubePhase_fun] at G
    exact (DotWilkenPostLimitVertexForward.veblen_mode_next cube_family_normal δ a).1 G
  obtain ⟨i,I⟩ := P
  have J : cubePhase a 0=a :=
    (((cubePhase_normal a).monotone zero_le).trans_eq I).antisymm (cube_outer_diag_normal.strictMono.id_le a)
  exact (mem_range_deriv cube_outer_diag_normal).2 J

def cubeOuterVertex : O := cubeOuter 0

theorem cubeOuterVertex_lt : cubeOuterVertex<nativeChainIndex 1 := by
  have A : cubeOuterVertex<smallVeblenOrdinal := by
    rw [cubeOuterVertex,cubeOuter_eq]
    apply V_lt_svo
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl)
      · exact one_lt_of_eps svo_isEps
      · exact one_lt_of_eps svo_isEps
      · exact (one_lt_of_eps svo_isEps).pos
    · exact (one_lt_of_eps svo_isEps).pos
  rw [HeightChainUpper.host,towerID_eq_thetaSup]
  exact A.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem before_cube_outer_agreement_step {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (H : a<nativeChainIndex 1) (E : IsEps a)
    (Down : a∉Set.range cubeOuter) (Earlier : ∀ b<a,ExactWall b) :
    Agreement R a := by
  by_cases J : HighHost R a
  · have C := (high_iff_cube_family hR H.le).1 J
    have U : veblenWith cubeFamily a 0≠a := by
      intro F
      apply Down
      apply (mem_range_deriv cube_outer_diag_normal).2
      rwa [cubePhase_fun]
    obtain ⟨δ,D,i,I,X⟩ := last_level cube_family_normal (one_lt_of_eps (cube_family_eps 0)).pos C U
    have W : cubePhase δ i=a := (congrFun (cubePhase_fun δ) i).trans X
    rw [←W] at H D I Earlier ⊢
    exact cinner_agreement_of_earlier hR H D I Earlier
  · exact all_lower_arity_wall_step hR H E
      (fun M=>J (cubeHost_high ((cube_overshoot_iff_next_family hR H.le).2 M).1)) Earlier

theorem below_cube_outer_vertex {R : Rows} (hR : presents (·≤2) false R) :
    CompleteBelow R cubeOuterVertex := by
  refine assemble hR cubeOuterVertex_lt.le ?_
  intro a H E Earlier
  exact before_cube_outer_agreement_step hR (H.trans cubeOuterVertex_lt) E
    (fun ⟨i,I⟩=>H.not_ge (((isNormal_deriv _).monotone zero_le).trans_eq I)) Earlier

#print axioms cube_outer_iff
#print axioms before_cube_outer_agreement_step
#print axioms below_cube_outer_vertex
end
end LogicUnity.CrossRepo.DotWilkenCubeInnerOuterCut

