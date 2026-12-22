import LogicUnity.CrossRepo.DotWilkenCubeOuterComplete

/-! Exhaustion of the first leading quaternary section and the next leading cut. -/
namespace LogicUnity.CrossRepo.DotWilkenCubeOuterLeadingCut
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open RnTernaryVeblen (F F_normal F_pos)
open FiniteArityVeblen (Sec V V_lt_svo base_fixes sec_props)
open LogicUnity.Lanes.AstraA6 (mem_range_finiteVeblen_leading leadingCoordinates finiteVeblen smallVeblenOrdinal)
open DotWilkenCubeOuterRaw DotWilkenCubeOuterRoom DotWilkenCubeOuterClosed
open DotWilkenCubeOuterArithmetic DotWilkenCubeOuterLocation DotWilkenCubeOuterComplete
open DotWilkenCubeInnerComplete (cinner_agreement_of_earlier)
open DotWilkenQuaternaryCubeLocation (high_iff_cube_family)
open DotWilkenQuaternaryCubeArithmetic (cubeFamily cube_family_normal cube_family_eps)
open DotWilkenQuaternaryCubeRank (cubeHost_high)
open DotWilkenQuaternaryCubeComplete (cube_overshoot_iff_next_family)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ)
open DotWilkenAckermannFirstLocation (HighHost)
open DotWilkenQuaternaryIntervalRepair (cubePhase)
open DotWilkenQuaternaryIntervalComplete (all_lower_arity_wall_step)
open WilkenBridgeFiniteArityNativeLower (native_finite_arity_veblen_lower)
open WilkenBridgeFiniteArityVeblenMu (polyAt lastNonzero svo_isEps)
open private limPart_eq_zero_of_lt_omega from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
open WilkenInterval (CompleteBelow assemble last_level)
open WilkenLocation (Agreement ExactWall)
open HeightThetaSvo hiding O
noncomputable section
set_option maxHeartbeats 6200000

def nextLead (i : O) : O := V F [2,0,0] i

theorem q_outer_diag_normal : IsNormal (fun c=>qOuterTower c 0) := by
  exact RnSmallVeblenOrdinal.sec_diag_normal 1 cube_family_normal (one_lt_of_eps (cube_family_eps 0)).pos

theorem nextLead_deriv : nextLead=deriv (fun c=>qOuterTower c 0) := by
  have S : nextLead=Sec 2 F 2 := by
    funext i
    change V F (2::List.replicate 2 0) i=Sec 2 F 2 i
    have N := sec_props 2 F_normal F_pos 2
    rw [FiniteArityVeblen.V_cons,List.length_replicate,FiniteArityVeblen.V_zeros N.1 N.2.1]
  rw [S,show (2:O)=1+1 by norm_num,RnSmallVeblenOrdinal.sec_succ_eq 1 F_normal F_pos 1,←cubeFamily_eq_sec]
  rfl

theorem nextLead_eps (i : O) : IsEps (nextLead i) :=
  base_fixes F_normal F_pos (by norm_num : (0:O)<2) [0,0] i

def NextLeadHost (R : Rows) (a : O) : Prop :=
  a≤nativeChainIndex 1 ∧ IsEps a ∧ (ω:O)^(ackExp a*2)≤muVal R a

theorem nextLead_admitted {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (B : nextLead i≤nativeChainIndex 1) : NextLeadHost R (nextLead i) := by
  let a := nextLead i
  have E := nextLead_eps i
  have A := one_lt_of_eps E
  have D : (2:O)<a := (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)
  have C : ∀ c∈([2,0]:List O),c<a := by
    intro c L
    simp only [List.mem_cons,List.not_mem_nil,or_false] at L
    rcases L with rfl|rfl
    · exact D
    · exact A.pos
  have L := native_finite_arity_veblen_lower hR ([2,0]:List O) 0 i (c:=2) (by simp [lastNonzero])
    C A.pos B
  have NL : ¬IsSuccLimit (2:O) := fun T=>(natCast_lt_omega0 2).not_ge (omega0_le_of_isSuccLimit T)
  change (ω:O)^(polyAt a [2,0] (limPart 0)+(if (0:O)<ω ∧ ¬IsSuccLimit (2:O) then 1 else 0)+0%ω)≤muVal R a at L
  have P : polyAt a [2,0] 0=ackExp a*2 := by
    simp [polyAt,ackExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one,Ordinal.mul_two]
  rw [if_pos ⟨omega0_pos,NL⟩,limPart_eq_zero_of_lt_omega omega0_pos,P,
    Ordinal.mod_eq_of_lt omega0_pos,add_zero] at L
  exact ⟨B,E,((isNormal_opow one_lt_omega0).monotone le_self_add).trans L⟩

theorem nextLead_iff {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a≤nativeChainIndex 1) : NextLeadHost R a↔a∈Set.range nextLead := by
  refine ⟨?_,fun ⟨i,J⟩=>J ▸ nextLead_admitted hR (J.trans_le B)⟩
  rintro ⟨_,E,Q⟩
  have A := one_lt_of_eps E
  have L := NativeMuFirstLevel.eps_limit E A.pos
  have X (c : O) (C : c<a) : qOuterTower c 0≤a := by
    have S : outerExp a c≤ackExp a*2 := by
      rw [outerExp,Ordinal.mul_two]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right C.le a)
    have H : (ω:O)^outerExp a c≤muVal R a := ((isNormal_opow one_lt_omega0).monotone S).trans Q
    have M : a∈Set.range (qOuterTower c) := by
      rcases eq_zero_or_pos c with rfl|CP
      · rw [qOuterTower_zero]
        apply (high_iff_cube_family hR B).1
        apply cubeHost_high
        refine ⟨B,E,?_⟩
        have J : ackExp a+1≤ackExp a*2 := by
          rw [Ordinal.mul_two]
          exact (add_le_add_iff_left _).2 (one_le_iff_pos.2 (mul_pos A.pos A.pos))
        exact ((isNormal_opow one_lt_omega0).monotone J).trans Q
      · exact q_outer_readback hR c a ⟨CP,C,B,E,H⟩
    obtain ⟨i,I⟩ := M
    exact ((qOuterTower_normal c).monotone zero_le).trans_eq I
  have S : qOuterTower a 0≤a := by
    change (fun c=>qOuterTower c 0) a≤a
    calc
      _ = _ := q_outer_diag_normal.apply_of_isSuccLimit L
      _ ≤ _ := 
        Ordinal.iSup_le fun c=>X c.1 c.2
  rw [nextLead_deriv,mem_range_deriv q_outer_diag_normal]
  exact S.antisymm (q_outer_diag_normal.strictMono.id_le a)

theorem q_outer_limit_membership {a d : O} (L : IsSuccLimit d)
    (H : ∀ c<d,a∈Set.range (qOuterTower c)) :
    a∈Set.range (qOuterTower d) := by
  rw [qOuterTower,Sec,mem_range_finiteVeblen_leading 0 cube_family_normal
    (one_lt_of_eps (cube_family_eps 0)).pos L.pos.ne']
  intro c C
  have P := H (c+1) (L.add_one_lt C)
  rw [qOuterTower_succ,mem_range_deriv (isNormal_veblenWith_zero (qOuterTower_normal c) (qOuterTower_pos c))] at P
  simpa [qOuterTower,Sec,leadingCoordinates,finiteVeblen] using P

theorem proper_outer_of_high_not_nextLead {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (H : HighHost R a) (D : a∉Set.range nextLead) :
    ∃ c<a,∃ δ<a,∃ i<a,qOuterPlane c δ i=a := by
  have A : 0<a := (one_lt_of_eps H.2.1).pos
  have Y : a∉Set.range (qOuterTower a) := by
    rintro ⟨i,I⟩
    have P := ((qOuterTower_normal a).monotone zero_le).trans_eq I
    exact D (by rw [nextLead_deriv,mem_range_deriv q_outer_diag_normal]; exact P.antisymm (q_outer_diag_normal.strictMono.id_le a))
  let S := {c : O | a∉Set.range (qOuterTower c)}
  let d := sInf S
  have M : IsLeast S d := isLeast_csInf ⟨a,Y⟩
  have DA : d≤a := M.2 Y
  have T (c) (L : c<d) : a∈Set.range (qOuterTower c) :=
    Classical.byContradiction (fun X=>L.not_ge (M.2 X))
  have Z : d≠0 := by
    intro Eq
    have P : a∈Set.range (qOuterTower d) := by
      rw [Eq,qOuterTower_zero]
      exact (high_iff_cube_family hR AH).1 H
    exact M.1 P
  rcases Ordinal.zero_or_succ_or_isSuccLimit d with Q0|⟨c,X⟩|L
  · exact (Z Q0).elim
  · have Cd := (Order.lt_succ c).trans_eq X
    have CA := Cd.trans_le DA
    have Jump : a∉Set.range (qOuterTower (c+1)) := by
      rw [←Order.succ_eq_add_one,X]
      exact M.1
    have N : veblenWith (qOuterTower c) a 0≠a := by
      intro J
      apply Jump
      rw [qOuterTower_succ,mem_range_deriv (isNormal_veblenWith_zero (qOuterTower_normal c) (qOuterTower_pos c))]
      exact J
    obtain ⟨δ,D,i,I,W⟩ := last_level (qOuterTower_normal c) (qOuterTower_pos c) (T c Cd) N
    exact ⟨c,CA,δ,D,i,I,(congrFun (qOuterPlane_fun c δ) i).trans W⟩
  · exact (M.1 (q_outer_limit_membership L T)).elim

def nextLeadVertex : O := nextLead 0

theorem nextLeadVertex_lt : nextLeadVertex<nativeChainIndex 1 := by
  have B : nextLeadVertex<smallVeblenOrdinal := by
    change V F [2,0,0] 0<smallVeblenOrdinal
    apply V_lt_svo
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl)
      · exact (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self svo_isEps)
      · exact (one_lt_of_eps svo_isEps).pos
      · exact (one_lt_of_eps svo_isEps).pos
    · exact (one_lt_of_eps svo_isEps).pos
  rw [HeightChainUpper.host,towerID_eq_thetaSup]
  exact B.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem below_nextLead_vertex {R : Rows} (hR : presents (·≤2) false R) :
    CompleteBelow R nextLeadVertex := by
  refine assemble hR nextLeadVertex_lt.le ?_
  intro a B E Earlier
  have AH := B.trans nextLeadVertex_lt
  have N : a∉Set.range nextLead := by
    rintro ⟨i,I⟩
    have F : IsNormal nextLead := by rw [nextLead_deriv]; exact isNormal_deriv _
    exact B.not_ge ((F.monotone zero_le).trans_eq I)
  by_cases Z : HighHost R a
  · obtain ⟨c,C,δ,D,i,I,W⟩ := proper_outer_of_high_not_nextLead hR AH.le Z N
    rw [←W] at C D I Earlier AH ⊢
    rcases eq_zero_or_pos c with rfl|CP
    · have X : qOuterPlane 0 δ i=cubePhase δ i := by
        rw [qOuterPlane_fun,qOuterTower_zero,DotWilkenCubeInnerComplete.cubePhase_fun]
      rw [X] at AH D I Earlier ⊢
      exact cinner_agreement_of_earlier hR AH D I Earlier
    · exact q_outer_agreement_of_earlier hR CP AH C D I Earlier
  · exact all_lower_arity_wall_step hR AH E
      (fun M=>Z (cubeHost_high ((cube_overshoot_iff_next_family hR AH.le).2 M).1)) Earlier

#print axioms nextLead_iff
#print axioms proper_outer_of_high_not_nextLead
#print axioms below_nextLead_vertex
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterLeadingCut

