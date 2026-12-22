import LogicUnity.CrossRepo.DotWilkenQuartExactCut

namespace LogicUnity.CrossRepo.DotWilkenQuartExactCoverage
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenLeadOrderArithmetic DotWilkenLeadOrderLocation
open DotWilkenQuartExactComparison DotWilkenQuartExactCut
open DotWilkenAckermannFirstLocation (HighHost)
open DotWilkenQuaternaryCubeLocation (high_iff_cube_family)
open DotWilkenQuaternaryCubeRank (cubeHost_high)
open DotWilkenQuaternaryCubeComplete (cube_overshoot_iff_next_family)
open DotWilkenQuaternaryIntervalRepair (cubePhase)
open DotWilkenQuaternaryIntervalComplete (all_lower_arity_wall_step)
open DotWilkenCubeInnerComplete (cubePhase_fun cinner_agreement_of_earlier)
open DotWilkenCubeOuterArithmetic (qOuterPlane qOuterPlane_fun)
open DotWilkenCubeOuterLocation (qOuterTower_zero)
open DotWilkenCubeOuterComplete (q_outer_agreement_of_earlier)
open RnTernaryVeblen (F F_normal F_pos)
open FiniteArityVeblen (Sec sec_zero)
open LogicUnity.Lanes.AstraA6 (mem_range_finiteVeblen_leading leadingCoordinates finiteVeblen finiteVeblen_block)
open WilkenInterval (CompleteBelow assemble last_level)
open WilkenLocation (Agreement ExactWall)
noncomputable section
set_option maxHeartbeats 10000000

theorem quart_base_limit_membership {a d : O} (L : IsSuccLimit d)
    (H : ∀ k < d,a∈Set.range (quartBase k)) : a∈Set.range (quartBase d) := by
  rw [quartBase,Sec,mem_range_finiteVeblen_leading 1 F_normal F_pos L.pos.ne']
  intro k K
  have P := H (k+1) (L.add_one_lt K)
  have N : IsNormal (fun c=>quartOuter k c 0) :=
    RnSmallVeblenOrdinal.sec_diag_normal 1 (quart_base_normal k) (quart_base_pos k)
  rw [quart_base_succ,mem_range_deriv N] at P
  rw [finiteVeblen_block 1 F k (leadingCoordinates 1 a)]
  exact P

theorem quart_outer_limit_membership {a k d : O} (L : IsSuccLimit d)
    (H : ∀ c < d,a∈Set.range (quartOuter k c)) : a∈Set.range (quartOuter k d) := by
  rw [quartOuter,Sec,mem_range_finiteVeblen_leading 0 (quart_base_normal k)
    (quart_base_pos k) L.pos.ne']
  intro c C
  have P := H (c+1) (L.add_one_lt C)
  rw [quart_outer_succ,mem_range_deriv (isNormal_veblenWith_zero (quart_outer_normal k c)
    (quart_outer_pos k c))] at P
  simpa [quartOuter,Sec,leadingCoordinates,finiteVeblen] using P

theorem proper_quart_leading {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (AH : a ≤ nativeChainIndex 1) (High : HighHost R a) (D : a∉Set.range nextArity) :
    ∃ k,0 < k ∧ k < a ∧ a∈Set.range (quartBase k) ∧ a∉Set.range (quartBase (k+1)) := by
  have E := High.2.1
  have A := (one_lt_of_eps E).pos
  have Y : a∉Set.range (quartBase a) := by
    rintro ⟨i,I⟩
    have P := ((quart_base_normal a).monotone zero_le).trans_eq I
    exact D (by rw [nextArity_deriv,mem_range_deriv quart_diag_normal]; exact P.antisymm (quart_diag_normal.strictMono.id_le a))
  let S := {k : O | a∉Set.range (quartBase k)}
  let d := sInf S
  have M : IsLeast S d := isLeast_csInf ⟨a,Y⟩
  have DA : d ≤ a := M.2 Y
  have T (k) (L : k < d) : a∈Set.range (quartBase k) :=
    Classical.byContradiction (fun X=>L.not_ge (M.2 X))
  have Z : d≠0 := by
    intro Eq
    have P : a∈Set.range (quartBase d) := by
      rw [Eq,quartBase,sec_zero 2 F_normal F_pos]
      exact ⟨a,E⟩
    exact M.1 P
  rcases Ordinal.zero_or_succ_or_isSuccLimit d with Q0|⟨k,X⟩|L
  · exact (Z Q0).elim
  · have Kd := (Order.lt_succ k).trans_eq X
    have KA := Kd.trans_le DA
    have Jump : a∉Set.range (quartBase (k+1)) := by
      rw [←Order.succ_eq_add_one,X]
      exact M.1
    have KP : 0 < k := by
      apply pos_iff_ne_zero.2
      intro J
      apply Jump
      rw [J,zero_add,quart_base_one]
      exact (high_iff_cube_family hR AH).1 High
    exact ⟨k,KP,KA,T k Kd,Jump⟩
  · exact (M.1 (quart_base_limit_membership L T)).elim

theorem proper_quart_tail {a k : O} (A : 0 < a)
    (D : a∈Set.range (quartBase k)) (N : a∉Set.range (quartBase (k+1))) :
    ∃ c < a,∃ δ < a,∃ i < a,quartPhase k c δ i=a := by
  have Fn : IsNormal (fun c=>quartOuter k c 0) :=
    RnSmallVeblenOrdinal.sec_diag_normal 1 (quart_base_normal k) (quart_base_pos k)
  have Y : a∉Set.range (quartOuter k a) := by
    rintro ⟨i,I⟩
    have P := ((quart_outer_normal k a).monotone zero_le).trans_eq I
    exact N (by rw [quart_base_succ,mem_range_deriv Fn]; exact P.antisymm (Fn.strictMono.id_le a))
  let S := {c : O | a∉Set.range (quartOuter k c)}
  let d := sInf S
  have M : IsLeast S d := isLeast_csInf ⟨a,Y⟩
  have DA : d ≤ a := M.2 Y
  have T (c) (L : c < d) : a∈Set.range (quartOuter k c) :=
    Classical.byContradiction (fun X=>L.not_ge (M.2 X))
  have Z : d≠0 := by
    intro Eq
    have P : a∈Set.range (quartOuter k d) := by rwa [Eq,quart_outer_zero]
    exact M.1 P
  rcases Ordinal.zero_or_succ_or_isSuccLimit d with Q0|⟨c,X⟩|L
  · exact (Z Q0).elim
  · have Cd := (Order.lt_succ c).trans_eq X
    have CA := Cd.trans_le DA
    have Jump : a∉Set.range (quartOuter k (c+1)) := by
      rw [←Order.succ_eq_add_one,X]
      exact M.1
    have F : veblenWith (quartOuter k c) a 0≠a := by
      intro J
      apply Jump
      rw [quart_outer_succ,mem_range_deriv (isNormal_veblenWith_zero (quart_outer_normal k c) (quart_outer_pos k c))]
      exact J
    obtain ⟨δ,D,i,I,W⟩ := last_level (quart_outer_normal k c) (quart_outer_pos k c) (T c Cd) F
    exact ⟨c,CA,δ,D,i,I,(congrFun (quart_phase_fun k c δ) i).trans W⟩
  · exact (M.1 (quart_outer_limit_membership L T)).elim

theorem below_nextArity_vertex {R : Rows} (hR : presents (· ≤ 2) false R) :
    CompleteBelow R nextArityVertex := by
  refine assemble hR nextArity_vertex_lt.le ?_
  intro a B E Earlier
  have AH := B.trans nextArity_vertex_lt
  have N : a∉Set.range nextArity := by
    rintro ⟨i,I⟩
    have F : IsNormal nextArity := by rw [nextArity_deriv]; exact isNormal_deriv _
    exact B.not_ge ((F.monotone zero_le).trans_eq I)
  by_cases Z : HighHost R a
  · obtain ⟨k,KP,K,F,G⟩ := proper_quart_leading hR AH.le Z N
    obtain ⟨c,C,δ,D,i,I,W⟩ := proper_quart_tail (one_lt_of_eps E).pos F G
    rw [←W] at K C D I Earlier AH ⊢
    rcases (one_le_iff_pos.2 KP).lt_or_eq with P|P
    · have T : (2:O) ≤ k := by
        rw [show (2:O)=1+1 by norm_num]
        exact add_one_le_of_lt P
      exact quart_agreement_of_earlier hR T AH K C D I Earlier
    · rw [←P,quart_phase_one] at AH D I Earlier C ⊢
      rcases eq_zero_or_pos c with rfl|CP
      · have X : qOuterPlane 0 δ i=cubePhase δ i := by
          rw [qOuterPlane_fun,qOuterTower_zero,cubePhase_fun]
        rw [X] at AH D I Earlier ⊢
        exact cinner_agreement_of_earlier hR AH D I Earlier
      · exact q_outer_agreement_of_earlier hR CP AH C D I Earlier
  · exact all_lower_arity_wall_step hR AH E
      (fun M=>Z (cubeHost_high ((cube_overshoot_iff_next_family hR AH.le).2 M).1)) Earlier

#print axioms proper_quart_leading
#print axioms proper_quart_tail
#print axioms below_nextArity_vertex
end
end LogicUnity.CrossRepo.DotWilkenQuartExactCoverage
