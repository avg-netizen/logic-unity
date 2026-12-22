import LogicUnity.CrossRepo.DotWilkenLeadOrderArithmetic

namespace LogicUnity.CrossRepo.DotWilkenLeadOrderLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnCarlsonRow2Recurrence RnKappaRecursion
open AnswerCoreFirstChainThreshold
open DotWilkenLeadingInnerMode DotWilkenLeadOrderClosed DotWilkenLeadOrderForward DotWilkenLeadOrderArithmetic
open DotWilkenMixedLeadingGeometry DotWilkenLeadingOuterPrefix
open DotWilkenCubeOuterRaw DotWilkenCubeOuterClosed
open DotWilkenCubeOuterArithmetic (qOuterTower qOuterPlane)
open DotWilkenCubeOuterLocation (q_outer_readback q_outer_tower_iff qOuterTower_zero)
open DotWilkenCubeOuterLeadingCut
open DotWilkenQuaternaryCubeArithmetic (cubeFamily)
open DotWilkenQuaternaryCubeLocation (high_iff_cube_family)
open DotWilkenAckermannFirstLocation (HighHost high_power_eq moving_exp_self)
open RnTernaryVeblen (F F_normal F_pos)
open DotWilkenPostLimitVertexForward (veblen_mode_next)
open DotWilkenAckermannEndpointRaw (ackExp)
open FiniteArityVeblen (Sec sec_props)
open LogicUnity.Lanes.AstraA6 (mem_range_finiteVeblen_leading leadingCoordinates finiteVeblen finiteVeblen_block)
open HeightThetaSvo hiding O
noncomputable section
set_option maxHeartbeats 11000000

theorem quart_outer_down {R : Rows} {k c d a : O} (H : LeadingOuterHost k c R a) (L : d ≤ c) :
    LeadingOuterHost k d R a := by
  obtain ⟨K2,KA,CA,AH,E,Q⟩ := H
  exact ⟨K2,KA,L.trans_lt CA,AH,E,((isNormal_opow one_lt_omega0).monotone
    ((add_le_add_iff_left _).2 (mul_le_mul_right L a))).trans Q⟩

theorem quart_outer_modes_below_successor {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c : O} (H : LeadingOuterHost k (c+1) R a)
    (Arith : ∀ δ < a,LeadingHost k c R δ a→a∈Set.range (veblenWith (quartOuter k c) δ)) :
    a∈Set.range (quartOuter k (c+1)) := by
  obtain ⟨K2,KA,CA,AH,E,Q⟩ := H
  have C := (lt_add_one c).trans CA
  have F (δ : O) (D : δ < a) : a∈Set.range (veblenWith (quartOuter k c) δ) :=
    Arith δ D ⟨K2,KA,C,D,AH,E,(leadingMode_next E D).le.trans Q⟩
  have M : a∈Set.range (veblenWith (quartOuter k c) a) := by
    apply (mem_range_veblenWith (quart_outer_normal k c) (one_lt_of_eps E).pos.ne').2
    intro δ D
    have J := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D
    exact (veblen_mode_next (quart_outer_normal k c) δ a).1 (F (δ+1) J)
  obtain ⟨i,I⟩ := M
  have N := isNormal_veblenWith_zero (quart_outer_normal k c) (quart_outer_pos k c)
  have P := (((isNormal_veblenWith (quart_outer_normal k c) a).monotone zero_le).trans_eq I).antisymm
    (N.strictMono.id_le a)
  rw [quart_outer_succ]
  exact (mem_range_deriv N).2 P

theorem quart_outer_readback {R : Rows} (hR : presents (· ≤ 2) false R) (k : O)
    (Base : ∀ a,LeadingOuterHost k 0 R a→a∈Set.range (quartBase k)) :
    ∀ c a : O,LeadingOuterHost k c R a→a∈Set.range (quartOuter k c) := by
  intro c
  induction c using Ordinal.lt_wf.induction with
  | h c IH =>
    intro a H
    rcases Ordinal.zero_or_succ_or_isSuccLimit c with rfl|⟨d,rfl⟩|L
    · rw [quart_outer_zero]
      exact Base a H
    · rw [Order.succ_eq_add_one] at H ⊢
      apply quart_outer_modes_below_successor hR H
      intro δ D J
      apply leading_arithmetic_forward hR (nativeChainIndex_lt_A 1) (quart_outer_normal k d)
        ?_ δ a J.2.2.2.2.1 J
      intro b B U
      exact IH d (lt_add_one d) b ((leading_base_iff hR).1 U)
    · rw [quartOuter,Sec,mem_range_finiteVeblen_leading 0 (quart_base_normal k)
        (quart_base_pos k) L.pos.ne']
      intro d D
      have T : a∈Set.range (quartOuter k (d+1)) :=
        IH (d+1) (L.add_one_lt D) a (quart_outer_down H (L.add_one_lt D).le)
      rw [quart_outer_succ,mem_range_deriv (isNormal_veblenWith_zero (quart_outer_normal k d)
        (quart_outer_pos k d))] at T
      simpa [quartOuter,Sec,leadingCoordinates,finiteVeblen] using T

theorem one_outer_readback {R : Rows} (hR : presents (· ≤ 2) false R)
    {a c : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (CA : c < a)
    (Q : (ω:O)^mixExp a 1 c ≤ muVal R a) : a∈Set.range (quartOuter 1 c) := by
  rw [quart_outer_one]
  have C : mixExp a 1 c=outerExp a c := by simp [mixExp,headExp,outerExp]
  rw [C] at Q
  rcases eq_zero_or_pos c with rfl|CP
  · rw [qOuterTower_zero]
    apply (high_iff_cube_family hR AH).1
    exact ⟨AH,E,by simpa only [outerExp,mul_zero,add_zero,ackExp,←moving_exp_self E,high_power_eq E] using Q⟩
  · exact q_outer_readback hR c a ⟨CP,CA,AH,E,Q⟩

theorem quart_head_readback {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ k a : O,LeadingOuterHost k 0 R a→a∈Set.range (quartBase k) := by
  intro k
  induction k using Ordinal.lt_wf.induction with
  | h k IH =>
    intro a H
    obtain ⟨K2,KA,_,AH,E,Q⟩ := H
    have ap := (one_lt_of_eps E).pos
    have Pos : 0 < k := (by norm_num : (0:O) < 2).trans_le K2
    have Q : (ω:O)^headExp a k ≤ muVal R a := by simpa only [mixExp,mul_zero,add_zero] using Q
    rcases Ordinal.zero_or_succ_or_isSuccLimit k with rfl|⟨d,rfl⟩|L
    · exact (lt_irrefl _ Pos).elim
    · rw [Order.succ_eq_add_one] at KA Q ⊢
      have D : d < a := (lt_add_one d).trans KA
      have D1 : (1:O) ≤ d := by
        by_contra! N
        have Z : d=0 := (lt_one_iff_zero).1 N
        rw [Z,Order.succ_eq_add_one,zero_add] at K2
        exact (by norm_num : ¬(2:O) ≤ 1) K2
      have F (c : O) (C : c < a) : quartOuter d c 0 ≤ a := by
        have J : (ω:O)^mixExp a d c ≤ muVal R a :=
          ((isNormal_opow one_lt_omega0).strictMono (mix_lt_next_head E C)).le.trans Q
        have W : a∈Set.range (quartOuter d c) := by
          rcases D1.lt_or_eq with K|Eq
          · have D2 : (2:O) ≤ d := by
              rw [show (2:O)=1+1 by norm_num]
              exact add_one_le_of_lt K
            apply quart_outer_readback hR d (IH d (by rw [Order.succ_eq_add_one]; exact lt_add_one d)) c a
            exact ⟨D2,D,C,AH,E,J⟩
          · rw [←Eq] at J ⊢
            exact one_outer_readback hR AH E C J
        obtain ⟨i,I⟩ := W
        exact ((quart_outer_normal d c).monotone zero_le).trans_eq I
      have N : IsNormal (fun c=>quartOuter d c 0) := RnSmallVeblenOrdinal.sec_diag_normal 1 (quart_base_normal d) (quart_base_pos d)
      have S : quartOuter d a 0 ≤ a := by
        change (fun c=>quartOuter d c 0) a ≤ a
        calc
          _ = _ := N.apply_of_isSuccLimit (NativeMuFirstLevel.eps_limit E ap)
          _ ≤ _ := Ordinal.iSup_le fun c=>F c.1 c.2
      rw [quart_base_succ,mem_range_deriv N]
      exact S.antisymm (N.strictMono.id_le a)
    · rw [quartBase,Sec,mem_range_finiteVeblen_leading 1 F_normal F_pos Pos.ne']
      intro d D
      have Db := L.add_one_lt D
      have T : a∈Set.range (quartBase (d+1)) := by
        have M : (ω:O)^headExp a (d+1) ≤ muVal R a :=
          ((isNormal_opow one_lt_omega0).monotone (mul_le_mul_right Db.le _)).trans Q
        rcases eq_zero_or_pos d with rfl|DP
        · rw [zero_add]
          rw [zero_add] at M
          rw [←quart_outer_zero]
          apply one_outer_readback hR AH E ap
          simpa only [mixExp,mul_zero,add_zero] using M
        · have K : (2:O) ≤ d+1 := by
            rw [show (2:O)=1+1 by norm_num]
            exact add_le_add_left (one_le_iff_pos.2 DP) 1
          exact IH (d+1) Db a ⟨K,Db.trans KA,ap,AH,E,by simpa only [mixExp,mul_zero,add_zero] using M⟩
      have N : IsNormal (fun c=>quartOuter d c 0) :=
        RnSmallVeblenOrdinal.sec_diag_normal 1 (quart_base_normal d) (quart_base_pos d)
      rw [quart_base_succ,mem_range_deriv N] at T
      rw [finiteVeblen_block 1 F d (leadingCoordinates 1 a)]
      exact T

theorem quart_native_phase_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c δ : O} (H : a ≤ nativeChainIndex 1) (K2 : (2:O) ≤ k) (K : k < a) (C : c < a) (D : δ < a) :
    LeadingHost k c R δ a ↔ a∈Set.range (quartPhase k c δ) := by
  refine ⟨?_,?_⟩
  · intro J
    rw [quart_phase_fun]
    apply leading_arithmetic_forward hR (nativeChainIndex_lt_A 1) (quart_outer_normal k c)
      ?_ δ a H J
    intro b B U
    exact quart_outer_readback hR k (quart_head_readback hR k) c b ((leading_base_iff hR).1 U)
  · rintro ⟨i,rfl⟩
    exact quart_admitted hR K2 H K C D

#print axioms quart_head_readback
#print axioms quart_native_phase_iff
end
end LogicUnity.CrossRepo.DotWilkenLeadOrderLocation
