import LogicUnity.CrossRepo.DotWilkenListPrefixChain

namespace LogicUnity.CrossRepo.DotWilkenListPrefixReadback
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenFiniteDegreeGrid DotWilkenDegreeExhaustDigits
open DotWilkenShiftedDegreeRaw DotWilkenShiftedDegreeCell DotWilkenShiftedDegreeReadback
open DotWilkenShiftedDegreeWord
open DotWilkenListPrefixBudget DotWilkenListPrefixChain
open DotWilkenListPrefixFirst DotWilkenListPrefixFirstMark
open DotWilkenAckermannEndpointExact (ackQ)
open DotWilkenAckermannEndpointRaw (DoubleGrid double_grid_read)
open DotWilkenQuaternaryCubeLocation (high_iff_cube_host)
open DotWilkenBridgeUniformRestartCore (phaseIndex)
open DotWilkenDegreeExhaustDetector (initial_two_steps)
open DotWilkenShiftedDegreeWord
open RnSerialCalibration (rows2_rows1)
open DotWilkenCompositeCoefficientWord
open DotWilkenBridgeEpsilonHullOrdinalOps
noncomputable section
set_option maxHeartbeats 12000000

theorem prefix_step_lt_degree {a p c : O} (E : IsEps a) {N d : ℕ}
    (PB : p < degreeFactor a (N+1)) (DN : d ≤ N) (CA : c < a) :
    shiftedExp a p d c < degreeFactor a (N+1) :=
  (isPrincipal_add_omega0_opow _) PB
    (((isNormal_mul_right (degree_factor_pos a d)).strictMono CA).trans_eq
      (degree_factor_succ E d).symm |>.trans_le (degree_factor_mono E (Nat.succ_le_succ DN)))

theorem initial_prefix_cube_cut {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ j q : O} {d : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (DT : 2 ≤ d) (Cut : phaseIndex a 0 ≤ muVal R a) (Q : ξ ≤ muVal R a)
    {w : List DotWilkenBridgeMixedCapWord.Tag} (N : w≠[]) (H : InitialPrefix R d w (nuVal R a ξ) j q) :
    ackQ a ≤ muVal R a := by
  obtain ⟨s,S,C,P,Rroot⟩ := H
  cases w with
  | nil => exact (N rfl).elim
  | cons v w =>
    obtain ⟨p,u,e,SP,RP,F0,UE,EQ,RE,Seeds,Rest⟩ := P
    obtain ⟨t2,T2,J⟩ := initial_two_steps DT F0
    obtain ⟨t1,T1,J,R2⟩ := J
    obtain ⟨p0,T0,J,R1⟩ := J
    obtain ⟨E0,R0⟩ := J
    subst p0
    have D : DoubleGrid R (nuVal R a ξ) t2 :=
      ⟨⟨s,p,t1,C,SP,T0,T1,R0,R1,(RnKappaIndex.laws hR).between RE
        (T0.trans T1).le (T2.trans UE),rows2_rows1 hR R2⟩,R2⟩
    exact ((high_iff_cube_host hR AH).1 (double_grid_read hR AH E Cut Q D)).2.2

theorem tail_words_read {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ q : O} {N : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (Cut : ackQ a ≤ muVal R a) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    {l : List Place} (N0 : l≠[]) (OK : DigitsOK a N l) (Tags : TagsOK R l)
    {p s j : O} (P : PrefixGrid a p N) (PC : p < degreeFactor a (N+1))
    (S : nuVal R a ξ+a*p ≤ s) (H : TailWords R (nuVal R a ξ) l s j q)
    (Small : muVal R a < (ω:O)^prefixValue a p (bumpLast l)) :
    (ω:O)^prefixValue a p l ≤ muVal R a ∧
      nuVal R a ξ+a*(prefixValue a p l+lastDegree l) ≤ j := by
  let x := nuVal R a ξ
  induction l generalizing p s with
  | nil => exact (N0 rfl).elim
  | cons v l IH =>
    obtain ⟨t,C,D⟩ := H
    obtain ⟨DP,DN,CP,CA⟩ := OK.2 v List.mem_cons_self
    obtain ⟨NW,WC,Desc,Rank,Seeds⟩ := Tags v List.mem_cons_self
    have Exps := DotWilkenLeadingInnerBase.marked_exponents WC CA
    have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
    have Ceil := (prefix_step_lt_degree E PC DN (Lim.add_one_lt CA)).le
    obtain ⟨L,Anchor⟩ := shifted_word_threshold hR AH E DP DN P CP CA Ceil Cut Q W
      NW Desc Rank Exps WC S C
    have FF := (isNormal_opow one_lt_omega0).monotone (bump_below_head_succ E (p:=p) OK)
    have A0 := Anchor (Small.trans_le FF)
    cases l with
    | nil =>
      obtain ⟨Eq,_⟩ := D
      rw [←Eq]
      exact ⟨L,A0⟩
    | cons u l =>
      let p' := shiftedExp a p v.degree v.coeff
      have P' := shifted_prefix E DP DN P CA
      have PC' := prefix_step_lt_degree E PC DN CA
      have S' : x+a*p' ≤ t := ((add_le_add_iff_left _).2 (mul_le_mul_right le_self_add _)).trans A0
      exact IH (List.cons_ne_nil _ _) (digit_tail OK) (tail_tags Tags) P' PC' S' D Small

theorem full_words_read {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ q j : O} {N : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (Cut : phaseIndex a 0 ≤ muVal R a) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    {v : Place} {l : List Place} (DT : 2 ≤ v.degree) (OK : DigitsOK a N (v::l)) (Tags : TagsOK R (v::l))
    (H : FullWords R (v::l) (nuVal R a ξ) j q) :
    (ω:O)^prefixValue a 0 (v::l) ≤ muVal R a ∧
      (muVal R a < (ω:O)^prefixValue a 0 (bumpLast (v::l))→
        nuVal R a ξ+a*(prefixValue a 0 (v::l)+lastDegree (v::l)) ≤ j) := by
  obtain ⟨t,C,D⟩ := H
  obtain ⟨DP,DN,CP,CA⟩ := OK.2 v List.mem_cons_self
  obtain ⟨NW,WC,Desc,Rank,Seeds⟩ := Tags v List.mem_cons_self
  have Exps := DotWilkenLeadingInnerBase.marked_exponents WC CA
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have PC := degree_factor_pos a (N+1)
  have Ceil := (prefix_step_lt_degree E PC DN (Lim.add_one_lt CA)).le
  obtain ⟨L,Anchor⟩ := initial_prefix_threshold hR AH E DT DN Ceil Cut Q W NW Desc Rank Exps WC CP CA C
  have Hsmall (Small : muVal R a < (ω:O)^prefixValue a 0 (bumpLast (v::l))) :
      (ω:O)^prefixValue a 0 (v::l) ≤ muVal R a ∧
        nuVal R a ξ+a*(prefixValue a 0 (v::l)+lastDegree (v::l)) ≤ j := by
    have FF := (isNormal_opow one_lt_omega0).monotone (bump_below_head_succ E (p:=0) OK)
    have A0 := Anchor (Small.trans_le FF)
    cases l with
    | nil =>
      obtain ⟨Eq,_⟩ := D
      rw [←Eq]
      exact ⟨L,A0⟩
    | cons u l =>
      let p' := shiftedExp a 0 v.degree v.coeff
      have P' := initial_prefix_grid E DT DN CP CA
      have PC' := prefix_step_lt_degree E PC DN CA
      have S' : nuVal R a ξ+a*p' ≤ t := ((add_le_add_iff_left _).2 (mul_le_mul_right le_self_add _)).trans A0
      have Cut' := initial_prefix_cube_cut hR AH E DT Cut Q NW C
      exact tail_words_read hR AH E Cut' Q W (List.cons_ne_nil _ _)
        (digit_tail OK) (tail_tags Tags) P' PC' S' D Small
  refine ⟨?_,fun S=>(Hsmall S).2⟩
  rcases lt_or_ge (muVal R a) ((ω:O)^prefixValue a 0 (bumpLast (v::l))) with S|S
  · exact (Hsmall S).1
  · exact ((isNormal_opow one_lt_omega0).monotone (bump_value_mono a 0 (v::l))).trans S

#print axioms full_words_read
end
end LogicUnity.CrossRepo.DotWilkenListPrefixReadback
