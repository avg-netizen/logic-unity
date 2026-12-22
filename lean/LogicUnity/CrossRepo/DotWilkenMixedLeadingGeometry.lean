import LogicUnity.CrossRepo.DotWilkenMixedLeadingWidth

namespace LogicUnity.CrossRepo.DotWilkenMixedLeadingGeometry
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1)
open DotWilkenHeight RnCarlsonRow2Recurrence
open DotWilkenFiniteDegreeGrid DotWilkenMixedLeadingAppend DotWilkenMixedLeadingTail DotWilkenMixedLeadingWidth
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenBridgeRelativeWallAdd
open RelativeKappaWallRecurrence
open DotWilkenBridgeRankedCapRaw (ReachWall)
open DotWilkenCubeOuterTail (tailGrid tailExp)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 7500000

def headExp (a k : O) : O := ackExp a*k
def mixExp (a k c : O) : O := headExp a k+a*c

theorem head_lt_next {a k : O} (K : k < a) : headExp a k < nextEps a := by
  have N := nextEps_isEps a
  have L := lt_nextEps a
  exact (epsMult₁₉ N).1 ((epsMult₁₉ N).1 L L) (K.trans L)

theorem mix_lt_next {a k c : O} (K : k < a) (C : c < a) : mixExp a k c < nextEps a :=
  (principal_of_eps (nextEps_isEps a)) (head_lt_next K)
    ((epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (C.trans (lt_nextEps a)))

theorem head_above {a k : O} (K : 0 < k) : ackExp a ≤ headExp a k :=
  (mul_one _).symm.trans_le (mul_le_mul_right (one_le_iff_pos.2 K) _)

theorem head_limit {a k : O} (E : IsEps a) (K : 0 < k) : IsSuccLimit (headExp a k) :=
  Ordinal.isSuccLimit_mul_left (Ordinal.isSuccLimit_mul_left
    (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos) (one_lt_of_eps E).pos) K

theorem raw_head_grid {a k : O} (E : IsEps a) (Kp : 0 < k) (K : k < a) :
    let g := a*headExp a k
    relKappa a g=g ∧ relativeWallIndex a g=g+(a*2+logend k) ∧
      ReachWall (rel1 a) g (g+(a*2+logend k)) := by
  have L := degree_grid_exact E (show 0 < (2:ℕ) by decide) Kp K
  have G : degreeGrid a 2 k=a*headExp a k := by
    rw [degreeGrid,degreeFactor,show (↑(2:ℕ):O)=2 by norm_num,Ordinal.mul_two a,
      opow_add,E,headExp,ackExp]
  simpa only [G,Nat.cast_two] using L

theorem raw_mixed_grid {a k c : O} (E : IsEps a) (Kp : 0 < k) (K : k < a)
    (CP : 0 < c) (C : c < a) :
    let g := a*mixExp a k c
    relKappa a g=g ∧ relativeWallIndex a g=g+(a+logend c) ∧
      ReachWall (rel1 a) g (g+(a+logend c)) := by
  have E1 : degreeFactor a 1=a := by rw [degreeFactor,Nat.cast_one,mul_one,E]
  have G : shiftedGrid a (headExp a k) 1 c=a*mixExp a k c := by
    rw [shiftedGrid,E1,mixExp]
  have H : a*2+logend k < a*degreeFactor a 1 := by
    rw [E1]
    simpa only [Nat.cast_two] using small_mul_nat_tail E ((Wilken2021.logend_le_self k).trans_lt K) 2
  have W := raw_shifted_grid E (show 0 < (1:ℕ) by decide) CP C (head_lt_next K)
    (raw_head_grid E Kp K).2.1.le H
  simpa only [G,Nat.cast_one,mul_one] using W

theorem head_or_mixed_wall {a k c : O} (E : IsEps a) (Kp : 0 < k) (K : k < a) (C : c < a) :
    let p := mixExp a k c
    let m : ℕ := if c=0 then 1 else 0
    let ρ := logend (if c=0 then k else c)
    IsSuccLimit p ∧ ρ < a ∧ relativeWallIndex a (a*p)=a*(p+↑(m+1))+ρ := by
  dsimp only
  rcases eq_zero_or_pos c with rfl|CP
  · have X : mixExp a k 0=headExp a k := by rw [mixExp,mul_zero,add_zero]
    refine ⟨X.symm ▸ head_limit E Kp,by simpa using (Wilken2021.logend_le_self k).trans_lt K,?_⟩
    rw [X,(raw_head_grid E Kp K).2.1]
    simp [mul_add,add_assoc]
  · refine ⟨by exact isSuccLimit_add _ (Ordinal.isSuccLimit_mul_left
      (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos) CP),
      by simpa only [if_neg CP.ne'] using (Wilken2021.logend_le_self c).trans_lt C,?_⟩
    rw [(raw_mixed_grid E Kp K CP C).2.1]
    simp only [if_neg CP.ne',Nat.reduceAdd,Nat.cast_one,mul_add_one,add_assoc]

theorem mixed_nonterminal {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c r : O} (AA : a < A) (E : IsEps a) (Kp : 0 < k) (K : k < a) (C : c < a) (RB : r < a)
    (Q : (ω:O)^(mixExp a k c+r) < muVal R a) :
    powerCap R a (mixExp a k c+r)=a*(widthIndex (mixExp a k c) (if c=0 then 1 else 0)
      (logend (if c=0 then k else c)) r+1) := by
  obtain ⟨L,T,W⟩ := head_or_mixed_wall E Kp K C
  exact finite_cell_nonterminal hR AA E ((head_above Kp).trans le_self_add) (mix_lt_next K C) L _ T W r RB Q

theorem mixed_terminal {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c r : O} (AA : a < A) (E : IsEps a) (Kp : 0 < k) (K : k < a) (C : c < a) (RB : r < a)
    (Q : (ω:O)^(mixExp a k c+r)=muVal R a) :
    let p := mixExp a k c
    let z := widthIndex p (if c=0 then 1 else 0) (logend (if c=0 then k else c)) r
    a*z+widthResid (logend (if c=0 then k else c)) r ≤ terminalCap R a (p+r) ∧
      terminalCap R a (p+r) < a*(z+1) := by
  obtain ⟨L,T,W⟩ := head_or_mixed_wall E Kp K C
  exact finite_cell_terminal_bounds hR AA E ((head_above Kp).trans le_self_add) (mix_lt_next K C) L _ T W RB Q.symm

theorem mixed_positive_tail {a k c r : O} (E : IsEps a) (Kp : 0 < k) (K : k < a)
    (C : c < a) (RP : 0 < r) (RB : r < a) :
    ReachWall (rel1 a) (a*(mixExp a k c+r)) (a*(mixExp a k c+r)+logend r) := by
  let p := mixExp a k c
  let m : ℕ := if c=0 then 1 else 0
  let ρ := logend (if c=0 then k else c)
  obtain ⟨L,T,W⟩ := head_or_mixed_wall E Kp K C
  obtain ⟨v,V⟩ := exists_add_of_le ((show ackExp a ≤ p from (head_above Kp).trans le_self_add))
  have VN : v < nextEps a := le_add_self.trans_lt (V.symm.trans_lt (mix_lt_next K C))
  have Start : relativeWallIndex a (tailGrid a v) ≤ tailGrid a v+a*(↑(m+2):O) := by
    change relativeWallIndex a (a*(ackExp a+v)) ≤ a*(ackExp a+v)+a*(↑(m+2):O)
    have S : (↑(m+2):O)=↑(m+1)+1 := Nat.cast_succ (m+1)
    rw [←V,W,S,←mul_add,←add_assoc,mul_add_one]
    exact (add_le_add_iff_left _).2 T.le
  have H := finite_tail_reach E (n:=m+2) (by omega) VN Start RP RB
  simpa only [tailGrid,tailExp,←add_assoc,←V] using H

#print axioms raw_mixed_grid
#print axioms mixed_nonterminal
#print axioms mixed_terminal
#print axioms mixed_positive_tail
end
end LogicUnity.CrossRepo.DotWilkenMixedLeadingGeometry
