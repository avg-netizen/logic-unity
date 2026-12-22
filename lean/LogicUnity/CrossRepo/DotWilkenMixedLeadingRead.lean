import LogicUnity.CrossRepo.DotWilkenMixedLeadingGeometry

namespace LogicUnity.CrossRepo.DotWilkenMixedLeadingRead
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 rel1_between on_grid native_kappa_gt_one admissible_epsilon)
open AnswerCoreFirstChainThreshold
open DotWilkenHeight RnCarlsonRow2Recurrence RnKappaRecursion RnCarlsonRecurrence
open DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open RnCarlsonIncompressible
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenMixedLeadingGeometry
open DotWilkenBridgeEpsilonHullOrdinalOps
noncomputable section
set_option maxHeartbeats 8000000

theorem head_split {a i : O} (E : IsEps a) (L : ackExp a ≤ i) (U : i < headExp a a) :
    ∃ k,0 < k ∧ k < a ∧ ∃ c < a,∃ r < a,i=mixExp a k c+r := by
  have ap := (one_lt_of_eps E).pos
  have g := mul_pos ap ap
  let k := i/ackExp a
  let b := i%ackExp a
  have X : ackExp a*k+b=i := Ordinal.div_add_mod i (ackExp a)
  have KB : k < a := (mul_lt_mul_iff_right₀ g).1 (le_self_add.trans_lt (X.trans_lt U))
  have KP : 0 < k := by
    apply pos_iff_ne_zero.2
    intro J
    have B : b < ackExp a := Ordinal.mod_lt _ g.ne'
    rw [J,mul_zero,zero_add] at X
    exact B.not_ge (L.trans_eq X.symm)
  let c := b/a
  let r := b%a
  have B : b < ackExp a := Ordinal.mod_lt _ g.ne'
  have Y : a*c+r=b := Ordinal.div_add_mod b a
  have CB : c < a := (mul_lt_mul_iff_right₀ ap).1 (le_self_add.trans_lt (Y.trans_lt B))
  exact ⟨k,KP,KB,c,CB,r,Ordinal.mod_lt _ ap.ne',by rw [mixExp,headExp,add_assoc,Y,X]⟩

theorem raw_two_crossing_iff {a i : O} (E : IsEps a) (L : ackExp a ≤ i) (U : i < headExp a a) :
    rel1 a (a*i) (a*(i+2)) ↔ ∃ k,0 < k ∧ k < a ∧ i=headExp a k := by
  have ap := (one_lt_of_eps E).pos
  have Upper : a*(i+2)=a*i+a+a := by
    rw [show (2:O)=1+1 by norm_num,←add_assoc,mul_add_one,mul_add_one]
  constructor
  · intro H
    obtain ⟨k,Kp,K,c,C,r,R,X⟩ := head_split E L U
    rcases eq_zero_or_pos r with rfl|RP
    · rcases eq_zero_or_pos c with rfl|CP
      · refine ⟨k,Kp,K,?_⟩
        simpa only [mixExp,mul_zero,add_zero] using X
      · have Y : i=mixExp a k c := X.trans (add_zero _)
        rw [Upper,Y] at H
        have W := (raw_mixed_grid E Kp K CP C).2.2.2 H
        have N : a*mixExp a k c+a+logend c < a*mixExp a k c+a+a :=
          (add_lt_add_iff_left _).2 ((Wilken2021.logend_le_self c).trans_lt C)
        exact (N.not_ge (by simpa only [←add_assoc] using W)).elim
    · have W : rel1 a (a*(mixExp a k c+r)) (a*(mixExp a k c+r)+a+a) := by
        rwa [←X,←Upper]
      have Z := (mixed_positive_tail E Kp K C RP R).2 W
      exact ((((add_lt_add_iff_left _).2 ((Wilken2021.logend_le_self r).trans_lt R)).trans_le le_self_add).not_ge Z).elim
  · rintro ⟨k,Kp,K,rfl⟩
    rw [show a*(headExp a k+2)=a*headExp a k+a*2 by rw [mul_add]]
    have H := (raw_head_grid E Kp K).2.2.1
    exact rel1_between le_self_add ((add_le_add_iff_left _).2 le_self_add) H

theorem native_two_crossing_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ i : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (L : ackExp a ≤ i) (U : i < headExp a a)
    (Q : ξ ≤ muVal R a)
    (B : nuVal R a ξ+a*(i+2)∈blockJBar R a ξ) :
    R 1 (nuVal R a ξ+a*i) (nuVal R a ξ+a*(i+2)) ↔
      ∃ k,0 < k ∧ k < a ∧ i=headExp a k := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have IP : 0 < i := (mul_pos a1.pos a1.pos).trans_le L
  have B' : nuVal R a ξ+kappaVal R a*(i+2)+kappaVal R 0∈blockJBar R a ξ := by
    rw [K,kappaVal_zero hR,add_zero]; exact B
  have M := (native_grid_to_residual hR AA E Q (i:=i) (j:=i+2) IP
    (kappaVal_strictMono hR a1.pos AA) B').1
  rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero,K] at M
  exact M.trans (raw_two_crossing_iff E L U)

#print axioms raw_two_crossing_iff
#print axioms native_two_crossing_iff
end
end LogicUnity.CrossRepo.DotWilkenMixedLeadingRead
