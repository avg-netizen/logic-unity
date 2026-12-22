import LogicUnity.CrossRepo.DotWilkenMixedLeadingRead

namespace LogicUnity.CrossRepo.DotWilkenMixedLeadingBound
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnCarlsonRow2Recurrence RnKappaRecursion RnCarlsonIncompressible
open AnswerCoreFirstChainThreshold
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ ack_cap_previous)
open DotWilkenMixedLeadingGeometry DotWilkenMixedLeadingRead DotWilkenMixedLeadingWidth
open DotWilkenCubeOuterBound (cOuter_nonterminal_width)
open DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeNativeCellFold
noncomputable section
set_option maxHeartbeats 8000000

theorem next_head_split {a k i : O} (E : IsEps a) (K : k < a)
    (L : ackExp a ≤ i) (U : i < headExp a k) :
    ∃ b,0 < b ∧ b < k ∧ ∃ c < a,∃ r < a,i=mixExp a b c+r := by
  have ap := (one_lt_of_eps E).pos
  have N := isNormal_mul_right (mul_pos ap ap)
  obtain ⟨b,Bp,B,c,C,r,R,X⟩ := head_split E L (U.trans (N.strictMono K))
  have H : headExp a b ≤ i := X ▸ (le_self_add.trans le_self_add)
  exact ⟨b,Bp,N.strictMono.lt_iff_lt.1 (H.trans_lt U),c,C,r,R,X⟩

theorem width_inside_head {a b c r : O} (E : IsEps a) (C : c < a) (R : r < a) :
    widthIndex (mixExp a b c) (if c=0 then 1 else 0) (logend (if c=0 then b else c)) r+1 <
      headExp a (b+1) := by
  let m : ℕ := if c=0 then 1 else 0
  let ρ := logend (if c=0 then b else c)
  let d : O := if r < ω then (m:O)+(if 0 < ρ then 1 else 0) else 0
  have D : d < a := by
    have L : d ≤ 2 := by
      unfold d m
      split
      · split <;> split <;> norm_num
      · norm_num
    exact L.trans_lt ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E))
  have ap := (one_lt_of_eps E).pos
  have Lim := NativeMuFirstLevel.eps_limit E ap
  have W := Lim.add_one_lt ((principal_of_eps E) D R)
  have T : a*c+(d+r+1) < ackExp a := by
    calc
      _ < a*c+a := (add_lt_add_iff_left _).2 W
      _ = a*(c+1) := (mul_add_one _ _).symm
      _ < _ := (isNormal_mul_right ap).strictMono (Lim.add_one_lt C)
  change mixExp a b c+d+r+1 < headExp a (b+1)
  rw [mixExp,headExp,headExp,mul_add_one,add_assoc,add_assoc,add_assoc]
  exact (add_lt_add_iff_left _).2 (by simpa only [add_assoc] using T)

theorem width_below_head {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k e : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (K2 : (2:O) ≤ k) (K : k < a)
    (Low : ackQ a ≤ muVal R a) (U : e < headExp a k)
    (NT : (ω:O)^e < muVal R a) :
    powerCap R a e ≤ a*headExp a k := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have ap := (one_lt_of_eps E).pos
  rcases lt_or_ge e (ackExp a) with L|L
  · have Q : (ω:O)^ackExp a < muVal R a :=
      ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le Low
    have P := ((powerCap_strict hR AA E L Q).le.trans_eq (ack_cap_previous hR AA E Low))
    have Z : ackExp a+2 < ackExp a+ackExp a := (add_lt_add_iff_left _).2
      (((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)).trans_le
        ((mul_one a).symm.trans_le (mul_le_mul_right (one_lt_of_eps E).le a)))
    have V : ackExp a+2 ≤ headExp a k :=
      Z.le.trans ((Ordinal.mul_two (ackExp a)).symm.trans_le (mul_le_mul_right K2 _))
    exact P.trans (mul_le_mul_right V a)
  · obtain ⟨b,BP,BC,c,C,r,R,X⟩ := next_head_split E K L U
    rw [X] at NT ⊢
    rw [mixed_nonterminal hR AA E BP (BC.trans K) C R NT]
    exact mul_le_mul_right ((width_inside_head E C R).le.trans
      (mul_le_mul_right (add_one_le_of_lt BC) _)) a
theorem native_grid_before_head {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k ξ p j : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (K2 : (2:O) ≤ k) (C : k < a)
    (Low : ackQ a ≤ muVal R a) (Small : muVal R a < (ω:O)^headExp a k)
    (Q : ξ ≤ muVal R a) (B : p∈blockJBar R a ξ) (J : p=nuVal R a ξ+kappaVal R a*j) :
    j < headExp a k := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨u,_,M⟩ := muVal_exists_opow hR AA E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have U : u < headExp a k := F.lt_iff_lt.1 (M.symm.trans_lt Small)
  have G : ackExp a+1 ≤ u := F.le_iff_le.1 (Low.trans_eq M)
  have Ap := a1.pos
  rcases Q.lt_or_eq with NT|T
  · have W : nuWidth R a ξ ≤ a*headExp a k := by
      rcases eq_zero_or_pos ξ with rfl|XP
      · have L := nuWidth_endpoint hR AA E NT
        rw [nuVal_succ_eq_lh2_add_kappa hR a1 AA ai NT,lh2_nuVal_zero hR a1 AA ai] at L
        rw [nuVal_zero hR a1 AA ai] at L
        have W0 := add_left_cancel L
        rw [W0,K]
        have P : 0 < k := (by norm_num : (0:O) < 2).trans_le K2
        simpa only [mul_one,headExp] using mul_le_mul_right
          (one_le_iff_pos.2 (mul_pos (mul_pos Ap Ap) P : 0 < headExp a k)) a
      obtain ⟨e,F0,W⟩ := cOuter_nonterminal_width hR AH E NT XP
      have eU : e < u := F.lt_iff_lt.1 ((F0.trans_lt NT).trans_eq M)
      exact W.trans_le (width_below_head hR AH E K2 C Low (eU.trans U) (F0.trans_lt NT))
    rw [blockJBar,if_pos NT,←nuWidth_endpoint hR AA E NT,J,K] at B
    exact (mul_lt_mul_iff_right₀ Ap).1
      ((add_lt_add_iff_left _).1 (B.2.trans_le ((add_le_add_iff_left _).2 W)))
  obtain ⟨b,BP,BC,c,CA,r,RA,X⟩ := next_head_split E C (le_self_add.trans G) U
  have P : liftChart R a (nuVal R a ξ) (a*j)=p := by
    rw [←add_zero (a*j),lift_mul_add Ap,kappaVal_zero hR,add_zero,J]
  have W := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2
  have L := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (P.trans_le W)
  change a*j ≤ lowerChart R a (nuVal R a ξ) (lhVal a) at L
  rw [T,M] at L
  change a*j ≤ terminalCap R a u at L
  rw [X] at L
  have HB := (mixed_terminal hR AA E BP (BC.trans C) CA RA
    ((congrArg ((ω:O)^·) X).symm.trans M.symm)).2
  have MID := (mul_lt_mul_iff_right₀ Ap).1 (L.trans_lt HB)
  exact (MID.trans (width_inside_head E CA RA)).trans_le (mul_le_mul_right (add_one_le_of_lt BC) _)

#print axioms width_below_head
#print axioms native_grid_before_head

end
end LogicUnity.CrossRepo.DotWilkenMixedLeadingBound
