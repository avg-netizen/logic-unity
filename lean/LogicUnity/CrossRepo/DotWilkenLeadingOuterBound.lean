import LogicUnity.CrossRepo.DotWilkenLeadingWordNormalize

namespace LogicUnity.CrossRepo.DotWilkenLeadingOuterBound
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnCarlsonRow2Recurrence RnKappaRecursion RnCarlsonIncompressible
open AnswerCoreFirstChainThreshold
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ)
open DotWilkenMixedLeadingGeometry DotWilkenMixedLeadingWidth DotWilkenMixedLeadingBound
open DotWilkenCubeOuterBound (cOuter_nonterminal_width)
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeEpsilonHullOrdinalOps
noncomputable section
set_option maxHeartbeats 8000000

theorem split_mixed_coefficient {a k c i : O} (P : 0 < a) (L : headExp a k ≤ i) (U : i < mixExp a k c) :
    ∃ b < c,∃ r < a,i=mixExp a k b+r := by
  obtain ⟨x,X⟩ := exists_add_of_le L
  have XL : x < a*c := (add_lt_add_iff_left _).1 (X.symm.trans_lt U)
  let b := x/a
  let r := x%a
  have Q : a*b+r=x := Ordinal.div_add_mod x a
  have BC : b < c := (mul_lt_mul_iff_right₀ P).1
    (le_self_add.trans_lt (Q.trans_lt XL))
  exact ⟨b,BC,r,Ordinal.mod_lt _ P.ne',by rw [X,mixExp,add_assoc,Q]⟩

theorem width_inside_mixed {a k b r : O} (E : IsEps a) (R : r < a) :
    widthIndex (mixExp a k b) (if b=0 then 1 else 0) (logend (if b=0 then k else b)) r+1 <
      mixExp a k (b+1) := by
  let m : ℕ := if b=0 then 1 else 0
  let ρ := logend (if b=0 then k else b)
  let d : O := if r < ω then (m:O)+(if 0 < ρ then 1 else 0) else 0
  have D : d < a := by
    have L : d ≤ 2 := by
      unfold d m
      split
      · split <;> split <;> norm_num
      · norm_num
    exact L.trans_lt ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E))
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have W := Lim.add_one_lt ((principal_of_eps E) D R)
  change mixExp a k b+d+r+1 < mixExp a k (b+1)
  simp only [mixExp,mul_add_one,add_assoc]
  exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (by simpa only [add_assoc] using W))

theorem mix_width_before {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c e : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (K2 : (2:O) ≤ k)
    (K : k < a) (C : c < a) (Low : ackQ a ≤ muVal R a)
    (U : e < mixExp a k c) (NT : (ω:O)^e < muVal R a) :
    powerCap R a e ≤ a*mixExp a k c := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have ap := (one_lt_of_eps E).pos
  rcases lt_or_ge e (headExp a k) with B|B
  · exact (width_below_head hR AH E K2 K Low B NT).trans (mul_le_mul_right le_self_add _)
  · obtain ⟨b,BC,r,R,X⟩ := split_mixed_coefficient ap B U
    have KP : 0 < k := (by norm_num : (0:O) < 2).trans_le K2
    rw [X] at NT ⊢
    rw [mixed_nonterminal hR AA E KP K (BC.trans C) R NT]
    exact mul_le_mul_right ((width_inside_mixed E R).le.trans
      ((add_le_add_iff_left _).2 (mul_le_mul_right (add_one_le_of_lt BC) a))) a

theorem native_grid_before_mixed {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c ξ p j : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (K2 : (2:O) ≤ k)
    (K : k < a) (C : c < a) (Low : ackQ a ≤ muVal R a)
    (Head : (ω:O)^headExp a k ≤ muVal R a) (Small : muVal R a < (ω:O)^mixExp a k c)
    (Q : ξ ≤ muVal R a) (B : p∈blockJBar R a ξ) (J : p=nuVal R a ξ+kappaVal R a*j) :
    j < mixExp a k c := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have KA := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨u,_,M⟩ := muVal_exists_opow hR AA E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have U : u < mixExp a k c := F.lt_iff_lt.1 (M.symm.trans_lt Small)
  have G : headExp a k ≤ u := F.le_iff_le.1 (Head.trans_eq M)
  have Ap := a1.pos
  have KP : 0 < k := (by norm_num : (0:O) < 2).trans_le K2
  rcases Q.lt_or_eq with NT|T
  · have W : nuWidth R a ξ ≤ a*mixExp a k c := by
      rcases eq_zero_or_pos ξ with rfl|XP
      · have L := nuWidth_endpoint hR AA E NT
        rw [nuVal_succ_eq_lh2_add_kappa hR a1 AA ai NT,lh2_nuVal_zero hR a1 AA ai] at L
        rw [nuVal_zero hR a1 AA ai] at L
        have W0 := add_left_cancel L
        rw [W0,KA]
        have H : 0 < mixExp a k c := (mul_pos (mul_pos Ap Ap) KP : 0 < headExp a k).trans_le le_self_add
        simpa only [mul_one] using mul_le_mul_right (one_le_iff_pos.2 H) a
      obtain ⟨e,F0,W⟩ := cOuter_nonterminal_width hR AH E NT XP
      have eU : e < u := F.lt_iff_lt.1 ((F0.trans_lt NT).trans_eq M)
      exact W.trans_le (mix_width_before hR AH E K2 K C Low (eU.trans U) (F0.trans_lt NT))
    rw [blockJBar,if_pos NT,←nuWidth_endpoint hR AA E NT,J,KA] at B
    exact (mul_lt_mul_iff_right₀ Ap).1
      ((add_lt_add_iff_left _).1 (B.2.trans_le ((add_le_add_iff_left _).2 W)))
  obtain ⟨b,BC,r,RA,X⟩ := split_mixed_coefficient Ap G U
  have P : liftChart R a (nuVal R a ξ) (a*j)=p := by
    rw [←add_zero (a*j),lift_mul_add Ap,kappaVal_zero hR,add_zero,J]
  have W := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2
  have L := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (P.trans_le W)
  change a*j ≤ lowerChart R a (nuVal R a ξ) (lhVal a) at L
  rw [T,M] at L
  change a*j ≤ terminalCap R a u at L
  rw [X] at L
  have HB := (mixed_terminal hR AA E KP K (BC.trans C) RA
    ((congrArg ((ω:O)^·) X).symm.trans M.symm)).2
  have MID := (mul_lt_mul_iff_right₀ Ap).1 (L.trans_lt HB)
  exact (MID.trans (width_inside_mixed E RA)).trans_le
    ((add_le_add_iff_left _).2 (mul_le_mul_right (add_one_le_of_lt BC) _))

#print axioms native_grid_before_mixed
end
end LogicUnity.CrossRepo.DotWilkenLeadingOuterBound
