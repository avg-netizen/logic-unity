import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleAgreement
import LogicUnity.CrossRepo.DotWilkenBridgeAnchoredRoomReverse

namespace LogicUnity.CrossRepo.DotWilkenBridgeNextCycleNativeWall
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence
open DotWilkenBridgeNativeSecondTower (G G_eps)
open DotWilkenBridgeSecondTowerTheta (point)
open DotWilkenBridgeNextCycleNative DotWilkenBridgeNextCycleAgreement
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeAnchoredRoomReverse
open DotWilkenBridgePureLimitTail
open AnswerCoreFirstChainThreshold RnCanonicalValueLimit
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 2000000

/-- A second unit of room at an exact weak cycle forces earlier weak
cycles cofinally. No assumption about the earlier strict restart. -/
theorem room_two_at_exact_cycle_has_cofinal_weak_donors {R : Rows}
    (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (M : muVal R a=a^ω)
    (S : Room R a 2) :
    ∀ z<a, ∃ b,z<b ∧ b<a ∧ IsEps b ∧ b^ω≤muVal R b := by
  intro z za
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have z1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt za
  have zA := z1.trans aA
  have L := (lhVal_lt_kappaVal_of_lt hR z1 aA).trans_eq K
  obtain ⟨Z,ZB,Rank⟩ := canonical_positive_seed_rank hR (lhVal_mem zA) L
  have R1 : Room R a 1 :=
    ⟨(one_lt_of_eps E), (add_le_add_right (add_le_add_right (show (1:O)≤2 from one_lt_two.le) _) _).trans S.2⟩
  have H := exact_cycle_realizes_anchored_tail_demand hR aA E K M R1 zero_lt_one ∅ Z
    (by simp) ZB
  have roof : crest R a+1<lhVal a := by
    have X := (add_lt_add_iff_left (crest R a)).2 (show (1:O)<2 by exact one_lt_two)
    exact X.trans_le (by simpa only [crest,offset,add_zero,add_assoc] using S.2)
  have C0 : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
  rw [K] at C0
  obtain ⟨e,ea,J⟩ := reflect_anchored_tail_below_reaching_root hR C0 roof H
  let u := sInf {u | AnchoredTail R (∅ : Finset O) Z u}
  have P : IsLeast {u | AnchoredTail R (∅ : Finset O) Z u} u := isLeast_csInf ⟨e,J⟩
  have ua := (P.2 J).trans_lt ea
  obtain ⟨b,BH,BE,bA,uL,bK,x,y,v,s,XC,GD,T,_,_,_,_,g,G,Gp⟩ :=
    least_anchored_tail_normalizes hR (ua.trans_le AH) P
  have ba : b<a := ((le_kappaVal hR bA).trans_lt bK).trans ua
  have W := (grid_root_pure_limit_tail_gate hR bA BE).2 ⟨x,XC,GD,y,v,s,T⟩
  have D := Rank g G (fun i I=>zero_le.trans_lt (Gp i I).1) _ (fun i I=>(Gp i I).2)
  have bz : z<b := by
    by_contra! bz
    exact (lhVal_strictMono (bz.trans_lt (lt_add_one z)) zA).not_ge (D.trans uL)
  exact ⟨b,bz,ba,BE,(idx_power BE).symm.trans_le W⟩

theorem first_cycle_after_point_native_wall {R : Rows} (hR : presents (·≤2) false R) :
    let a := G (point+1)
    lhVal a=crest R a+1 := by
  let a := G (point+1)
  obtain ⟨Min,M,AH⟩ := first_native_cycle_after_point_is_exact hR
  obtain ⟨PA,_,E,_⟩ := Min.1
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have V := room_of_one hR aA E K ((idx_power E).trans_le M.ge)
  have Lo : crest R a+1≤lhVal a := by simpa only [crest,offset,add_zero,add_assoc] using V.2
  have Up : lhVal a≤crest R a+1 := le_of_not_gt fun N=>by
    have T : crest R a+2≤lhVal a := by
      rw [show (2:O)=1+1 by exact one_add_one_eq_two.symm,←add_assoc]
      exact add_one_le_of_lt N
    have W : Room R a 2 := by
      refine ⟨?_,?_⟩
      · rw [←one_add_one_eq_two]
        exact (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt (one_lt_of_eps E)
      · simpa only [crest,offset,add_zero,add_assoc] using T
    obtain ⟨b,PB,BA,BE,BM⟩ := room_two_at_exact_cycle_has_cofinal_weak_donors hR AH.le E M W point PA
    exact BA.not_ge (Min.2 ⟨PB,BA.le.trans AH.le,BE,BM⟩)
  exact Up.antisymm Lo

#print axioms room_two_at_exact_cycle_has_cofinal_weak_donors
#print axioms first_cycle_after_point_native_wall
end
end LogicUnity.CrossRepo.DotWilkenBridgeNextCycleNativeWall
