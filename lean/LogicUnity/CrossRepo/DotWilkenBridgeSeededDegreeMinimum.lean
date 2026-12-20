import LogicUnity.CrossRepo.DotWilkenBridgeFirstSuccessorCycleExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.WilkenBridgeFullBelowBHO

namespace LogicUnity.CrossRepo.DotWilkenBridgeSeededDegreeMinimum
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open Alexander313.Carlson (coreBound)
open RnTernaryVeblen (sec sec_normal phiOmega00)
open DotWilkenBridgeTailSeededSection
open DotWilkenBridgeFirstSuccessorCycleExact
open DotWilkenBridgeFirstArithmeticDegreeAfter DotWilkenBridgeArithmeticDegreeClosure
open DotWilkenBridgeNativeSecondTower (G G_eps G_diagonal)
open DotWilkenBridgeMarkedNativeCut (cutGrid)
open DotWilkenBridgeSuccessorDegreeReverse
open DotWilkenBridgeDisjointRankReflection (Q)
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgeTailNestedRank (nested_tail_realized_below_each_later_fixed_epsilon)
open DotWilkenBridgePolyPhase (phase phase_power)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnKappaIndex (laws root root_mem root_le_of)
open RnIndexOmegaOmega (idxBelow idxBelow_eq_root idxBelow_eq_valueIndex)
open RnCanonicalValueLimit (valueIndex)
open AnswerCoreFirstChainThreshold
open private translate_grid_cell_local_iso from LogicUnity.CrossRepo.DotWilkenBridgePacketCalibration
noncomputable section
set_option maxHeartbeats 2200000

/-- A finite native degree above τ already forces the next point
of its own finite section. It is not necessary to assume cycle
width at this base. -/
theorem later_native_degree_bounds_next_section {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a<nativeChainIndex 1) (E : IsEps a) (TA : phiOmega00<a)
    (n : Nat) (H : phase a (n+1) 1≤muVal R a) : sec (n+1) (phiOmega00+1)≤a := by
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let q := (ω:O)^(a*((n+1:Nat):O)+1)
  let v := nuVal R a q
  let d := cutGrid R a q (a*((n+1:Nat):O)+1)
  have HQ : q≤muVal R a := (phase_power E (n+1) 1).symm.trans_le H
  have F : Q R (n+1) v d := by
    have P := power_supplies_disjoint_fan_then_successors hR aA E n 0
      (by simpa only [Nat.zero_add,Nat.cast_one] using HQ)
    simpa only [q,v,d,Nat.zero_add,Nat.cast_one,DotWilkenBridgeDisjointRank.PatSucc,
      DotWilkenBridgeDisjointRank.PatLim] using P
  obtain ⟨x,e,XP,EA',T⟩ := nested_tail_realized_below_each_later_fixed_epsilon hR aA E K TA 0
  obtain ⟨y,z,T⟩ := T
  have V := nuVal_mem_nuSet hR a1 aA ai HQ
  obtain ⟨k,VK⟩ := V.2.1
  have vk : v=kappaVal R a*k := VK
  have L : DotWilkenBridgePacketDescent.LocalIso R x e (v+·) := by
    simpa only [←vk] using translate_grid_cell_local_iso (j:=k) hR aA E XP (EA'.trans_eq K.symm)
  have XY := T.1.le
  have XZ := (T.1.trans T.2.1).le
  have YE := (T.2.1.trans T.2.2.1).le
  have ZE := T.2.2.1.le
  have XE := XY.trans YE
  have T' : Tail4 R (v+x) (v+y) (v+z) (v+e) := ⟨
    (L x y le_rfl XE XY YE).1.2 T.1,(L y z XY YE XZ ZE).1.2 T.2.1,
    (L z e XZ ZE XE le_rfl).1.2 T.2.2.1,
    (L x y le_rfl XE XY YE).2.2.2 T.2.2.2.1,
    (L x z le_rfl XE XZ ZE).2.2.2 T.2.2.2.2.1,
    (L y e XY YE XE le_rfl).2.1.2 T.2.2.2.2.2⟩
  have Elt : v+e<d := by
    change v+e<v+kappaVal R a*(a*((n+1:Nat):O)+1)
    rw [K]
    apply (add_lt_add_iff_left _).2 (EA'.trans_le ?_)
    have P : (1:O)≤a*((n+1:Nat):O)+1 := (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one _)))
    exact (mul_one a).symm.trans_le (mul_le_mul_right P a)
  have C : v<coreBound := V.1.2.trans_lt (lhVal_lt_coreBound aA)
  have Div := seeded_fan_source_index_divisible_by_next_section hR C
    (lt_add_of_pos_right _ XP) T' Elt F
  have S := kappaVal_spec hR aA
  have RV := (laws hR).between S.2.1.1 V.1.1 V.1.2
  have RL := root_le_of RV
  have EQ : root (R 1) v=kappaVal R a := RL.antisymm (le_of_not_gt fun P=>
    S.1 _ P ((laws hR).between (root_mem (laws hR) v) RL V.1.1))
  have J : idxBelow v=a := by
    rw [idxBelow_eq_root hR v,EQ,kappaVal_eq_root_lhVal R aA,←idxBelow_eq_root hR (lhVal a),
      idxBelow_eq_valueIndex ⟨lhVal a,lhVal_mem aA⟩]
    exact valueIndex_lhVal aA
  rw [J] at Div
  exact Ordinal.le_of_dvd a1.pos.ne' Div

private theorem sec_fixes_G_one (n : Nat) : sec n (G 1)=G 1 := by
  have D := G_diagonal n 1
  have F := veblenWith_veblenWith_of_lt (sec_normal n) tau_lt_G_one.pos (0:O)
  rw [D] at F
  simpa only [veblenWith_zero] using F

theorem next_section_between_first_two_cycles (n : Nat) :
    phiOmega00<sec n (phiOmega00+1) ∧ sec n (phiOmega00+1)≤G 1 := by
  have P := (sec_normal n).strictMono (lt_add_one phiOmega00)
  rw [tau_fixed_by_every_finite_section] at P
  exact ⟨P,((sec_normal n).monotone (Order.add_one_le_of_lt tau_lt_G_one)).trans_eq (sec_fixes_G_one n)⟩

/-- Native exact first finite-degree minimum after τ, in the classical
finite section rather than an unnamed search over epsilon bases. -/
theorem first_native_degree_after_tau_is_next_section {R : Rows}
    (hR : presents (·≤2) false R) (n : Nat) :
    IsLeast {a : O | phiOmega00<a ∧ a<nativeChainIndex 1 ∧ IsEps a ∧
        phase a (n+1) 1≤muVal R a} (sec (n+1) (phiOmega00+1)) := by
  obtain ⟨A,B⟩ := next_section_between_first_two_cycles (n+1)
  have H := B.trans_lt ((first_successor_cycle_before_native_restart hR).trans
    (firstChartBeyondCycle_lt_nativeChainIndex_one hR))
  refine ⟨⟨A,H,DotWilkenBridgePolyDerivative.positive_section_epsilon n _,
    ?_⟩,fun a A=>later_native_degree_bounds_next_section hR A.2.1 A.2.2.1 A.1 n A.2.2.2⟩
  have P := native_power_at_every_finite_successor_level hR n 0 (phiOmega00+1) (by
    simpa only [RnTernaryVeblen.tveb,veblenWith_zero,Nat.cast_zero] using H.le)
  simpa only [RnTernaryVeblen.tveb,veblenWith_zero,Nat.cast_zero,Nat.zero_add,Nat.cast_one,
    phase_power (DotWilkenBridgePolyDerivative.positive_section_epsilon n _)] using P

open HeightThetaSvo (poly poly_cons poly_allzero poly_lt_opow_omega theta_poly_le_V_succ
  bigTheta_std_two_three_one)
open FiniteArityVeblen (V)
open DotWilkenBridgeSecondTowerTheta (point_lt_BHO)
open DotWilkenBridgeBeforeFirstRestartBranch (ordinary_G_branch_cycle_limit_wilken)
open DotWilkenBridgeDisjointPacketExact (PhaseDonor first_guarded_disjoint_phase_exact)
open DotWilkenBridgePacketFanMinimum (nested_tail_finite_rooted)
open DotWilkenBridgePacketCalibration (first_iterated_ternary_packet_roof packetRoof packetEpsilon)
open DotWilkenBridgeTailNestedRank (NestedTail)
open private roof_between from LogicUnity.CrossRepo.DotWilkenBridgePacketCalibration

/-- The raw θ minimum and the seeded native minimum have the same
ordinal name, for every positive finite degree immediately after τ. -/
theorem degreeTheta_tau_eq_next_section (n : Nat) :
    degreeTheta (n+1) phiOmega00=sec (n+1) (phiOmega00+1) := by
  let v := G 1
  let t := phiOmega00
  let j := n+1
  let a := degreeTheta j t
  let b := sec j (t+1)
  have VH := (first_successor_cycle_before_native_restart RnWilken313.presents_rows).trans
    (firstChartBeyondCycle_lt_nativeChainIndex_one RnWilken313.presents_rows)
  have VB := G_one_lt_point.trans point_lt_BHO
  have VW := VB.trans (towerID_lt_W 1)
  obtain ⟨ta,av,EA,_,MA⟩ := arithmetic_degreeTheta_inside_cycle (G_eps 1) VW
    (ordinary_G_branch_cycle_limit_wilken G_one_lt_point).ge tau_lt_G_one (Nat.succ_pos n)
  have aH := av.trans VH
  have Low : phase a j 1≤muVal RnWilken313.rows a := MA.ge.trans
    (WilkenBridgeFullBelowBHO.muBase_le_muVal_below_BHO RnWilken313.presents_rows EA (av.trans VB) aH.le)
  have ba : b≤a := later_native_degree_bounds_next_section RnWilken313.presents_rows aH EA ta n Low
  have Ωp := stdLadder.pos 1
  have wΩ : (ω:O)<card1 := omega0_lt_Omega_succ stdLadder
  have tΩ : t<card1 := (tau_lt_G_one.trans VW).trans (oneInf_lt stdLadder)
  have bΩ : b<card1 := ((next_section_between_first_two_cycles j).2.trans_lt VW).trans (oneInf_lt stdLadder)
  let l : List O := [(j:O),0]
  have Cl : ∀ x∈l,x<card1 := by
    intro x X
    simp only [l,List.mem_cons,List.not_mem_nil,or_false] at X
    rcases X with rfl|rfl
    · exact (natCast_lt_omega0 _).trans wΩ
    · exact Ωp
  have repr : poly l t=degreeArg j t := by
    simp [l,poly_cons,poly_allzero,opow_one,mul_assoc,degreeArg]
  have Dm : poly l t<thetaSup stdΩ 2 1 := by
    have P := poly_lt_opow_omega Cl tΩ
    have B : card1^ω<card1^card1 :=
      (isNormal_opow (one_lt_omega0.trans wΩ)).strictMono wΩ
    exact (P.trans B).trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  have Eqb : b=V (ω ^ ·) l (t+1) := RnTernaryVeblen.sec_eq_V j (t+1)
  have T : theta stdΩ 2 0 (poly l t) ≤ b :=
    (theta_poly_le_V_succ Cl tΩ (bΩ.trans_eq' Eqb)).trans_eq Eqb.symm
  have Eqa : theta stdΩ 2 0 (poly l t)=a := by
    rw [←thetaLim_eq stdLadder (by decide) Dm,repr]
    rfl
  exact (Eqa ▸ T).antisymm ba

theorem paired_first_degree_after_tau {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    let a := sec (n+1) (phiOmega00+1)
    IsLeast {a : O | phiOmega00<a ∧ a<nativeChainIndex 1 ∧ IsEps a ∧
      phase a (n+1) 1≤muVal R a} a ∧
      muVal R a=muBase 1 a ∧ muBase 1 a=phase a (n+1) 1 := by
  let a := sec (n+1) (phiOmega00+1)
  let t := packetRoof 0
  have M := first_native_degree_after_tau_is_next_section hR n
  have D := nested_tail_finite_rooted hR 0
  have T : IsLeast {e | ∃ x, NestedTail R 0 x e} t :=
    first_iterated_ternary_packet_roof hR 0
  have Ta (b : O) (E : IsEps b) (B : phiOmega00<b) : t<b := by
    exact (roof_between 0).2.trans_le (HeightStopsTerminalCaps.nextEps_le_of_lt_eps B E)
  have Q : IsLeast {b | PhaseDonor R (n+1) t b} a := by
    refine ⟨⟨Ta a M.1.2.2.1 M.1.1,M.1.2⟩,?_⟩
    intro b B
    exact M.2 ⟨(roof_between 0).1.trans_lt B.1,B.2⟩
  have N := first_guarded_disjoint_phase_exact hR D T (Nat.succ_pos n) Q
  have AR := (arithmetic_first_degree_after_tau (Nat.succ_pos n)).2
  rw [degreeTheta_tau_eq_next_section n] at AR
  exact ⟨M,N.trans AR.symm,AR⟩

#print axioms later_native_degree_bounds_next_section
#print axioms first_native_degree_after_tau_is_next_section
#print axioms degreeTheta_tau_eq_next_section
#print axioms paired_first_degree_after_tau
end
end LogicUnity.CrossRepo.DotWilkenBridgeSeededDegreeMinimum
