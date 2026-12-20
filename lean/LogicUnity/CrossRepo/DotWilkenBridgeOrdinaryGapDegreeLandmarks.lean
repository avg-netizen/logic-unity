import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryGapSeeds
import LogicUnity.CrossRepo.DotWilkenBridgeSeededDegreeMinimum

namespace LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryGapDegreeLandmarks
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open Alexander313.Carlson (coreBound)
open RnTernaryVeblen (sec sec_normal)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps point_lt_BHO)
open DotWilkenBridgeMarkedNativeCut (cutGrid)
open DotWilkenBridgeSuccessorDegreeReverse
open DotWilkenBridgeDisjointRankReflection (Q)
open DotWilkenBridgePolyPhase (phase phase_power)
open DotWilkenBridgeDisjointPacketExact (strict_disjoint_phase_has_cofinal_exact_donors)
open DotWilkenBridgeFirstArithmeticDegreeAfter DotWilkenBridgeArithmeticDegreeClosure
open DotWilkenBridgeCappedCycleNoGap DotWilkenBridgeOrdinaryGapSeeds
open DotWilkenBridgeTransfiniteOrdinaryAdvance DotWilkenBridgeFirstRestartSolved
open DotWilkenBridgeBeforeFirstRestartBranch (ordinary_G_branch_cycle_limit_wilken)
open DotWilkenBridgePromotedRank (leafAt cofinal_terms_to_next_section section_fixes_ordinary)
open DotWilkenBridgeGenericSeededRank
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le)
open DotWilkenBridgePolyDerivative (positive_section_epsilon)
open RnDepthTwo (Ex.reflect)
open RnSerialCalibration (rows2_rows1)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnKappaIndex (laws root root_mem root_le_of)
open RnIndexOmegaOmega (idxBelow idxBelow_eq_root idxBelow_eq_valueIndex)
open AnswerCoreFirstChainThreshold
open HeightThetaSvo (poly poly_cons poly_allzero poly_lt_opow_omega theta_poly_le_V_succ
  bigTheta_std_two_three_one)
open FiniteArityVeblen (V)
noncomputable section
set_option maxHeartbeats 3300000

theorem native_degree_above_any_ordinary_seed_bounds_section {R : Rows}
    (hR : presents (·≤2) false R) {i a : O} (S : CappedCycleSeed R i)
    (AB : a<FirstChartBeyondCycle R) (E : IsEps a) (TA : G i<a)
    (n : Nat) (H : phase a (n+1) 1≤muVal R a) : sec (n+1) (G i+1)≤a := by
  letI : LeafSystem := S.lang
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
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
  have V := nuVal_mem_nuSet hR a1 aA ai HQ
  obtain ⟨j,J⟩ := V.2.1
  obtain ⟨c,CB,T⟩ := S.witness
  have CA := CB.trans_lt ((lhVal_lt_kappaVal_of_lt hR TA aA).trans_eq K)
  have Row (p q : O) (P : 0<p) (PQ : p≤q) (Q : q≤c) :
      (R 1 (v+p) (v+q) ↔ R 1 p q) ∧ (R 2 (v+p) (v+q) ↔ R 2 p q) := by
    change (R 1 (nuVal R a _+p) (nuVal R a _+q) ↔ _) ∧
      (R 2 (nuVal R a _+p) (nuVal R a _+q) ↔ _)
    rw [J]
    exact smallInterval_recurrence hR a1 aA ai j p q P PQ ((Q.trans CA.le).trans_eq K.symm)
  have New : (leafAt S.lang S.key).head R v (v+c) := by
    simpa only [add_zero] using S.transport R (v+·) 0 c
      (fun _ _ L=>(add_lt_add_iff_left _).2 L) Row T
  change S.lang.head R S.key v (v+c) at New
  have Elt : v+c<d := by
    change v+c<v+kappaVal R a*(a*((n+1:Nat):O)+1)
    rw [K]
    apply (add_lt_add_iff_left _).2 (CA.trans_le ?_)
    have P : (1:O)≤a*((n+1:Nat):O)+1 := one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one _))
    exact (mul_one a).symm.trans_le (mul_le_mul_right P a)
  have Cof (u : O) (U : u<v) : ∃ w<v,Cov R (.atom S.key .nil) u w := by
    have C : Cov R (.atom S.key .nil) u (v+c) :=
      ⟨v+c,S.lang.headMono U.le New,le_rfl⟩
    exact (Cov.ex (.atom S.key .nil)).reflect hR (rows2_rows1 hR F.rowTwo) U ⟨v+c,Elt,C⟩
  have C : v<coreBound := V.1.2.trans_lt (lhVal_lt_coreBound aA)
  have Specs := kappaVal_spec hR aA
  have RV := (laws hR).between Specs.2.1.1 V.1.1 V.1.2
  have DW := Specs.2.1.2 ((laws hR).trans RV (rows2_rows1 hR F.rowTwo))
  have DB := DW.trans_lt ((lhVal_lt_kappaVal_of_lt hR AB (firstChartBeyondCycle_spec hR).1.1).trans_eq
    (firstChartBeyondCycle_is_native_wall hR).1)
  have H' := cofinal_terms_to_next_section hR S.level F Cof
  have Div := cofinal_generic_language_bounds_idx_below hR S.rank C F.lt F.rowTwo DB
    (fun b B=>by obtain ⟨s,L,W,_⟩ := H' b B; exact ⟨s,L,W⟩)
  have RL := root_le_of RV
  have EQ : root (R 1) v=kappaVal R a := RL.antisymm (le_of_not_gt fun P=>
    Specs.1 _ P ((laws hR).between (root_mem (laws hR) v) RL V.1.1))
  have V' : idxBelow v=a := by
    rw [idxBelow_eq_root hR v,EQ,kappaVal_eq_root_lhVal R aA,←idxBelow_eq_root hR (lhVal a),
      idxBelow_eq_valueIndex ⟨lhVal a,lhVal_mem aA⟩]
    exact valueIndex_lhVal aA
  rw [V'] at Div
  exact (positive_section_epsilon n _).symm.trans_le (Ordinal.le_of_dvd a1.pos.ne' Div)

theorem next_section_inside_any_ordinary_gap (i : O) (n : Nat) :
    G i<sec (n+1) (G i+1) ∧ sec (n+1) (G i+1)<G (i+1) := by
  have P := (sec_normal (n+1)).strictMono (lt_add_one (G i))
  rw [section_fixes_ordinary] at P
  have L : G i+1<G (i+1) := (NativeMuFirstLevel.eps_limit (G_eps (i+1))
    (one_lt_of_eps (G_eps (i+1))).pos).add_one_lt (G_normal.strictMono (lt_add_one i))
  exact ⟨P,((sec_normal (n+1)).strictMono L).trans_eq (section_fixes_ordinary (n+1) (i+1))⟩

theorem native_least_degree_after_any_ordinary_cycle {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (P : G (i+1)<point) (n : Nat) :
    IsLeast {a : O | G i<a ∧ a<nativeChainIndex 1 ∧ IsEps a ∧
      phase a (n+1) 1≤muVal R a} (sec (n+1) (G i+1)) := by
  have ip : i<point :=
    (((G_normal.strictMono (lt_add_one i)).trans P).trans_eq nextCheck_fixed.symm
      |> G_normal.strictMono.lt_iff_lt.1)
  obtain ⟨S⟩ := seed_at_every_ordinary_position hR i ip
  obtain ⟨L,U⟩ := next_section_inside_any_ordinary_gap i n
  have AH := (P.trans_eq (first_strict_native_restart_eq_arithmetic hR).symm).trans
    (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have BH := U.trans AH
  have E := positive_section_epsilon n (G i+1)
  refine ⟨⟨L,BH,E,?_⟩,?_⟩
  · have A := native_power_at_every_finite_successor_level hR n 0 (G i+1) (by
      simpa only [RnTernaryVeblen.tveb,veblenWith_zero,Nat.cast_zero] using BH.le)
    simpa only [RnTernaryVeblen.tveb,veblenWith_zero,Nat.cast_zero,Nat.zero_add,Nat.cast_one,
      phase_power E] using A
  · intro a A
    by_cases AP : a<point
    · exact native_degree_above_any_ordinary_seed_bounds_section hR S
        (AP.trans_eq (first_strict_native_restart_eq_arithmetic hR).symm) A.2.2.1 A.1 n A.2.2.2
    · exact (U.trans P).le.trans (not_lt.1 AP)

theorem native_first_degree_after_any_ordinary_cycle_is_exact {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (P : G (i+1)<point) (n : Nat) :
    let b := sec (n+1) (G i+1)
    muVal R b=phase b (n+1) 1 := by
  let b := sec (n+1) (G i+1)
  have M := native_least_degree_after_any_ordinary_cycle hR P n
  obtain ⟨T,B,E,H⟩ := M.1
  refine H.antisymm' (le_of_not_gt fun U=>?_ )
  obtain ⟨a,TA,AB,EA,MA⟩ := strict_disjoint_phase_has_cofinal_exact_donors
    hR B.le E (Nat.succ_pos n) U (G i) T
  exact AB.not_ge (M.2 ⟨TA,AB.trans B,EA,MA.ge⟩)

theorem degree_theta_after_any_ordinary_cycle_eq_next_section {i : O}
    (P : G (i+1)<point) (n : Nat) :
    degreeTheta (n+1) (G i)=sec (n+1) (G i+1) := by
  let t := G i
  let u := G (i+1)
  let j := n+1
  let a := degreeTheta j t
  let b := sec j (t+1)
  have TU := G_normal.strictMono (lt_add_one i)
  have UB := P.trans point_lt_BHO
  have UW := UB.trans (towerID_lt_W 1)
  obtain ⟨ta,au,EA,_,MA⟩ := arithmetic_degreeTheta_inside_cycle (G_eps (i+1)) UW
    (ordinary_G_branch_cycle_limit_wilken P).ge TU (Nat.succ_pos n)
  have aB := au.trans UB
  have aH := au.trans ((P.trans_eq (first_strict_native_restart_eq_arithmetic
    RnWilken313.presents_rows).symm).trans (firstChartBeyondCycle_lt_nativeChainIndex_one
      RnWilken313.presents_rows))
  have Low : phase a j 1≤muVal RnWilken313.rows a := MA.ge.trans
    (WilkenBridgeFullBelowBHO.muBase_le_muVal_below_BHO RnWilken313.presents_rows EA aB aH.le)
  have ba : b≤a := (native_least_degree_after_any_ordinary_cycle
    RnWilken313.presents_rows P n).2 ⟨ta,aH,EA,Low⟩
  have wΩ : (ω:O)<card1 := omega0_lt_Omega_succ stdLadder
  have Ωp := stdLadder.pos 1
  have tΩ : t<card1 := (TU.trans UW).trans (oneInf_lt stdLadder)
  have bΩ : b<card1 := ((next_section_inside_any_ordinary_gap i n).2.trans UW).trans
    (oneInf_lt stdLadder)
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
  have T : theta stdΩ 2 0 (poly l t)≤b :=
    (theta_poly_le_V_succ Cl tΩ (bΩ.trans_eq' Eqb)).trans_eq Eqb.symm
  have Eqa : theta stdΩ 2 0 (poly l t)=a := by
    rw [←thetaLim_eq stdLadder (by decide) Dm,repr]
    rfl
  exact (Eqa ▸ T).antisymm ba

theorem paired_first_degrees_in_every_ordinary_gap {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (P : G (i+1)<point) (n : Nat) :
    let b := sec (n+1) (G i+1)
    IsLeast {a : O | G i<a ∧ a<nativeChainIndex 1 ∧ IsEps a ∧
      phase a (n+1) 1≤muVal R a} b ∧
    IsLeast {a : O | G i<a ∧ a<towerID 1 ∧ IsEps a ∧
      phase a (n+1) 1≤muBase 1 a} b ∧
    muVal R b=muBase 1 b ∧ muBase 1 b=phase b (n+1) 1 := by
  have U := G_normal.strictMono (lt_add_one i)
  have T := U.trans P
  obtain ⟨A,E⟩ := arithmetic_first_degree_after_cycle (G_eps i) (G_eps (i+1)) U
    (P.trans point_lt_BHO) (ordinary_G_branch_cycle_limit_wilken T).ge
    (ordinary_G_branch_cycle_limit_wilken P).ge (Nat.succ_pos n)
  rw [degree_theta_after_any_ordinary_cycle_eq_next_section P n] at A E
  exact ⟨native_least_degree_after_any_ordinary_cycle hR P n,A,
    (native_first_degree_after_any_ordinary_cycle_is_exact hR P n).trans E.symm,E⟩

#print axioms native_degree_above_any_ordinary_seed_bounds_section
#print axioms degree_theta_after_any_ordinary_cycle_eq_next_section
#print axioms paired_first_degrees_in_every_ordinary_gap
end
end LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryGapDegreeLandmarks
