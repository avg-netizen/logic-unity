import LogicUnity.CrossRepo.DotWilkenBridgeWideRestartSeed

namespace LogicUnity.CrossRepo.DotWilkenBridgeWideRestartDegree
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
open DotWilkenBridgeCappedSeedRank DotWilkenBridgeWideSeedFamily DotWilkenBridgeWideRestartSeed
open RnIndexOmegaOmega (exists_lt_of_lt_idxBelow lt_root_of_canonical_lt
  succ_valueIndex_le_idxBelow idxBelow_lt_of_lt_root)
open RnDepthTwo (opow_dvd_of_forall_lt opow_succ_dvd_of_cofinal Ex.lift)
open RnKappaIndex (root_le)
noncomputable section
set_option maxHeartbeats 3300000

theorem cofinal_seed_rank_with_capped_root {R : Rows} [L : LeafSystem]
    (hR : presents (·≤2) false R) {cap : O} (LD : LeafDomBelow cap R)
    {c d γ : O} (C : c<coreBound) (CD : c<d) (RD : R 2 c d) (RC : root (R 1) c≤cap)
    (H : ∀ β<γ, ∃ s : Term L.Key, β≤val s ∧ ∀ u<c, ∃ z<c, Cov R s u z) :
    (ω:O)^γ∣idxBelow c := by
  refine opow_dvd_of_forall_lt fun β B=>opow_succ_dvd_of_cofinal fun u U=>?_
  have RD1 := rows2_rows1 hR RD
  obtain ⟨w,wc,uw⟩ := exists_lt_of_lt_idxBelow U
  have wr := lt_root_of_canonical_lt hR wc
  obtain ⟨s,S,L⟩ := H β B
  obtain ⟨z,zd,Z⟩ := (Cov.ex s).lift hR RD L c CD
  have cz := (laws hR).between RD1 Z.le zd.le
  have rootD := (laws hR).trans (root_mem (laws hR) c) RD1
  obtain ⟨e,er,x,wx,T,R1⟩ := wrap_reflect_at hR rootD (root_le (laws hR) c) zd Z cz w.1 wr
  have xr := T.le.trans_lt er
  have xc := (xr.trans_le (root_le (laws hR) c)).trans C
  exact ⟨idxBelow x,uw.trans_le (succ_valueIndex_le_idxBelow wx),
    idxBelow_lt_of_lt_root hR C xr,
    (opow_dvd_opow_of_le S).trans (rank_idx_below hR LD _ s rfl x e xc (er.trans_le RC) R1 T)⟩

theorem native_degree_above_wide_seed_bounds_section {R : Rows}
    (hR : presents (·≤2) false R) {i a : O} (S : WideSeed R (G i))
    (AH : a≤nativeChainIndex 1) (E : IsEps a) (TA : G i<a)
    (n : Nat) (H : phase a (n+1) 1≤muVal R a) : sec (n+1) (G i+1)≤a := by
  letI : LeafSystem := S.lang
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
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
  have H' := cofinal_terms_to_next_section hR S.level F Cof
  have RL := root_le_of RV
  have EQ : root (R 1) v=kappaVal R a := RL.antisymm (le_of_not_gt fun P=>
    Specs.1 _ P ((laws hR).between (root_mem (laws hR) v) RL V.1.1))
  have RC : root (R 1) v≤nativeChainIndex 1 := (EQ.trans K).trans_le AH
  have Div := cofinal_seed_rank_with_capped_root hR S.rank C F.lt F.rowTwo RC
    (fun b B=>by obtain ⟨s,L,W,_⟩ := H' b B; exact ⟨s,L,W⟩)
  have V' : idxBelow v=a := by
    rw [idxBelow_eq_root hR v,EQ,kappaVal_eq_root_lhVal R aA,←idxBelow_eq_root hR (lhVal a),
      idxBelow_eq_valueIndex ⟨lhVal a,lhVal_mem aA⟩]
    exact valueIndex_lhVal aA
  rw [V'] at Div
  exact (positive_section_epsilon n _).symm.trans_le (Ordinal.le_of_dvd a1.pos.ne' Div)

theorem every_degree_above_first_restart_bounds_next_section {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (AH : a≤nativeChainIndex 1)
    (E : IsEps a) (AP : point<a) (n : Nat) (H : phase a (n+1) 1≤muVal R a) :
    sec (n+1) (point+1)≤a := by
  obtain ⟨S⟩ := physical_seed_at_first_restart_below_three_chain hR
  have S' : WideSeed R (G point) := (show G point=point from nextCheck_fixed).symm ▸ S
  have T := native_degree_above_wide_seed_bounds_section hR S' AH E
    ((show G point=point from nextCheck_fixed).trans_lt AP) n H
  rw [show G point=point from nextCheck_fixed] at T
  exact T

#print axioms cofinal_seed_rank_with_capped_root
#print axioms native_degree_above_wide_seed_bounds_section
#print axioms every_degree_above_first_restart_bounds_next_section
end
end LogicUnity.CrossRepo.DotWilkenBridgeWideRestartDegree
