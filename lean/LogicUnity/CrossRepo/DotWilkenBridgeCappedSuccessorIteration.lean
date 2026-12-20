import LogicUnity.CrossRepo.DotWilkenBridgeCappedCycleNoGap
import LogicUnity.CrossRepo.DotWilkenBridgeFirstSuccessorCycleExact
import LogicUnity.CrossRepo.DotWilkenBridgeCycleSignedCell

namespace LogicUnity.CrossRepo.DotWilkenBridgeCappedSuccessorIteration
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenBridgeGenericSeededRank
open DotWilkenBridgeSeedFamilyExtension DotWilkenBridgePromotedTail DotWilkenBridgePromotedRank
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeFirstSuccessorCycleExact (G_zero_eq_tau tau_le_any_earlier_exact_cycle)
open DotWilkenBridgeFirstOffBranchIsolated (early_restart_has_isolated_native_cycle_gap)
open DotWilkenBridgeCycleSignedCell
open DotWilkenBridgePureLimitTail
open DotWilkenBridgeNativeCycleLimitRoom (idx_power)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence DotWilkenHeight
open RnKappaIndex (root root_mem root_le root_le_of laws)
open RnIndexOmegaOmega (idxBelow exists_lt_of_lt_idxBelow lt_root_of_canonical_lt
  succ_valueIndex_le_idxBelow idxBelow_lt_of_lt_root idxBelow_eq_root idxBelow_eq_valueIndex)
open RnCanonicalValueLimit (valueIndex)
open RnDepthTwo (opow_dvd_of_forall_lt opow_succ_dvd_of_cofinal Ex.reflect Ex.lift)
open RnSerialCalibration (rows2_rows1)
open RnTernaryVeblen (phiOmega00 sec)
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgeDisjointRankReflection (Q)
open DotWilkenBridgeTailAtomLanguage (tail_head_dominates_old_terms)
open Wilken2021 (IsEps one_lt_of_eps)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeFirstRestartUpper (first_native_restart_le_point)
open DotWilkenBridgeFirstSuccessorCycleExact (G_one_lt_point)
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le)

open DotWilkenBridgeCappedSeedRank DotWilkenBridgeCappedCycleNoGap
open DotWilkenBridgeFiniteCycleIteration
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open private omega_point from LogicUnity.CrossRepo.DotWilkenBridgeFiniteCycleIteration
open private native_exact_at_ordinary_before_restart from LogicUnity.CrossRepo.DotWilkenBridgeCycleSeedIteration
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

theorem adjoin_preserves_capped_dominance {R : Rows} {cap : O} {L : LeafSystem} {S : Leaf}
    (D : @LeafDomBelow L cap R)
    (N : ∀ u e, e<cap → S.head R u e → ∀ β<S.level,
      ∃ s : Term L.Key,∃ d,β≤ @val L s ∧ @val L s<S.level ∧ d<e ∧ @Cov L R s u d) :
    @LeafDomBelow (adjoin L S) cap R := by
  intro i u e Bd T β B
  have E (s : Term L.Key) : @val (adjoin L S) (OldInNew some s)=@val L s :=
    tm_embed_val (L:=L) (M:=adjoin L S) (f:=some) (fun k=> rfl) s
  have C (s : Term L.Key) (d : O) (H : @Cov L R s u d) :
      @Cov (adjoin L S) R (OldInNew some s) u d := tm_embed_cov (L:=L) (M:=adjoin L S) (f:=some) (fun _ _ _ H=>H) s u d H
  cases i with
  | none =>
    obtain ⟨s,d,H,S0,W,Z⟩ := N u e Bd T β B
    exact ⟨OldInNew some s,d,H.trans_eq (E s).symm,(E s).trans_lt S0,W,C s d Z⟩
  | some j =>
    obtain ⟨s,d,H,S0,W,Z⟩ := D j u e Bd T β B
    exact ⟨OldInNew some s,d,H.trans_eq (E s).symm,(E s).trans_lt S0,W,C s d Z⟩

theorem promote_capped_seed_at_next_exact_cycle {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (S : CappedCycleSeed R i)
    (B : G (i+1)<FirstChartBeyondCycle R) : Nonempty (CappedCycleSeed R (i+1)) := by
  let a := G (i+1)
  let t := G i
  have ta : t<a := G_normal.strictMono (lt_add_one _)
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have E := G_eps (i+1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨c,C,Head⟩ := S.witness
  have CA : c<a := C.trans_lt ((lhVal_lt_kappaVal_of_lt hR ta aA).trans_eq K)
  have M := native_exact_at_ordinary_before_restart hR B
  obtain ⟨ξ,I,y,z,e,L,LY,LZ,R1,R2,R3,B⟩ :=
    (unmarked_tail_limit_gate hR aA E).1 ((idx_power E).trans_le M.ge)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  have V := nuVal_mem_nuSet hR a1 aA ai I
  have vp : 0<v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have Q := (mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨ξ,I,B⟩
  obtain ⟨j,J⟩ := V.2.1
  have row (x y : O) (X : 0<x) (XY : x≤y) (Y : y≤c) :
      (R 1 (v+x) (v+y) ↔ R 1 x y) ∧ (R 2 (v+x) (v+y) ↔ R 2 x y) := by
    change (R 1 (nuVal R a ξ+x) (nuVal R a ξ+y) ↔ _) ∧
      (R 2 (nuVal R a ξ+x) (nuVal R a ξ+y) ↔ _)
    rw [J]
    exact smallInterval_recurrence hR a1 aA ai j x y X XY ((Y.trans CA.le).trans_eq K.symm)
  have moved := S.transport R (v+·) 0 c (fun _ _ H=>(add_lt_add_iff_left _).2 H) row Head
  have moved' : S.lang.head R S.key v (v+c) := by
    change (leafAt S.lang S.key).head R v (v+c)
    simpa only [add_zero] using moved
  have yDv := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).1 R1).2
  obtain ⟨l,LY'⟩ := yDv
  have LV : j < l := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR aA E).pos).1
    (J.symm.trans_lt (L.trans_eq LY'))
  have va : v+a≤y := by
    have Q := ((isNormal_mul_right (native_kappa_gt_one hR aA E).pos).monotone
      (Order.add_one_le_of_lt LV)).trans_eq LY'.symm
    rw [mul_add_one,←J,K] at Q
    exact Q
  have ce : v+c<e := ((add_lt_add_iff_left _).2 CA).trans (va.trans_lt (LY.trans LZ))
  let P := promotedLeaf (leafAt S.lang S.key) (G (i+1)) (one_lt_of_eps E).pos
  have Dom : @LeafDomBelow (adjoin S.lang P) (FirstChartBeyondCycle R) R := by
    letI : LeafSystem := S.lang
    exact adjoin_preserves_capped_dominance S.rank
      (fun _ _ _ H _ L=>promoted_head_dominates_old_language hR S.level H L)
  exact ⟨⟨adjoin S.lang P,none,rfl,Dom,promoted_tail_transports S.transport,
    e,Q.2,v,vp,⟨y,z,L,LY,LZ,R1,R2,R3⟩,v+c,moved',ce⟩⟩

theorem first_omega_block_ordinary_cycles {R : Rows}
    (hR : presents (·≤2) false R) (n : Nat) :
    (ω:O)+n<point ∧ G (ω+n)<FirstChartBeyondCycle R ∧ Nonempty (CappedCycleSeed R (ω+n)) ∧
      OnlyOrdinaryBelow R (G (ω+n)) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero,add_zero] using And.intro omega_point
      (And.intro (first_limit_ordinary_before_restart hR)
        (And.intro (capped_first_limit_seed hR) (first_limit_ordinary_no_extras hR)))
  | succ n IH =>
    obtain ⟨OP,AB,⟨S⟩,Old⟩ := IH
    have OP' := (NativeMuFirstLevel.eps_limit point_eps (one_lt_of_eps point_eps).pos).add_one_lt OP
    have AP := (G_normal.strictMono OP').trans_eq nextCheck_fixed
    have Qual (a : O) (L : a<G ((ω+(n:O))+1)) (C : ExactCycle R a) : a∈Set.range G := by
      rcases lt_trichotomy a (G (ω+(n:O))) with LT|Eq|GT
      · exact Old a LT (C.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)) C.2.1 C.2.2
      · exact ⟨_,Eq.symm⟩
      · exact (L.not_ge (exact_cycle_after_capped_seed_bounds_next_ordinary hR S C GT)).elim
    have B : G ((ω+(n:O))+1)<FirstChartBeyondCycle R := by
      by_contra! B
      obtain ⟨a,I,_,_,_⟩ := early_restart_has_isolated_native_cycle_gap hR (B.trans_lt AP)
      obtain ⟨BA,E,M,N⟩ := I.1
      exact N (Qual a (BA.trans_le B) ⟨BA,E,M⟩)
    have New : OnlyOrdinaryBelow R (G ((ω+(n:O))+1)) :=
      fun a L _ E M=>Qual a L ⟨L.trans B,E,M⟩
    simpa only [Nat.cast_succ,add_assoc] using
      And.intro OP' (And.intro B (And.intro (promote_capped_seed_at_next_exact_cycle hR S B) New))

theorem second_limit_ordinary_no_extras {R : Rows}
    (hR : presents (·≤2) false R) : OnlyOrdinaryBelow R (G (ω*2)) := by
  have J : (ω:O)*2=ω+ω := by rw [←one_add_one_eq_two,mul_add,mul_one]
  intro a L AH E M
  rw [J,G_normal.apply_of_isSuccLimit (Ordinal.isSuccLimit_add ω isSuccLimit_omega0)] at L
  obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.mp L
  by_cases U : j.1<ω
  · exact first_limit_ordinary_no_extras hR a (J.trans (G_normal.strictMono U)) AH E M
  · obtain ⟨k,K⟩ := exists_add_of_le (not_lt.1 U)
    have Lk : k<ω := (add_lt_add_iff_left _).1 (K.symm.trans_lt j.2)
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 Lk
    exact (first_omega_block_ordinary_cycles hR n).2.2.2 a (J.trans_eq (congrArg G K)) AH E M

theorem second_limit_ordinary_before_restart {R : Rows}
    (hR : presents (·≤2) false R) : G (ω*2)<FirstChartBeyondCycle R := by
  have P : (ω:O)*2<point := by
    have S := Wilken2021.principal_of_eps point_eps omega_point omega_point
    change (ω:O)+ω<point at S
    exact (show (ω:O)*2=ω+ω by rw [←one_add_one_eq_two,mul_add,mul_one]).trans_lt S
  exact ordinary_stage_bound_of_no_extras hR ((G_normal.strictMono P).trans_eq nextCheck_fixed)
    (second_limit_ordinary_no_extras hR)

theorem second_limit_ordinary_exact_mu {R : Rows}
    (hR : presents (·≤2) false R) : ExactCycle R (G (ω*2)) :=
  ⟨second_limit_ordinary_before_restart hR,G_eps _,native_exact_at_ordinary_before_restart hR
    (second_limit_ordinary_before_restart hR)⟩

#print axioms promote_capped_seed_at_next_exact_cycle
#print axioms first_omega_block_ordinary_cycles
#print axioms second_limit_ordinary_before_restart
#print axioms second_limit_ordinary_exact_mu
end
end LogicUnity.CrossRepo.DotWilkenBridgeCappedSuccessorIteration
