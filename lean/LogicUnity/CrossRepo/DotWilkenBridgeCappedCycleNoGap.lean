import LogicUnity.CrossRepo.DotWilkenBridgeFirstLimitSeed

namespace LogicUnity.CrossRepo.DotWilkenBridgeCappedCycleNoGap
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenBridgeGenericSeededRank DotWilkenBridgePromotedTail DotWilkenBridgePromotedRank
open DotWilkenBridgeCycleSeedIteration DotWilkenBridgeSeedFamilyExtension
open DotWilkenBridgeCycleSignedCell
open DotWilkenBridgeNativeCycleLimitRoom (idx idx_power)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeFirstSuccessorCycleExact (G_zero_eq_tau tau_le_any_earlier_exact_cycle
  first_successor_cycle_before_native_restart)
open DotWilkenBridgeFirstOffBranchIsolated (early_restart_has_isolated_native_cycle_gap)
open RnCarlsonRecurrence (CompI)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnKappaIndex (root root_mem root_le root_le_of laws)
open RnIndexOmegaOmega (idxBelow exists_lt_of_lt_idxBelow lt_root_of_canonical_lt
  succ_valueIndex_le_idxBelow idxBelow_lt_of_lt_root idxBelow_eq_root idxBelow_eq_valueIndex)
open RnDepthTwo (opow_dvd_of_forall_lt opow_succ_dvd_of_cofinal Ex.reflect Ex.lift)
open RnSerialCalibration (rows2_rows1)
open RnAnFamily (rows1_between)
open RnTernaryVeblen (sec phiOmega00)
open DotWilkenBridgeDisjointRankReflection (Q)
open Wilken2021 (IsEps one_lt_of_eps)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le)
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeCappedSeedRank DotWilkenBridgeFirstLimitSeed
open DotWilkenBridgeLimitRoofHead DotWilkenBridgeLimitRoofCalibrate
open DotWilkenBridgeFiniteCycleIteration
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open private omega_point from LogicUnity.CrossRepo.DotWilkenBridgeFiniteCycleIteration
noncomputable section
set_option maxHeartbeats 3000000

structure CappedCycleSeed (R : Rows) (i : O) where
  lang : LeafSystem
  key : lang.Key
  level : lang.level key=G i
  rank : @LeafDomBelow lang (FirstChartBeyondCycle R) R
  transport : PositiveTransport (leafAt lang key)
  witness : ∃ e≤lhVal (G i),lang.head R key 0 e

theorem capped_first_limit_seed {R : Rows} (hR : presents (·≤2) false R) :
    Nonempty (CappedCycleSeed R ω) := by
  let F (n : Nat) := Classical.choice (all_finite_ordinary_cycles hR n).2.1
  exact ⟨⟨limitLanguage F,none,rfl,limit_language_dominates_below_restart hR F,limit_roof_transports,
    lhVal (G ω),le_rfl,first_ordinary_limit_has_physical_head hR⟩⟩

theorem cofinal_generic_language_bounds_idx_below {R : Rows} [L : LeafSystem]
    (hR : presents (·≤2) false R) {cap : O} (LD : LeafDomBelow cap R)
    {c d γ : O} (C : c<coreBound) (CD : c<d) (RD : R 2 c d) (DB : d<cap)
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
    (opow_dvd_opow_of_le S).trans (rank_idx_below hR LD _ s rfl x e xc (er.trans ((root_le (laws hR) c).trans_lt (CD.trans DB))) R1 T)⟩

theorem exact_cycle_after_capped_seed_bounds_next_ordinary {R : Rows}
    (hR : presents (·≤2) false R) {i a : O} (S : CappedCycleSeed R i)
    (AC : ExactCycle R a) (AT : G i<a) : G (i+1)≤a := by
  letI : LeafSystem := S.lang
  obtain ⟨AB,EA,M⟩ := AC
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le EA
  obtain ⟨e,E,He⟩ := S.witness
  have ea := E.trans_lt ((lhVal_lt_kappaVal_of_lt hR AT aA).trans_eq K)
  rw [ordinary_successor_sup_sections]
  refine Ordinal.iSup_le fun n=>?_
  obtain ⟨v,w,d,_,VC,Q,D,DW,_,R2,B,L1,L2,_⟩ := cycle_bar_preserves_full_signed_payload hR AH EA M n
  have Q' := Q.extend (lt_add_of_pos_right w (one_lt_of_eps EA).pos |>.le.trans_eq D.symm) R2
  have ed : w+e<d := ((add_lt_add_iff_left _).2 ea).trans_eq D.symm
  have Wa : (leafAt S.lang S.key).head R w (w+e) := by
    simpa only [add_zero] using S.transport R (w+·) 0 e
      (fun _ _ H=>(add_lt_add_iff_left _).2 H)
      (fun x y X XY Y=>⟨L1 x y X XY (Y.trans_lt ea),L2 x y X XY (Y.trans_lt ea)⟩) He
  change S.lang.head R S.key w (w+e) at Wa
  have C0 (u : O) (U : u<v) : ∃ z<v,Cov R (.atom S.key .nil) u z := by
    have V : Cov R (.atom S.key .nil) u (w+e) :=
      ⟨w+e,S.lang.headMono (U.trans Q.lt).le Wa,le_rfl⟩
    exact (Cov.ex (.atom S.key .nil)).reflect hR (rows2_rows1 hR R2) U ⟨w+e,ed,V⟩
  have H := cofinal_terms_to_next_section hR S.level Q' C0
  have vC := VC.2.trans_lt (lhVal_lt_coreBound aA)
  have BB := (firstChartBeyondCycle_spec hR).1.1
  have BK := (firstChartBeyondCycle_is_native_wall hR).1
  have dB := DW.trans ((lhVal_lt_kappaVal_of_lt hR AB BB).trans_eq BK)
  have Div := cofinal_generic_language_bounds_idx_below hR S.rank vC Q'.lt R2 dB
    (fun β B=>by obtain ⟨s,L,W,_⟩ := H β B; exact ⟨s,L,W⟩)
  have KV := kappaVal_spec hR aA
  have RV := (laws hR).between KV.2.1.1 VC.1 VC.2
  have RL := root_le_of RV
  have EQ : root (R 1) v=kappaVal R a := RL.antisymm (le_of_not_gt fun P=>
    KV.1 _ P ((laws hR).between (RnKappaIndex.root_mem (laws hR) v) RL VC.1))
  have V : idxBelow v=a := by
    rw [idxBelow_eq_root hR v,EQ,kappaVal_eq_root_lhVal R aA,←idxBelow_eq_root hR (lhVal a),
      idxBelow_eq_valueIndex ⟨lhVal a,lhVal_mem aA⟩]
    exact valueIndex_lhVal aA
  rw [V] at Div
  exact (DotWilkenBridgePolyDerivative.positive_section_epsilon n _).symm.trans_le
    (Ordinal.le_of_dvd (one_lt_of_eps EA).pos.ne' Div)

theorem no_extra_cycles_below_restart_through_first_limit_successor {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (L : a<G (ω+1))
    (C : ExactCycle R a) : a∈Set.range G := by
  rcases lt_trichotomy a (G ω) with LT|Eq|GT
  · exact first_limit_ordinary_no_extras hR a LT
      (C.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)) C.2.1 C.2.2
  · exact ⟨ω,Eq.symm⟩
  · obtain ⟨S⟩ := capped_first_limit_seed hR
    exact (L.not_ge (exact_cycle_after_capped_seed_bounds_next_ordinary hR S C GT)).elim

theorem first_limit_successor_before_restart {R : Rows}
    (hR : presents (·≤2) false R) : G (ω+1)<FirstChartBeyondCycle R := by
  have OP := (NativeMuFirstLevel.eps_limit point_eps (one_lt_of_eps point_eps).pos).add_one_lt omega_point
  have P := (G_normal.strictMono OP).trans_eq nextCheck_fixed
  by_contra! B
  obtain ⟨a,I,_,_,_⟩ := early_restart_has_isolated_native_cycle_gap hR (B.trans_lt P)
  obtain ⟨AB,E,M,N⟩ := I.1
  exact N (no_extra_cycles_below_restart_through_first_limit_successor hR (AB.trans_le B) ⟨AB,E,M⟩)

theorem first_limit_successor_exact_mu {R : Rows} (hR : presents (·≤2) false R) :
    ExactCycle R (G (ω+1)) := by
  have B := first_limit_successor_before_restart hR
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have E := G_eps (ω+1)
  have Lo := DotWilkenBridgeNativeSecondTower.G_admits_limit hR (ω+1) AH.le
  have M : muVal R (G (ω+1))=idx (G (ω+1)) := Lo.antisymm' (le_of_not_gt fun U=>
    B.not_ge ((firstChartBeyondCycle_spec hR).2 ⟨AH.trans (nativeChainIndex_lt_A 1),E,U⟩))
  exact ⟨B,E,M.trans (idx_power E)⟩

#print axioms cofinal_generic_language_bounds_idx_below
#print axioms exact_cycle_after_capped_seed_bounds_next_ordinary
#print axioms capped_first_limit_seed
#print axioms first_limit_successor_before_restart
#print axioms first_limit_successor_exact_mu
end
end LogicUnity.CrossRepo.DotWilkenBridgeCappedCycleNoGap
