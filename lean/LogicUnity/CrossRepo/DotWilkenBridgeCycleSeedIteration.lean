import LogicUnity.CrossRepo.DotWilkenBridgePromotedRank
import LogicUnity.CrossRepo.DotWilkenBridgeFirstSuccessorCycleExact
import LogicUnity.CrossRepo.DotWilkenBridgeCycleSignedCell

namespace LogicUnity.CrossRepo.DotWilkenBridgeCycleSeedIteration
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

noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

@[reducible] def plainLeaves : LeafSystem where
  Key := Empty
  level := fun e=>nomatch e
  positive := fun e=>nomatch e
  head := fun _ e=>nomatch e
  existsHead := fun _ e=>nomatch e
  headLt := fun {R e}=>nomatch e
  headMono := fun {R e}=>nomatch e

def embedPlain : DotWilkenBridgeDisjointRank.TTm → Term plainLeaves.Key
  | .nil=>.nil
  | .zeroNode b r=>.zeroNode (embedPlain b) (embedPlain r)
  | .baseNode j t k b r=>.baseNode j (embedPlain t) k (embedPlain b) (embedPlain r)

theorem embedPlain_val (t : DotWilkenBridgeDisjointRank.TTm) :
    @val plainLeaves (embedPlain t)=DotWilkenBridgeDisjointRank.val t := by
  induction t with
  | nil => rfl
  | zeroNode b r B R => simp only [embedPlain,val,DotWilkenBridgeDisjointRank.val,B,R]
  | baseNode j t k b r T B R =>
    cases j <;> simp only [embedPlain,val,DotWilkenBridgeDisjointRank.val,T,B,R]

theorem embedPlain_cov {R : Rows} (t : DotWilkenBridgeDisjointRank.TTm) :
    ∀ u e, DotWilkenBridgeDisjointRank.Cov R t u e→@Cov plainLeaves R (embedPlain t) u e := by
  induction t with
  | nil => exact fun _ _ H=>H
  | zeroNode b r B IR =>
    intro u e H
    obtain ⟨p,⟨x,X,Y,Z⟩,K⟩ := H
    exact ⟨p,⟨x,X,B _ _ Y,Z⟩,IR _ _ K⟩
  | baseNode j t k b r T B IR =>
    have Lim : ∀ c d, DotWilkenBridgeDisjointRank.PatLim R j t
        (DotWilkenBridgeDisjointRank.Cov R t) c d →
          @PatLim plainLeaves R j (embedPlain t) (@Cov plainLeaves R (embedPlain t)) c d := by
      cases t with
      | nil => exact fun _ _ H=>H
      | zeroNode c d =>
        rintro x y ⟨p,Q,H,L⟩
        exact ⟨p,Q,T _ _ H,L⟩
      | baseNode k c n d e =>
        rintro x y ⟨p,Q,H,L⟩
        exact ⟨p,Q,T _ _ H,L⟩
    have S : ∀ k c d, DotWilkenBridgeDisjointRank.PatBase R j t k c d →
        @PatBase plainLeaves R j (embedPlain t) k c d := by
      intro i
      induction i with
      | zero => exact Lim
      | succ i IH =>
        rintro c d ⟨⟨w,F,L⟩,E⟩
        exact ⟨⟨w,IH _ _ F,L⟩,E⟩
    intro u e H
    obtain ⟨p,⟨x,X,⟨y,Y,Z⟩,L⟩,K⟩ := H
    exact ⟨p,⟨x,X,⟨y,S _ _ _ Y,B _ _ Z⟩,L⟩,IR _ _ K⟩

@[reducible] def tauLeaves : LeafSystem := adjoin plainLeaves basicTailLeaf

theorem tauLeaves_dom {R : Rows} (hR : presents (·≤2) false R) : @LeafDom tauLeaves R := by
  apply adjoin_preserves_dominance (L:=plainLeaves) (S:=basicTailLeaf)
    (fun a=>nomatch a)
  intro u e H β B
  obtain ⟨s,d,S,T,U,F⟩ := tail_head_dominates_old_terms hR H B
  exact ⟨embedPlain s,d,S.trans_eq (embedPlain_val s).symm,(embedPlain_val s).trans_lt T,U,
    embedPlain_cov s _ _ F⟩

/-- The certificate keeps both the finite language rank and an actual
occurrence bounded by the matching native component wall. -/
structure CycleSeed (R : Rows) (i : O) where
  lang : LeafSystem
  key : lang.Key
  level : lang.level key=G i
  rank : @LeafDom lang R
  transport : PositiveTransport (leafAt lang key)
  witness : ∃ e≤lhVal (G i),lang.head R key 0 e

private theorem native_exact_at_ordinary_before_restart {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (I : G i<FirstChartBeyondCycle R) : muVal R (G i)=(G i)^ω := by
  have AH := I.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have E := G_eps i
  have Lo := (idx_power E).symm.trans_le (G_admits_limit hR i AH.le)
  refine Lo.antisymm' (le_of_not_gt fun H=>?_ )
  exact I.not_ge ((firstChartBeyondCycle_spec hR).2 ⟨AH.trans (nativeChainIndex_lt_A 1),E,
    (idx_power E).trans_lt H⟩)

theorem seed_at_initial_cycle {R : Rows} (hR : presents (·≤2) false R) :
    Nonempty (CycleSeed R 0) := by
  let a := G 0
  have AH := (G_normal.strictMono zero_lt_one).trans
    (DotWilkenBridgeFirstSuccessorCycleExact.first_successor_cycle_before_native_restart hR)
  have aH := AH.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have E := G_eps 0
  have M := native_exact_at_ordinary_before_restart hR AH
  obtain ⟨i,I,y,z,u,L,K,W,R1,R2,R3,B⟩ :=
    (unmarked_tail_limit_gate hR aA E).1 ((idx_power E).trans_le M.ge)
  have Q := (mem_compI_iff_exists_blockJBar hR (admissible_epsilon E).1 aA
    (admissible_epsilon E).2).2 ⟨i,I,B⟩
  have vp : 0<nuVal R a i := (one_lt_of_eps E).pos.trans_le
    ((le_kappaVal hR aA).trans (nuVal_mem_nuSet hR (admissible_epsilon E).1 aA
      (admissible_epsilon E).2 I).1.1)
  exact ⟨⟨tauLeaves,none,G_zero_eq_tau.symm,tauLeaves_dom hR,basic_tail_transports,
    u,Q.2,nuVal R a i,y,z,vp,L,K,W,R1,R2,R3⟩⟩

/-- A strict interval inside the ν bar of the new cycle is wide enough
to contain a signed copy of the previous physical leaf. -/
theorem promote_seed_at_next_exact_cycle {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (S : CycleSeed R i)
    (B : G (i+1)<FirstChartBeyondCycle R) : Nonempty (CycleSeed R (i+1)) := by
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
  have Dom : @LeafDom (adjoin S.lang P) R := by
    letI : LeafSystem := S.lang
    exact promotion_preserves_dominance hR S.level S.rank
  exact ⟨⟨adjoin S.lang P,none,rfl,Dom,promoted_tail_transports S.transport,
    e,Q.2,v,vp,⟨y,z,L,LY,LZ,R1,R2,R3⟩,v+c,moved',ce⟩⟩

#print axioms tauLeaves_dom
#print axioms seed_at_initial_cycle
#print axioms promote_seed_at_next_exact_cycle
end
end LogicUnity.CrossRepo.DotWilkenBridgeCycleSeedIteration
