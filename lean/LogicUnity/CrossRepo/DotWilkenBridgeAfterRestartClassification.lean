import LogicUnity.CrossRepo.DotWilkenBridgeAfterRestartAnchor

namespace LogicUnity.CrossRepo.DotWilkenBridgeAfterRestartClassification
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeWeakCycleOrder DotWilkenBridgeSecondStrictIndex
open DotWilkenBridgeAfterRestartAnchor
open DotWilkenBridgeWideSeedFamily DotWilkenBridgeWideOrdinarySeeds DotWilkenBridgeWideRestartSeed
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2800000

theorem ordinary_branch_through_every_position_before_second_strict {R : Rows}
    (hR : presents (· ≤ 2) false R) {s j : O}
    (M : IsLeast {b : O | NextStrict R b} s)
    (e : WeakCycleUpTo R s ≃o Set.Iio j) :
    ∀ (i : Set.Iio j), point ≤ i.1 → (e.symm i).1 < s →
      (e.symm i).1=G i.1 ∧ Nonempty (WideSeed R (e.symm i).1) ∧
      ((i.1=point ∨ IsSuccLimit i.1) → Nonempty (RestartAnchor R (e.symm i).1)) := by
  let b (i : Set.Iio j) := e.symm i
  have eB (i : Set.Iio j) : e (b i)=i := e.apply_symm_apply i
  have bLT (i k : Set.Iio j) (L : i.1 < k.1) : (b i).1 < (b k).1 :=
    e.symm.strictMono (show i < k from L)
  have bLE (i k : Set.Iio j) (L : i.1 ≤ k.1) : (b i).1 ≤ (b k).1 :=
    e.symm.monotone (show i ≤ k from L)
  have pH : point ≤ nativeChainIndex 1 := M.1.1.le.trans M.1.2.1.1
  have pS : point^ω < muVal R point := by
    have L := (firstChartBeyondCycle_spec hR).1.2.2
    rw [DotWilkenBridgeTransfiniteOrdinaryAdvance.first_strict_native_restart_eq_arithmetic hR,
      opow_mul,point_eps] at L
    exact L
  let p : WeakCycleUpTo R s := ⟨point,M.1.1.le,pH,point_eps,pS.le⟩
  have PP : (e p).1=point := (weak_cycle_strict_iff_position_eq_base hR e p).1 pS
  intro i
  induction i using WellFoundedLT.induction with
  | ind i IH =>
    intro PI BS
    change (b i).1=G i.1 ∧ Nonempty (WideSeed R (b i).1) ∧
      ((i.1=point ∨ IsSuccLimit i.1) → Nonempty (RestartAnchor R (b i).1))
    rcases PI.lt_or_eq with P|PE
    · have TB : point < (b i).1 := by
        simpa only [b,e.symm_apply_apply] using bLT (e p) i (PP.trans_lt P)
      rcases Ordinal.zero_or_succ_or_isSuccLimit i.1 with Z|⟨k,J⟩|IL
      · exact ((zero_le.trans_lt P).ne' Z).elim
      · have K0 : k+1=i.1 := (Order.succ_eq_add_one k).symm.trans J
        have KI : k < i.1 := (lt_add_one k).trans_eq K0
        let v : Set.Iio j := ⟨k,KI.trans i.2⟩
        have V : v < i := KI
        have PV : point ≤ v.1 := Order.lt_add_one_iff.1 (P.trans_eq K0.symm)
        have VS := (bLT v i KI).trans BS
        obtain ⟨C,⟨S⟩,_⟩ := IH v V PV VS
        have S0 : WideSeed R (G k) := C ▸ S
        have U : G (k+1) ≤ (b i).1 :=
          weak_after_wide_seed_bounds_next_G hR S0 (C.symm.trans_lt (bLT v i KI)) (b i).2.2
        have H : G (k+1) < nativeChainIndex 1 := U.trans_lt (BS.trans_le M.1.2.1.1)
        have W : WeakCycle R (G (k+1)) := ⟨H.le,G_eps _,
          (idx_power (G_eps (k+1))).symm.trans_le (G_admits_limit hR _ H.le)⟩
        let c : WeakCycleUpTo R s := ⟨G (k+1),U.trans (b i).2.1,W⟩
        have VC : b v < c := C.trans_lt (G_normal.strictMono (lt_add_one k))
        have VC' : k < (e c).1 := by
          have A := e.strictMono VC
          rw [eB] at A
          exact A
        have B : i ≤ e c := by change i.1 ≤ (e c).1; rw [←K0]; exact add_one_le_of_lt VC'
        have XY : (b i).1 ≤ G (k+1) := by
          have A := e.symm.monotone B
          rw [e.symm_apply_apply] at A
          exact A
        have D := XY.antisymm U
        have Next : Nonempty (WideSeed R (G (k+1))) :=
          promote_wide_seed_at_next_ordinary_cycle hR S0 H
        refine ⟨D.trans (congrArg G K0),D.symm ▸ Next,?_⟩
        intro EQ
        rcases EQ with Eq | IL
        · exact (P.ne' Eq).elim
        · exact ((IL.add_one_lt KI).not_ge K0.ge).elim
      · have Path : (b i).1=G i.1 := by
          apply le_antisymm
          · apply le_of_forall_lt
            intro z Z
            have Cof := (cofinal_weak_cycle_order_iff hR e (b i)
              (fun c=>point ≤ (e c).1)).2
            have pi : 0 < (e (b i)).1 := by rw [eB]; exact zero_le.trans_lt P
            obtain ⟨c,zc,L,PC⟩ := Cof ⟨pi,fun k K=>by
              rw [eB] at K
              let w : Set.Iio j := ⟨max k point+1,(IL.add_one_lt (max_lt K P)).trans i.2⟩
              refine ⟨w,(le_max_left _ _).trans_lt (lt_add_one _),?_,?_⟩
              · rw [eB]; exact IL.add_one_lt (max_lt K P)
              · rw [e.apply_symm_apply]
                exact (le_max_right _ _).trans (lt_add_one _).le⟩ z Z
            have L' : e c < i := by simpa only [eB] using e.strictMono L
            have F := (IH (e c) L' PC (by simpa only [b,e.symm_apply_apply] using (show c.1 < (b i).1 from L).trans BS)).1
            rw [e.symm_apply_apply] at F
            exact zc.trans_le (F.trans_le (G_normal.monotone L'.le))
          · rw [G_normal.apply_of_isSuccLimit IL]
            apply Ordinal.iSup_le
            intro k
            let w : Set.Iio j := ⟨max k.1 point,(max_lt k.2 P).trans i.2⟩
            have WI : w < i := max_lt k.2 P
            have W0 : point ≤ w.1 := le_max_right _ _
            have Eq := (IH w WI W0 ((bLT w i WI).trans BS)).1
            exact ((G_normal.monotone (le_max_left k.1 point)).trans_eq Eq.symm).trans
              (bLE w i WI.le)
        obtain ⟨β,BL,η,ηP,D,Eq,Bform⟩ := limit_index_aligned_last_power IL
        let q : Set.Iio j := ⟨max β point,(max_lt BL P).trans i.2⟩
        have QI : q < i := max_lt BL P
        have PQ : point ≤ q.1 := le_max_right _ _
        have BQ : q.1=point ∨ IsSuccLimit q.1 := by
          rcases le_total β point with L|L
          · exact .inl (max_eq_right L)
          · rw [show q.1=max β point from rfl,max_eq_left L]
            rcases Bform with Z|V
            · exact .inl ((Z.trans_le zero_le).antisymm L)
            · exact .inr V
        obtain ⟨Q⟩ := (IH q QI PQ ((bLT q i QI).trans BS)).2.2 BQ
        let w (k : i.1.ToType) : Set.Iio j :=
          ⟨max (Ordinal.ToType.mk.symm k).1 point,(max_lt (Ordinal.ToType.mk.symm k).2 P).trans i.2⟩
        have WI (k) : w k < i := max_lt (Ordinal.ToType.mk.symm k).2 P
        let F (k : i.1.ToType) := (b (w k)).1
        let S (k : i.1.ToType) : WideSeed R (F k) :=
          Classical.choice (IH (w k) (WI k) (le_max_right _ _) ((bLT _ _ (WI k)).trans BS)).2.1
        have FC (z : O) (Z : z < (b i).1) : ∃ k,z < F k := by
          rw [Path,G_normal.apply_of_isSuccLimit IL] at Z
          obtain ⟨k,K⟩ := Ordinal.lt_iSup_iff.1 Z
          let t : i.1.ToType := Ordinal.ToType.mk k
          have E := (IH (w t) (WI t) (le_max_right _ _) ((bLT _ _ (WI t)).trans BS)).1
          have T : k.1 ≤ (w t).1 := by
            change k.1 ≤ max (Ordinal.ToType.mk.symm (Ordinal.ToType.mk k)).1 point
            rw [Ordinal.ToType.mk.symm_apply_apply]
            exact le_max_left _ _
          exact ⟨t,(K.trans_le (G_normal.monotone T)).trans_eq E.symm⟩
        have iEq : (e (b i)).1=β+(ω:O)^η := by rw [eB]; exact Eq
        have qb : point ≤ (b q).1 := by simpa only [b,e.symm_apply_apply] using bLE (e p) q (PP.trans_le PQ)
        have BI : β ≤ (e (b q)).1 := by rw [eB]; exact le_max_left _ _
        obtain ⟨Q',S'⟩ := aligned_restart_anchor_with_wide_seed hR M e TB BS qb ηP iEq D BI
          (bLT q i QI) Q (fun k=>bLT (w k) i (WI k)) FC S
        exact ⟨Path,⟨S'⟩,fun _=>⟨Q'⟩⟩
    · have H : i=e p := Subtype.ext (PE.symm.trans PP.symm)
      subst i
      simp only [b,e.symm_apply_apply,PP]
      exact ⟨nextCheck_fixed.symm,physical_seed_at_first_restart_below_three_chain hR,
        fun _=>initial_restart_anchor hR⟩

#print axioms ordinary_branch_through_every_position_before_second_strict
end
end LogicUnity.CrossRepo.DotWilkenBridgeAfterRestartClassification
