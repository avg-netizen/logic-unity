import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakOrdinaryAnchor
import LogicUnity.CrossRepo.DotWilkenBridgeWideOrdinarySeeds
import LogicUnity.CrossRepo.DotWilkenBridgeFirstOffBranchIsolated

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakBootstrap
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeWideSeedFamily DotWilkenBridgeAfterRestartAnchor
open DotWilkenBridgeLimitWeakPhaseAnchor DotWilkenBridgeLimitWeakOrdinaryAnchor
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeTransfiniteWeakOrder DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeNativeSecondTower (G G_eps G_normal G_admits_limit nextCheck_fixed)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictIndex
open DotWilkenBridgeStrictRoomCore
open DotWilkenBridgeWideOrdinarySeeds DotWilkenBridgeFirstSuccessorCycleExact
open DotWilkenBridgeTransfiniteOrdinaryAdvance
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeCycleSeedIteration (seed_at_initial_cycle)
open DotWilkenBridgeAlignedRootedSeeds
open DotWilkenBridgeStackedRoofSyntax
open DotWilkenBridgeLeastPureTail (least_tail_absolute_value_at_first_host)
open DotWilkenBridgeTernaryCutoffExact (ternary_is_least_native_tail)
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 4700000

theorem first_weak_is_G_zero {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {a : O | WeakCycle R a} (G 0) := by
  have AH : point < nativeChainIndex 1 := (first_strict_native_restart_eq_arithmetic hR).symm.trans_lt
    (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have BP : G 0 < point := ((G_normal.strictMono (one_lt_of_eps point_eps).pos).trans_eq nextCheck_fixed)
  have W := G_admits_limit hR 0 (BP.trans AH).le
  refine ⟨⟨(BP.trans AH).le,G_eps 0,(idx_power (G_eps 0)).symm.trans_le W⟩,?_⟩
  intro a Q
  rcases le_or_gt (G 0) a with H|H
  · exact H
  · have BH := H.trans (BP.trans AH)
    have N : ¬a^ω < muVal R a := fun S=>by
      have I := (firstChartBeyondCycle_spec hR).2
        ⟨BH.trans (nativeChainIndex_lt_A 1),Q.2.1,(idx_power Q.2.1).trans_lt S⟩
      rw [first_strict_native_restart_eq_arithmetic hR] at I
      exact (H.trans BP).not_ge I
    have Eq := (le_of_not_gt N).antisymm Q.2.2
    exact G_zero_eq_tau.trans_le (tau_le_any_earlier_exact_cycle hR BH Q.2.1 Eq)

theorem first_weak_anchor_and_seed {R : Rows} (hR : presents (·≤2) false R) :
    Nonempty (RestartAnchor R (G 0) × WideSeed R (G 0)) := by
  obtain ⟨Q⟩ := initial_anchor hR
  obtain ⟨S⟩ := seed_at_initial_cycle hR
  have Least : ∀ u e,e < nativeChainIndex 1→Head ConnectedFour R u e→G 0 < e := by
    rintro u e _ ⟨x,U,⟨y,z,T⟩,R1⟩
    obtain ⟨a,J,_,_,K⟩ := least_tail_absolute_value_at_first_host hR
    have Q := ternary_is_least_native_tail hR
    have Eq := (J.2 Q.1).antisymm (Q.2 J.1)
    obtain ⟨a1,ai⟩ := admissible_epsilon J.1.2.1
    have AP : a ≤ a*a^ω := by
      conv_lhs => rw [←mul_one a]
      exact (isNormal_mul_right a1.pos).monotone (one_le_iff_pos.2 (opow_pos _ a1.pos))
    exact (G_zero_eq_tau.trans Eq.symm).trans_lt
      ((AP.trans le_self_add).trans_lt ((lt_add_one _).trans_le (K.2 ⟨x,y,z,T⟩)))
  -- The original witness uses this very connected four-point pattern.
  have Actual : ∃ e ≤ lhVal (G 0),Head ConnectedFour R 0 e := by
    have A0 := (first_weak_is_G_zero hR).1
    have AA := A0.1.trans_lt (nativeChainIndex_lt_A 1)
    obtain ⟨a1,ai⟩ := admissible_epsilon A0.2.1
    have MU := (idx_power A0.2.1).trans_le A0.2.2
    obtain ⟨i,I,y,z,s,X,Y,Z,R1,R2,R3,Bar⟩ :=
      (DotWilkenBridgePureLimitTail.unmarked_tail_limit_gate hR AA A0.2.1).1 MU
    have Q := (mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨i,I,Bar⟩
    have VP : 0 < nuVal R (G 0) i := a1.pos.trans_le ((le_kappaVal hR AA).trans
      (nuVal_mem_nuSet hR a1 AA ai I).1.1)
    exact ⟨s,Q.2,_,VP,⟨y,z,X,Y,Z,R1,R2,R3⟩,
      (RnKappaIndex.laws hR).trans (RnSerialCalibration.rows2_rows1 hR R1) R3⟩
  exact ⟨⟨⟨ConnectedFour,connected_four_ex,connected_four_moves,fun _ _ _=>connected_four_weak_bare,
    Least,Actual⟩,⟨S.lang,S.key,S.level,(fun i u e _ H b B=>S.rank i u e H b B),S.transport,S.witness⟩⟩⟩

theorem weak_order_limit_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {s j : O} (e : WeakCycleUpTo R s ≃o Set.Iio j) (t : WeakCycleUpTo R s)
    (L : IsSuccLimit (e t).1) :
    ∀ b < t.1,∃ c : WeakCycleUpTo R s,b < c.1 ∧ c < t := by
  intro b B
  obtain ⟨c,Z,C,_⟩ := (cofinal_weak_cycle_order_iff hR e t (fun _=>True)).2
    ⟨L.pos,fun k K=>⟨⟨k+1,(L.add_one_lt K).trans (e t).2⟩,lt_add_one _,
      L.add_one_lt K,trivial⟩⟩ b B
  exact ⟨c,Z,C⟩

theorem anchorable_predecessor_at_weak_limit {R : Rows} (hR : presents (·≤2) false R)
    {s j : O} (e : WeakCycleUpTo R s ≃o Set.Iio j) (t : WeakCycleUpTo R s)
    {β η : O} (BI : β<(e t).1) (P : 0 < η) (L : IsSuccLimit (e t).1)
    (I : (e t).1=β+(ω:O)^η) (BL : β=0 ∨ IsSuccLimit β) (Q : 1+η < t.1) :
    ∃ q : WeakCycleUpTo R s, q < t ∧ β≤(e q).1 ∧ 1+η < q.1 ∧
      ((e q).1=0 ∨ IsSuccLimit (e q).1) := by
  by_cases J : η ≤ 1
  · have η1 := J.antisymm (one_le_iff_pos.2 P)
    let v : Set.Iio j := ⟨β,BI.trans (e t).2⟩
    let q := e.symm v
    have FI : e q=v := e.apply_symm_apply v
    have QT : q < t := (e.symm.strictMono (show v < e t from BI)).trans_eq (e.symm_apply_apply t)
    have Y : 1+η < q.1 := by
      rw [η1,one_add_one_eq_two]
      exact (by exact_mod_cast natCast_lt_omega0 2 : (2:O) < ω).trans_le
        (omega0_le_of_opow_self q.2.2.2.1)
    exact ⟨q,QT,by rw [FI],Y,by rwa [FI]⟩
  · obtain ⟨v,V,VT⟩ := weak_order_limit_cofinal hR e t L (1+η) Q
    let b := max β (e v).1
    have Bi : b<(e t).1 := max_lt BI (e.strictMono VT)
    have BW : ω<(ω:O)^η := by
      exact (opow_one (ω:O)).symm.trans_lt ((isNormal_opow one_lt_omega0).strictMono (lt_of_not_ge J))
    have II : b+ω<(e t).1 := by
      obtain ⟨r,H⟩ := exists_add_of_le (le_max_left β (e v).1)
      have RR : r<(ω:O)^η := (add_lt_add_iff_left β).1 (H.symm.trans_lt (Bi.trans_eq I))
      change (max β (e v).1)+ω < (e t).1
      rw [I,H,add_assoc]
      exact (add_lt_add_iff_left β).2 (isPrincipal_add_omega0_opow η RR BW)
    let w : Set.Iio j := ⟨b+ω,II.trans (e t).2⟩
    let q := e.symm w
    have FI : e q=w := e.apply_symm_apply w
    have QT : q < t := (e.symm.strictMono (show w < e t from II)).trans_eq (e.symm_apply_apply t)
    have VQ : v ≤ q := (e.le_iff_le).1 (by rw [FI]; exact
      show (e v).1 ≤ b+ω from (le_max_right _ _).trans le_self_add)
    exact ⟨q,QT,by rw [FI]; exact (le_max_left _ _).trans le_self_add,
      V.trans_le VQ,.inr (FI.symm ▸ isSuccLimit_add b isSuccLimit_omega0)⟩

theorem first_all_finite_host_weak_branch_and_seeds {R : Rows} (hR : presents (·≤2) false R)
    {T : O} (TH : T < nativeChainIndex 1)
    (TW : WeakCycle R T)
    (Earlier : ∀ b < T,IsEps b→¬limitPhaseIndex b ≤ muVal R b) {j : O}
    (e : WeakCycleUpTo R T ≃o Set.Iio j) :
    ∀ t : WeakCycleUpTo R T,
      t.1=G (e t).1 ∧
      (t.1 < T→Nonempty (WideSeed R t.1)) ∧
      (t.1 < T→((e t).1=0 ∨ IsSuccLimit (e t).1)→Nonempty (RestartAnchor R t.1)) := by
  intro t
  induction t using WellFoundedLT.induction with
  | ind t IH =>
    let i := (e t).1
    have AH : t.1 < nativeChainIndex 1 := t.2.1.trans_lt TH
    obtain ⟨_,E,W⟩ := t.2.2
    rcases Ordinal.zero_or_succ_or_isSuccLimit i with Z|⟨p,J⟩|L
    · have First := first_weak_is_G_zero hR
      let q : WeakCycleUpTo R T := ⟨G 0,First.2 TW,First.1⟩
      have EQ : t.1=G 0 := (le_of_not_gt (fun C=>
        not_lt_zero (Z ▸ (show (e q).1 < i from e.strictMono (show q < t from C))))).antisymm
          (First.2 t.2.2)
      obtain ⟨Anchor,Seed⟩ := first_weak_anchor_and_seed hR
      exact ⟨EQ.trans (congrArg G Z.symm),fun _=>⟨EQ.symm ▸ Seed⟩,fun _ _=>⟨EQ.symm ▸ Anchor⟩⟩
    · have Pi : p < i := (Order.lt_succ p).trans_eq J
      let v : Set.Iio j := ⟨p,Pi.trans (e t).2⟩
      let q := e.symm v
      have FI : e q=v := e.apply_symm_apply v
      have QT : q < t := (e.symm.strictMono (show v < e t from Pi)).trans_eq (e.symm_apply_apply t)
      obtain ⟨Eq,QSeed,QA⟩ := IH q QT
      have Qeq : q.1=G p := Eq.trans (congrArg (fun z : Set.Iio j=>G z.1) FI)
      obtain ⟨S⟩ := QSeed ((show q.1 < t.1 from QT).trans_le t.2.1)
      have LB := weak_after_wide_seed_bounds_next_G hR (Qeq ▸ S) (Qeq ▸ (show q.1 < t.1 from QT)) t.2.2
      let b := G (p+1)
      have BT : b ≤ T := LB.trans t.2.1
      have BW : WeakCycle R b := ⟨BT.trans TH.le,G_eps _,(idx_power (G_eps _)).symm.trans_le
        (G_admits_limit hR _ (BT.trans TH.le))⟩
      let c : WeakCycleUpTo R T := ⟨b,BT,BW⟩
      have Qc : q < c := Qeq.trans_lt (G_normal.strictMono (lt_add_one p))
      have Rank : p<(e c).1 := by
        have H := e.strictMono Qc
        rw [FI] at H
        exact H
      have Up : t ≤ c := e.le_iff_le.1 (show i≤(e c).1 from
        (J.symm.trans (Order.succ_eq_add_one p)).trans_le (add_one_le_of_lt Rank))
      have EqB : t.1=b := (show t.1 ≤ b from Up).antisymm LB
      have EqI : t.1=G i := EqB.trans (congrArg G ((Order.succ_eq_add_one p).symm.trans J))
      refine ⟨EqI,fun _=>EqB.symm ▸ promote_wide_seed_at_next_ordinary_cycle hR (Qeq ▸ S)
        (EqB.symm.trans_lt AH),fun _ H=>?_⟩
      rcases H with H|H
      · exact (not_lt_zero (Pi.trans_eq H)).elim
      · exact (H.add_one_lt Pi).not_ge ((Order.succ_eq_add_one p).symm.trans J).ge |>.elim
    · have C := weak_order_limit_cofinal hR e t L
      have Eq : t.1=G i := by
        apply le_antisymm
        · apply le_of_forall_lt
          intro b B
          obtain ⟨q,Q,QT⟩ := C b B
          exact (Q.trans_eq (IH q QT).1).trans_le (G_normal.monotone (e.strictMono QT).le)
        · rw [G_normal.apply_of_isSuccLimit L]
          refine Ordinal.iSup_le fun u=>?_
          let w : Set.Iio j := ⟨u.1,(show u.1 < i from u.2).trans (e t).2⟩
          let q := e.symm w
          have FI : e q=w := e.apply_symm_apply w
          have QT : q < t := (e.symm.strictMono (show w < e t from u.2)).trans_eq (e.symm_apply_apply t)
          simpa only [FI] using ((IH q QT).1.symm.trans_le QT.le)
      have Both (AT : t.1 < T) : Nonempty (RestartAnchor R t.1 × WideSeed R t.1) := by
        let w (u : i.ToType) : Set.Iio j :=
          ⟨(Ordinal.ToType.mk.symm u).1,(show (Ordinal.ToType.mk.symm u).1 < i from
            (Ordinal.ToType.mk.symm u).2).trans (e t).2⟩
        let q (u : i.ToType) := e.symm (w u)
        let F (u : i.ToType) : O := (q u).1
        have Qt (u : i.ToType) : q u < t :=
          (e.symm.strictMono (show w u < e t from (Ordinal.ToType.mk.symm u).2)).trans_eq (e.symm_apply_apply t)
        have FC (z : O) (Z : z < t.1) : ∃ u,z < F u := by
          obtain ⟨c,Q,CT⟩ := C z Z
          let u := Ordinal.ToType.mk (⟨(e c).1,e.strictMono CT⟩ : Set.Iio i)
          have J : w u=e c := by apply Subtype.ext; simp [w,u]
          exact ⟨u,by simpa only [F,q,J,e.symm_apply_apply] using Q⟩
        let Seed (u : i.ToType) : WideSeed R (F u) :=
          Classical.choice ((IH (q u) (Qt u)).2.1 ((show (q u).1 < t.1 from Qt u).trans AT))
        rcases W.lt_or_eq with Strict|Ordinary
        · have Start := restart_index_admitted hR (AH.trans (nativeChainIndex_lt_A 1)) E Strict
          have D : ∃ n : ℕ,¬phaseIndex t.1 n ≤ muVal R t.1 := by
            by_contra! H
            exact Earlier t.1 AT E ((limit_phase_iff_all_finite AH.le E).2 fun n=>⟨AH.le,E,H n⟩)
          let k := Nat.find D
          have Zero : k≠0 := fun H=>by
            have J := Nat.find_spec D
            change ¬phaseIndex t.1 k ≤ muVal R t.1 at J
            exact J (H.symm ▸ (show phaseIndex t.1 0 ≤ muVal R t.1 by
              simpa only [phaseIndex,phaseExp,Nat.cast_zero,add_zero,restartIndex] using Start))
          obtain ⟨n,K⟩ := Nat.exists_eq_succ_of_ne_zero Zero
          have Below : phaseIndex t.1 n ≤ muVal R t.1 := by
            by_contra! Not
            have J : k ≤ n := Nat.find_min' D (show ¬phaseIndex t.1 n ≤ muVal R t.1 from Not.not_ge)
            rw [K] at J
            exact (Nat.lt_succ_self n).not_ge J
          have Above : muVal R t.1 ≤ phaseIndex t.1 n := by
            have N : ¬phaseIndex t.1 k ≤ muVal R t.1 := Nat.find_spec D
            rw [K] at N
            exact le_of_not_gt fun H=>N (phaseIndex_succ_le_of_lt hR
              (AH.trans (nativeChainIndex_lt_A 1)) E H)
          apply build_finite_phase_anchor_seed hR AH E (Above.antisymm Below) ?_ (fun u=>Qt u) FC Seed
          intro b BA BP
          let z : WeakCycleUpTo R T := ⟨b,BA.le.trans t.2.1,BP.1,BP.2.1,(phase_cycle_strict BP).2.2.le⟩
          have H := (weak_cycle_strict_iff_position_eq_base hR e z).1 (phase_cycle_strict BP).2.2
          have BLim := NativeMuFirstLevel.eps_limit BP.2.1 (one_lt_of_eps BP.2.1).pos
          exact (IH z BA).2.2 (BA.trans AT) (.inr (H.symm ▸ BLim))
        · obtain ⟨β,BI,η,ηP,Align,I,BL⟩ := limit_index_aligned_last_power L
          have iA : i < t.1 := (weak_cycle_position_le_base e t).lt_of_ne
            (fun J=>Ordinary.symm.not_gt ((weak_cycle_strict_iff_position_eq_base hR e t).2 J))
          have ηA : η < t.1 := ((Ordinal.right_le_opow η one_lt_omega0).trans
            (show (ω:O)^η ≤ i by rw [I]; exact le_add_self)).trans_lt iA
          have qA := (principal_of_eps E) (one_lt_of_eps E) ηA
          obtain ⟨r,R,RL,Rη,RA⟩ := anchorable_predecessor_at_weak_limit hR e t BI ηP L I BL qA
          obtain ⟨P⟩ := (IH r R).2.2 ((show r.1 < t.1 from R).trans AT) RA
          exact aligned_weak_limit_anchor_with_wide_seed hR e AH Ordinary.symm ηP I Align RL R Rη
            P (fun u=>Qt u) FC Seed
      refine ⟨Eq,?_,?_⟩
      · intro AT
        obtain ⟨_,S⟩ := Both AT
        exact ⟨S⟩
      · intro AT _
        obtain ⟨P,_⟩ := Both AT
        exact ⟨P⟩

#print axioms first_weak_anchor_and_seed
#print axioms first_all_finite_host_weak_branch_and_seeds
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakBootstrap
