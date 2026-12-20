import LogicUnity.CrossRepo.DotWilkenBridgeWeakDiagonalSolved

/-!
# Weak order from continuation at earlier diagonals

This factors the induction in `DotWilkenBridgeWeakDiagonalBootstrap` at the
sole use of the first-host assumption. The endpoint needs no seed.
-/

namespace LogicUnity.CrossRepo.WilkenLocation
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
open DotWilkenBridgeLimitWeakBootstrap
open DotWilkenBridgeMixedAnchor DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
noncomputable section
set_option maxHeartbeats 4700000

/-- The exact continuation needed at diagonal hosts strictly below the endpoint. -/
def Continue (R : Rows) (T : O) : Prop :=
  ∀ {a : O}, a < T → IsEps a → a^(ω+1) ≤ muVal R a →
    ∀ {ι : Type} {F : ι → O}, (∀ i,F i < a) → (∀ b < a,∃ i,b < F i) →
      (∀ i,WideSeed R (F i)) → Nonempty (RestartAnchor R a × WideSeed R a)

/-- Parametrized version of Dot's first diagonal induction. -/
theorem branch_and_seeds {R : Rows} (hR : presents (·≤2) false R)
    {T : O} (TH : T < nativeChainIndex 1)
    (TW : WeakCycle R T)
    (post : Continue R T) {j : O}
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
        · by_cases high : t.1^(ω+1) ≤ muVal R t.1
          · exact post AT E high (F:=F) (fun u=>Qt u) FC Seed
          have AA := AH.trans (nativeChainIndex_lt_A 1)
          obtain ⟨v,_,MV⟩ := muVal_exists_opow hR AA E
          have V0 : t.1*ω<v := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1
            ((show (ω:O)^(t.1*ω)=t.1^ω from by rw [opow_mul,show (ω:O)^t.1=t.1 from E]).trans_lt (Strict.trans_eq MV))
          have V1 : v<t.1*ω+t.1 := by
            have H := lt_of_not_ge high
            have Pow : (ω:O)^(t.1*ω+t.1)=t.1^(ω+1) := by
              rw [←mul_add_one,opow_mul,show (ω:O)^t.1=t.1 from E]
            exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1
              (MV.symm.trans_lt (H.trans_eq Pow.symm))
          obtain ⟨d,V⟩ := exists_add_of_le V0.le
          have DA : d<t.1 := (add_lt_add_iff_left _).1 (V.symm.trans_lt V1)
          have DP : 0<d := (add_lt_add_iff_left _).1
            ((show t.1*ω+0=t.1*ω from add_zero _).trans_lt (V0.trans_eq V))
          have EX : muVal R t.1=mixedIndex t.1 d := MV.trans (congrArg ((ω:O)^·) V)
          rcases lt_or_ge d ω with DU|DU
          · obtain ⟨n,J⟩ := lt_omega0.1 DU
            have H : n≠0 := by
              intro H
              exact DP.ne' (by simpa [H] using J)
            obtain ⟨k,K⟩ := Nat.exists_eq_succ_of_ne_zero H
            have EQ : muVal R t.1=phaseIndex t.1 k := by
              rw [EX,mixedIndex,cutExp,J,K,Nat.cast_succ,phaseIndex,phaseExp,add_assoc]
            apply build_finite_phase_anchor_seed hR AH E EQ ?_ (fun u=>Qt u) FC Seed
            intro b BA BP
            let z : WeakCycleUpTo R T := ⟨b,BA.le.trans t.2.1,BP.1,BP.2.1,(phase_cycle_strict BP).2.2.le⟩
            have H := (weak_cycle_strict_iff_position_eq_base hR e z).1 (phase_cycle_strict BP).2.2
            have BLim := NativeMuFirstLevel.eps_limit BP.2.1 (one_lt_of_eps BP.2.1).pos
            exact (IH z BA).2.2 (BA.trans AT) (.inr (H.symm ▸ BLim))
          · exact build_mixed_phase_anchor_seed hR AH E DA DU EX (fun u=>Qt u) FC Seed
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

theorem weak_order_of_continue {R : Rows} (hR : presents (·≤2) false R)
    {T : O} (TH : T < nativeChainIndex 1) (TW : WeakCycle R T) (post : Continue R T) :
    ∀ b≤T, WeakCycle R b ↔ b∈Set.range G := by
  obtain ⟨j,_,⟨e⟩⟩ := exists_weak_cycle_order R T
  intro b B
  constructor
  · intro W
    let q : WeakCycleUpTo R T := ⟨b,B,W⟩
    exact ⟨(e q).1,(branch_and_seeds hR TH TW post e q).1.symm⟩
  · rintro ⟨i,rfl⟩
    have AH := B.trans TH.le
    exact ⟨AH,G_eps i,(idx_power (G_eps i)).symm.trans_le (G_admits_limit hR i AH)⟩

#print axioms branch_and_seeds
#print axioms weak_order_of_continue
end
end LogicUnity.CrossRepo.WilkenLocation
