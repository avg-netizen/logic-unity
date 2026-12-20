import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomAligned
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictNative

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomClassification
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeStrictRoomOrder DotWilkenBridgeStrictRoomOvershootIndex DotWilkenBridgeStrictRoomAligned
open DotWilkenBridgeFiniteStrictIndex DotWilkenBridgeFiniteStrictAdvance DotWilkenBridgeFiniteStrictPlant
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily DotWilkenBridgeWideRestartSeed
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 3100000

theorem strict_order_before_overshoot_is_derivative {R : Rows}
    (hR : presents (· ≤ 2) false R) {s j : O}
    (M : IsLeast {b : O | Overshoot R b} s)
    (e : StrictCycleUpTo R s ≃o Set.Iio j) :
    ∀ (i : Set.Iio j), (e.symm i).1 < s →
      (e.symm i).1=deriv G i.1 ∧ Nonempty (RestartAnchor R (e.symm i).1 × WideSeed R (e.symm i).1) := by
  let b (i : Set.Iio j) := e.symm i
  have eB (i : Set.Iio j) : e (b i)=i := e.apply_symm_apply i
  have bLT (i k : Set.Iio j) (L : i.1 < k.1) : (b i).1 < (b k).1 :=
    e.symm.strictMono (show i < k from L)
  have bLE (i k : Set.Iio j) (L : i.1 ≤ k.1) : (b i).1 ≤ (b k).1 :=
    e.symm.monotone (show i ≤ k from L)
  have pS : point^ω < muVal R point := by
    have L := (firstChartBeyondCycle_spec hR).1.2.2
    rw [DotWilkenBridgeTransfiniteOrdinaryAdvance.first_strict_native_restart_eq_arithmetic hR,
      opow_mul,point_eps] at L
    exact L
  have pMin (a : O) (S : StrictCycle R a) : point ≤ a := by
    have F := (firstChartBeyondCycle_spec hR).2
      ⟨S.1.trans_lt (nativeChainIndex_lt_A 1),S.2.1,(idx_power S.2.1).trans_lt S.2.2⟩
    rwa [DotWilkenBridgeTransfiniteOrdinaryAdvance.first_strict_native_restart_eq_arithmetic hR] at F
  let p : StrictCycleUpTo R s := ⟨point,pMin s M.1.1,(pMin s M.1.1).trans M.1.1.1,point_eps,pS⟩
  have PP : (e p).1=0 := by
    by_contra! N
    have n0 := pos_iff_ne_zero.2 N
    let i : Set.Iio j := ⟨0,n0.trans (e p).2⟩
    have L : e.symm i < p := (e.symm.strictMono (show i < e p from n0)).trans_eq (e.symm_apply_apply p)
    exact (show (e.symm i).1 < point from L).not_ge (pMin _ (e.symm i).2.2)
  intro i
  induction i using WellFoundedLT.induction with
  | ind i IH =>
    intro BS
    change (b i).1=deriv G i.1 ∧ Nonempty (RestartAnchor R (b i).1 × WideSeed R (b i).1)
    rcases Ordinal.zero_or_succ_or_isSuccLimit i.1 with Z|⟨k,J⟩|IL
    · have H : i=e p := Subtype.ext (Z.trans PP.symm)
      subst i
      simp only [b,e.symm_apply_apply,PP]
      exact ⟨rfl,⟨Classical.choice (initial_restart_anchor hR),Classical.choice
        (physical_seed_at_first_restart_below_three_chain hR)⟩⟩
    · have K0 : k+1=i.1 := (Order.succ_eq_add_one k).symm.trans J
      have KI : k < i.1 := (lt_add_one k).trans_eq K0
      let v : Set.Iio j := ⟨k,KI.trans i.2⟩
      have V : v < i := KI
      obtain ⟨Eq,⟨Q,S⟩⟩ := IH v V ((bLT v i KI).trans BS)
      have BI : (b v).1 < nativeChainIndex 1 := (bLT v i KI).trans (BS.trans_le M.1.1.1)
      have S0 : (deriv G k)^ω < muVal R (deriv G k) := Eq ▸ (b v).2.2.2.2
      have Next := native_next_strict_after_derivative hR (Eq ▸ BI) S0 ⟨Eq ▸ S⟩ ⟨Eq ▸ Q⟩
      have X : deriv G (k+1) ≤ (b i).1 := Next.2
        ⟨Eq.symm.trans_lt (bLT v i KI),⟨(b i).2.2.1,(b i).2.2.2.1,(b i).2.2.2.2.le⟩,(b i).2.2.2.2⟩
      let c : StrictCycleUpTo R s := ⟨deriv G (k+1),X.trans (b i).2.1,Next.1.2.1.1,Next.1.2.1.2.1,Next.1.2.2⟩
      have Vc : b v < c := Eq.trans_lt Next.1.1
      have EC : k < (e c).1 := by
        have O := e.strictMono Vc
        rw [eB] at O
        exact O
      have IC : i ≤ e c := by change i.1 ≤ (e c).1; rw [←K0]; exact add_one_le_of_lt EC
      have C : (b i).1 ≤ deriv G (k+1) := by
        have A := e.symm.monotone IC
        rw [e.symm_apply_apply] at A
        exact A
      have L := C.antisymm X
      have Fix : G (deriv G k)=deriv G k := deriv_fp G_normal k
      obtain ⟨Q',S'⟩ := plant_next_strict_with_cofinal_wide_seed hR Next Fix S0 ⟨Eq ▸ S⟩ (Eq ▸ Q)
      exact ⟨L.trans (congrArg (deriv G) K0),L.symm ▸ ⟨Q',S'⟩⟩
    · have Dn := isNormal_deriv G
      have Path : (b i).1=deriv G i.1 := by
        apply le_antisymm
        · apply le_of_forall_lt
          intro z Z
          have Cof := (cofinal_strict_cycle_order_iff hR e (b i) (fun _=>True)).2
          have ip : 0 < (e (b i)).1 := by rw [eB]; exact IL.pos
          obtain ⟨c,zc,L,_⟩ := Cof ⟨ip,fun k K=>by
            rw [eB] at K
            let w : Set.Iio j := ⟨k+1,(IL.add_one_lt K).trans i.2⟩
            refine ⟨w,lt_add_one _,?_,trivial⟩
            rw [eB]
            exact IL.add_one_lt K⟩ z Z
          have L' : e c < i := by simpa only [eB] using e.strictMono L
          have F := (IH (e c) L' (by simpa only [b,e.symm_apply_apply] using
            (show c.1 < (b i).1 from L).trans BS)).1
          rw [e.symm_apply_apply] at F
          exact zc.trans_le (F.trans_le (Dn.monotone L'.le))
        · rw [Dn.apply_of_isSuccLimit IL]
          apply Ordinal.iSup_le
          intro (k : Set.Iio i.1)
          let w : Set.Iio j := ⟨k.1, (show k.1 < j from k.2.trans i.2)⟩
          have WI : w < i := k.2
          have Eq := (IH w WI ((bLT w i WI).trans BS)).1
          exact Eq.symm.trans_le (bLE w i WI.le)
      obtain ⟨β,BL,η,ηP,D,Eq,_⟩ := limit_index_aligned_last_power IL
      let q : Set.Iio j := ⟨β,BL.trans i.2⟩
      have QI : q < i := BL
      obtain ⟨Q,_⟩ := (IH q QI ((bLT q i QI).trans BS)).2
      let w (k : i.1.ToType) : Set.Iio j :=
        ⟨(Ordinal.ToType.mk.symm k).1,(show (Ordinal.ToType.mk.symm k).1 < j from (Ordinal.ToType.mk.symm k).2.trans i.2)⟩
      have WI (k) : w k < i := (Ordinal.ToType.mk.symm k).2
      let F (k : i.1.ToType) := (b (w k)).1
      let S (k : i.1.ToType) : WideSeed R (F k) :=
        (Classical.choice (IH (w k) (WI k) ((bLT _ _ (WI k)).trans BS)).2).2
      have FC (z : O) (Z : z < (b i).1) : ∃ k,z < F k := by
        rw [Path,Dn.apply_of_isSuccLimit IL] at Z
        obtain ⟨k,K⟩ := Ordinal.lt_iSup_iff.1 Z
        let t : i.1.ToType := Ordinal.ToType.mk k
        have E := (IH (w t) (WI t) ((bLT _ _ (WI t)).trans BS)).1
        have T : k.1=(w t).1 := by
          change k.1=(Ordinal.ToType.mk.symm (Ordinal.ToType.mk k)).1
          rw [Ordinal.ToType.mk.symm_apply_apply]
        exact ⟨t,(K.trans_eq (congrArg (deriv G) T)).trans_eq E.symm⟩
      have iEq : (e (b i)).1=β+(ω:O)^η := by rw [eB]; exact Eq
      have BI : β ≤ (e (b q)).1 := by rw [eB]
      obtain ⟨Q',S'⟩ := aligned_strict_order_anchor hR M e BS ηP iEq D BI
        (bLT q i QI) Q (fun k=>bLT (w k) i (WI k)) FC S
      exact ⟨Path,⟨Q',S'⟩⟩

#print axioms strict_order_before_overshoot_is_derivative
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomClassification
