import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakOrder
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleNativeWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsNative
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomClassification
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeWeakCycleRoomOrder DotWilkenBridgeTransfiniteWeakOrder
open DotWilkenBridgeHighStarts
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeLimitWeakSolved
open DotWilkenBridgeUniformRestartArithmetic DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder DotWilkenBridgeUniformRestartComparison
open DotWilkenBridgeUniformRestartReduction
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
noncomputable section
set_option maxHeartbeats 2200000

theorem exact_ordinary_native_wall_at_any_finite_band {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (I : G i<limitBranchPoint) (P : i<G i) :
    let a := G i
    let d := RnWilken2006Veblen.logend i
    muVal R a=a^ω ∧ d<a ∧ lhVal a=a^ω+a*(a*ω+1)+(1+lhVal d) := by
  let a := G i
  let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
  let e := prefixIso G G_normal.strictMono (WeakCycle R)
    (fun b B=>(actual_weak_order_through_first_limit hR).2 b (B.trans I.le))
  let b := e j
  have BE : b.1=a := rfl
  have EI : (e.symm b).1=i := by dsimp only [b]; rw [e.symm_apply_apply]
  let d := RnWilken2006Veblen.logend i
  obtain ⟨BH,E,T⟩ := (actual_weak_order_through_first_limit hR).2 a I.le
    |>.2 ⟨i,rfl⟩
  have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have M := (le_of_not_gt fun X=>by
    have Z := (weak_cycle_strict_iff_position_eq_base hR e.symm b).1 X
    exact P.ne (EI.symm.trans (Z.trans BE))).antisymm T
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  have D : d<a := (RnWilken2006Veblen.logend_le_self i).trans_lt P
  have b1 := one_lt_of_eps E
  have Lim := NativeMuFirstLevel.eps_limit E b1.pos
  have D0 : 1+d<a := (principal_of_eps E) b1 D
  have D1 : 1+(d+1)<a := by rw [←add_assoc]; exact Lim.add_one_lt D0
  have iff (η : O) (L : 1+η<a) : Room R a (kappaVal R (1+η)) ↔ η≤d := by
    change Room R b.1 (kappaVal R (1+η)) ↔ η≤d
    rw [weak_cycle_room_iff_position_divisibility hR e.symm η b L,EI,
      RnWilken2006Veblen.le_logend_iff]
    rcases eq_zero_or_pos η with rfl|L
    · simp
    · simp only [L.ne',false_or]
      exact ⟨fun ⟨Q,W⟩=>⟨W,fun _=>Q⟩,fun ⟨W,Q⟩=>⟨Q L,W⟩⟩
  have Lo := (weak_cycle_room_at_root_iff_room_at_wall hR BH E T
    (zero_lt_one.trans_le le_self_add) D0).1 ((iff d D0).2 le_rfl)
  have Hi : lhVal a≤crest R a+lhVal (1+d) := le_of_not_gt fun N=>by
    have P0 : crest R a+(lhVal (1+d)+1)≤lhVal a := by
      rw [←add_assoc]; exact add_one_le_of_lt N
    have X : (1:O)+(d+1)=(1+d)+1 := by rw [add_assoc]
    have E0 := kappaVal_succ hR ((X.symm.trans_lt D1).trans bA)
    have Q : Room R a (kappaVal R (1+(d+1))) := by
      refine ⟨(kappaVal_strictMono hR D1 bA).trans_eq K,?_⟩
      rw [X,E0]
      simpa only [crest,offset,add_zero,add_assoc] using P0
    exact (lt_add_one d).not_ge ((iff (d+1) D1).1 Q)
  have W : lhVal a=crest R a+lhVal (1+d) :=
    Hi.antisymm (by simpa only [crest,offset,add_zero,add_assoc] using Lo.2)
  have Pow := idx_power E
  have Nu := nuVal_power_exact_through_first_cycles hR bA E
    (le_rfl : a*ω≤a*ω) (mul_pos b1.pos omega0_pos) (Pow.trans_le T)
  change (ω:O)^(a*ω)=a^ω at Pow
  rw [K,Pow] at Nu
  have Abs : a*a^ω=a^ω := by
    rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
  have Eq : nuVal R a (idx a)=a^ω := by rw [idx_power E]; exact Nu.trans Abs
  rw [crest,offset,add_zero,Eq,lhVal_add (b1.trans bA) (D.trans bA),lhVal_one] at W
  exact ⟨M,D,W⟩

theorem exact_positive_native_wall_at_any_finite_band {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {i : O} (B : branch (n+1) i<limitBranchPoint) (P : i<branch (n+1) i) :
    let a := branch (n+1) i
    let d := RnWilken2006Veblen.logend i
    muVal R a=phaseIndex a n ∧ d<a ∧ lhVal a=phaseCrest R a n+lhVal d := by
  let a := branch (n+1) i
  let e := prefixIso (branch (n+1)) (branch_normal _).strictMono (PhaseCycle R n)
    (fun b J=>all_finite_native_phase_sets_exact_through_first_limit hR (J.trans B.le) n)
  let j : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
  let b := e j
  have BE : b.1=a := rfl
  have EI : (e.symm b).1=i := by dsimp only [b]; rw [e.symm_apply_apply]
  have AH := B.trans limit_branch_point_below_host
  have E := branch_eps (n+1) i
  have Low := (all_finite_native_phase_sets_exact_through_first_limit hR B.le n).2 ⟨i,rfl⟩
  have M : muVal R a=phaseIndex a n := by
    apply le_antisymm _ Low.2.2
    by_contra! N
    have X := (phase_cycle_overshoot_iff_position_eq_base hR e.symm b).1 N
    exact P.ne (EI.symm.trans (X.trans BE))
  have W := phase_wall_exact_residual hR e.symm b (show muVal R b.1=phaseIndex b.1 n from M)
  dsimp only at W
  rw [EI,BE] at W
  exact ⟨M,W⟩

theorem weak_below_limit_has_a_terminal_branch {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (A : a<limitBranchPoint) (W : WeakCycle R a) :
    ∃ k : ℕ,∃ i : O, a=branch k i ∧ i<a ∧ muVal R a=(ω:O)^(a*ω+(k:O)) := by
  rcases W.2.2.lt_or_eq with Strict|Ordinary
  · have First := (actual_weak_order_through_first_limit hR).1
    have no : ¬limitPhaseIndex a≤muVal R a := fun C=>A.not_ge (First.2 ⟨W.1,W.2.1,C⟩)
    have D : ∃ n : ℕ,¬phaseIndex a n≤muVal R a := by
      by_contra! H
      exact no ((limit_phase_iff_all_finite W.1 W.2.1).2 fun n=>⟨W.1,W.2.1,H n⟩)
    let k := Nat.find D
    have S := restart_index_admitted hR (W.1.trans_lt (nativeChainIndex_lt_A 1)) W.2.1 Strict
    have Zero : k≠0 := fun H=>by
      have J := Nat.find_spec D
      change ¬phaseIndex a k≤muVal R a at J
      exact J (H.symm ▸ (show phaseIndex a 0≤muVal R a by
        simpa only [phaseIndex,phaseExp,Nat.cast_zero,add_zero,restartIndex] using S))
    obtain ⟨n,K⟩ := Nat.exists_eq_succ_of_ne_zero Zero
    have Below : phaseIndex a n≤muVal R a := by
      by_contra! Not
      have J : k≤n := Nat.find_min' D (show ¬phaseIndex a n≤muVal R a from Not.not_ge)
      rw [K] at J
      exact (Nat.lt_succ_self n).not_ge J
    obtain ⟨i,I⟩ := (all_finite_native_phase_sets_exact_through_first_limit hR A.le n).1
       ⟨W.1,W.2.1,Below⟩
    have Up : muVal R a≤phaseIndex a n := by
      have N : ¬phaseIndex a k≤muVal R a := Nat.find_spec D
      rw [K] at N
      exact le_of_not_gt fun H=>N (phaseIndex_succ_le_of_lt hR (W.1.trans_lt (nativeChainIndex_lt_A 1)) W.2.1 H)
    refine ⟨n+1,i,I.symm,?_,by simpa only [phaseIndex,phaseExp,Nat.cast_add,Nat.cast_one,add_assoc] using Up.antisymm Below⟩
    apply ((branch_normal (n+1)).strictMono.le_apply.trans_eq I).lt_of_ne
    intro Q
    have Fixed : branch (n+1) a=a := Q ▸ I
    have H := (all_finite_native_phase_sets_exact_through_first_limit hR A.le (n+1)).2
      ((range_branch_next_iff_fixed (n+1) a).2 Fixed)
    exact Up.not_gt ((phase_next_iff_index_lt hR (W.1.trans_lt (nativeChainIndex_lt_A 1)) W.2.1).1 H.2.2)
  · obtain ⟨i,I⟩ := (actual_weak_order_through_first_limit hR).2 a A.le |>.1 W
    have Eq : branch 0 i=a := by simpa only [branch,Nat.cast_zero,veblenWith_zero] using I
    refine ⟨0,i,Eq.symm,?_,by rw [←Ordinary,Nat.cast_zero,add_zero,opow_mul,W.2.1]⟩
    apply (G_normal.strictMono.le_apply.trans_eq I).lt_of_ne
    intro Q
    have F : branch 0 a=a := Q ▸ Eq
    have X := (all_finite_native_phase_sets_exact_through_first_limit hR A.le 0).2
      ((range_branch_next_iff_fixed 0 a).2 F)
    exact Ordinary.not_lt (phase_cycle_strict X).2.2

#print axioms exact_ordinary_native_wall_at_any_finite_band
#print axioms exact_positive_native_wall_at_any_finite_band
#print axioms weak_below_limit_has_a_terminal_branch
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsNative
