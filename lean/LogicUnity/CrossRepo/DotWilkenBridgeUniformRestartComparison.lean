import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartOrder
import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomExactResidual

namespace LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartComparison
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder DotWilkenBridgeUniformRestartArithmetic
open DotWilkenBridgeNativeSecondTower (G G_eps G_normal G_admits_limit strict_at_cycle_limit_of_normal_fixed)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeStrictRoomCore
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2600000

theorem branch_fixed_by_earlier {k l : ℕ} (K : k<l) (i : O) :
    branch k (branch l i)=branch l i := by
  have L : ((l:ℕ):O)≠0 := (zero_le.trans_lt (show (k:O)<(l:O) by exact_mod_cast K)).ne'
  have W : branch l i∈Set.range (veblenWith G (l:O)) := ⟨i,rfl⟩
  exact (mem_range_veblenWith G_normal L).1 W (k:O) (by exact_mod_cast K)

theorem rank_lower_of_increasing_initial {f : O→O} {a : O}
    (M : ∀ i j : O, i<j → j≤a → f i<f j) :
    ∀ i : O, i≤a → i≤f i := by
  intro i
  induction i using Ordinal.lt_wf.induction with
  | h i I =>
    intro H
    by_contra! V
    exact (M (f i) i V H).not_ge (I (f i) V (V.le.trans H))

theorem phase_cycle_at_all_arithmetic_branch_sites {R : Rows} (hR : presents (·≤2) false R) :
    ∀ (n : ℕ) (i : O), branch (n+1) i≤nativeChainIndex 1 →
      PhaseCycle R n (branch (n+1) i) := by
  intro n
  induction n with
  | zero =>
    intro i A
    let a := branch (0+1) i
    have F : G a=a := by
      change G (branch 1 i)=branch 1 i
      have C := branch_fixed_by_earlier (k:=0) (l:=1) (by decide) i
      simpa only [branch,Nat.cast_zero,veblenWith_zero] using C
    have E : IsEps a := branch_eps 1 i
    have S : a^ω<muVal R a := (idx_power E).symm.trans_lt
      (strict_at_cycle_limit_of_normal_fixed hR G G_normal G_eps (G_admits_limit hR) F A)
    have Q := restart_index_admitted hR (A.trans_lt (nativeChainIndex_lt_A 1)) E S
    exact ⟨A,E,by simpa only [phaseIndex,phaseExp,Nat.cast_zero,add_zero,restartIndex] using Q⟩
  | succ n IH =>
    intro i A
    let a := branch (n+1+1) i
    have F : branch (n+1) a=a := branch_fixed_by_earlier (k:=n+1) (l:=n+1+1) (Nat.lt_succ_self _) i
    have Base (j : O) (J : j≤a) : PhaseCycle R n (branch (n+1) j) :=
      IH j (((branch_normal _).monotone J).trans (F.le.trans A))
    have AA : a≤nativeChainIndex 1 := A
    have E := branch_eps (n+1+1) i
    have B : PhaseCycle R n a := F ▸ Base a le_rfl
    obtain ⟨c,_,⟨e⟩⟩ := exists_phase_cycle_order R n a
    let u : PhaseCycleUpTo R n a := ⟨a,le_rfl,B⟩
    let x (j : O) (J : j≤a) : PhaseCycleUpTo R n a :=
      ⟨branch (n+1) j,((branch_normal _).monotone J).trans F.le,Base j J⟩
    let f (j : O) : O := if J : j≤a then (e (x j J)).1 else 0
    have M (j k : O) (L : j<k) (K : k≤a) : f j<f k := by
      dsimp only [f]
      rw [dif_pos (L.le.trans K),dif_pos K]
      exact e.strictMono (show x j (L.le.trans K)<x k K from (branch_normal _).strictMono L)
    have Rk : a≤f a := rank_lower_of_increasing_initial M a le_rfl
    have X : x a le_rfl=u := Subtype.ext F
    have EQ : (e u).1=a := (phase_cycle_position_le_base e u).antisymm
      (by simpa only [f,dif_pos le_rfl,X] using Rk)
    have S := (phase_cycle_overshoot_iff_position_eq_base hR e u).2 EQ
    exact ⟨AA,E,(phase_next_iff_index_lt hR (AA.trans_lt (nativeChainIndex_lt_A 1)) E).2 S⟩

theorem native_first_phase_is_no_later_than_arithmetic {R : Rows} (hR : presents (·≤2) false R)
    (n : ℕ) :
    ∃ a, IsLeast {a : O | PhaseCycle R n a} a ∧ a≤branch (n+1) 0 := by
  let H := nativeChainIndex 1
  obtain ⟨_,HE,M⟩ := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1
  have PH : PhaseCycle R n H := ⟨le_rfl,HE,(phaseIndex_lt_next_eps HE n).le.trans M⟩
  have Least := isLeast_csInf (show {a : O | PhaseCycle R n a}.Nonempty from ⟨H,PH⟩)
  refine ⟨_,Least,?_⟩
  rcases le_or_gt (branch (n+1) 0) H with B|B
  · exact Least.2 (phase_cycle_at_all_arithmetic_branch_sites hR n 0 B)
  · exact (Least.2 PH).trans B.le

theorem all_finite_landmarks_repaired_and_native_lower {R : Rows}
    (hR : presents (·≤2) false R) (n : ℕ) :
    let a := branch (n+1) 0
    muBase 1 a=phaseIndex a n ∧
      (a≤nativeChainIndex 1 → muBase 1 a≤muVal R a) := by
  let a := branch (n+1) 0
  have L : a<branch (n+1+1) 0 := by
    have F := branch_fixed_by_earlier (k:=n+1) (l:=n+1+1) (Nat.lt_succ_self _) 0
    exact (branch_normal _).strictMono (one_lt_of_eps (branch_eps (n+1+1) 0)).pos |>.trans_eq F
  have E : muBase 1 a=phaseIndex a n := by
    have H := finite_branch_repaired_mu (k:=n+1) (i:=0) L
    simpa only [phaseIndex,phaseExp,Nat.cast_add,Nat.cast_one,add_assoc] using H
  exact ⟨E,fun B=>E.trans_le (phase_cycle_at_all_arithmetic_branch_sites hR n 0 B).2.2⟩

theorem phase_wall_exact_residual {R : Rows} (hR : presents (·≤2) false R)
    {a j : O} {n : ℕ} (e : PhaseCycleUpTo R n a ≃o Set.Iio j)
    (b : PhaseCycleUpTo R n a) (M : muVal R b.1=phaseIndex b.1 n) :
    let d := RnWilken2006Veblen.logend (e b).1
    d<b.1 ∧ lhVal b.1=phaseCrest R b.1 n+lhVal d := by
  let i := (e b).1
  let d := RnWilken2006Veblen.logend i
  obtain ⟨BH,E,S⟩ := b.2.2
  have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  have IB : i<b.1 := (phase_cycle_position_le_base e b).lt_of_ne fun Eq=>
    M.not_gt ((phase_cycle_overshoot_iff_position_eq_base hR e b).2 Eq)
  have D : d<b.1 := (RnWilken2006Veblen.logend_le_self i).trans_lt IB
  have D1 : d+1<b.1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D
  have iff (η : O) (ηB : η<b.1) :
      PhaseRoom R b.1 n (kappaVal R η) ↔ η≤d := by
    rw [phase_cycle_room_iff_position_divisibility hR e η b ηB,RnWilken2006Veblen.le_logend_iff]
    rcases eq_zero_or_pos η with rfl|L
    · simp
    · simp only [L.ne',false_or]
      exact ⟨fun ⟨A,B⟩=>⟨B,fun _=>A⟩,fun ⟨B,A⟩=>⟨A L,B⟩⟩
  have L := (phase_room_at_root_iff_wall hR BH E S D).1 ((iff d D).2 le_rfl)
  have U : lhVal b.1≤phaseCrest R b.1 n+lhVal d := le_of_not_gt fun N=>by
    have P : phaseCrest R b.1 n+(lhVal d+1)≤lhVal b.1 := by
      rw [←add_assoc]; exact add_one_le_of_lt N
    have E0 := kappaVal_succ hR (D1.trans bA)
    have T : PhaseRoom R b.1 n (kappaVal R (d+1)) := by
      refine ⟨(kappaVal_strictMono hR D1 bA).trans_eq K,?_⟩
      rwa [E0]
    exact (lt_add_one d).not_ge ((iff (d+1) D1).1 T)
  exact ⟨D,U.antisymm L.2⟩

#print axioms phase_cycle_at_all_arithmetic_branch_sites
#print axioms native_first_phase_is_no_later_than_arithmetic
#print axioms all_finite_landmarks_repaired_and_native_lower
#print axioms phase_wall_exact_residual
end
end LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartComparison
