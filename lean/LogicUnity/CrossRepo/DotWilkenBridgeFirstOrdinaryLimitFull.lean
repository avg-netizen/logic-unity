import LogicUnity.CrossRepo.DotWilkenBridgeFiniteCycleIteration
import LogicUnity.CrossRepo.DotWilkenBridgeCycleOrderCofinality
import LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstOrdinaryLimitFull
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps point_lt_BHO)
open DotWilkenBridgeBeforeFirstRestartBranch (ordinary_G_branch_cycle_limit_wilken)
open DotWilkenBridgeFiniteCycleIteration DotWilkenBridgeCycleOrderCofinality
open DotWilkenBridgeNativeCycleLimitRoom (idx_power)
open DotWilkenBridgeFullCommonNu DotWilkenBridgeOrdinaryWallLogEnd
open AnswerCoreFirstChainThreshold
open Wilken2021W98RecursiveEmptyScopeKappa
noncomputable section
set_option maxHeartbeats 2600000

theorem ordinary_mu_through_first_limit {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (I : i≤ω) : ExactCycle R (G i) := by
  have B := (G_normal.monotone I).trans_lt (first_limit_ordinary_before_restart hR)
  have H := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have E := G_eps i
  have Lo := (idx_power E).symm.trans_le (G_admits_limit hR i H.le)
  refine ⟨B,E,Lo.antisymm' (le_of_not_gt fun J=>?_ )⟩
  exact B.not_ge ((firstChartBeyondCycle_spec hR).2 ⟨H.trans (nativeChainIndex_lt_A 1),E,
    (idx_power E).trans_lt J⟩)

def native_ordinary_cycle_order_through_first_limit {R : Rows}
    (hR : presents (·≤2) false R) (i : O) (I : i≤ω) :
    Set.Iio (i+1) ≃o CycleUpTo R (G i) := by
  let f (x : Set.Iio (i+1)) : CycleUpTo R (G i) :=
    ⟨G x.1,G_normal.monotone (Order.lt_add_one_iff.1 x.2),
      ordinary_mu_through_first_limit hR ((Order.lt_add_one_iff.1 x.2).trans I)⟩
  have inj : Function.Injective f := fun a b H=>
    Subtype.ext (G_normal.strictMono.injective (congrArg Subtype.val H))
  have surj : Function.Surjective f := by
    intro a
    rcases a.2.1.lt_or_eq with L|J
    · have aH := a.2.2.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
      obtain ⟨j,J⟩ := first_limit_ordinary_no_extras hR a.1
        (L.trans_le (G_normal.monotone I)) aH a.2.2.2.1 a.2.2.2.2
      have W := G_normal.strictMono.lt_iff_lt.1 (J.trans_lt L)
      exact ⟨⟨j,W.trans (lt_add_one _)⟩,Subtype.ext J⟩
    · exact ⟨⟨i,Set.mem_Iio.mpr (lt_add_one i)⟩,Subtype.ext J.symm⟩
  exact { Equiv.ofBijective f ⟨inj,surj⟩ with
    map_rel_iff' := fun {x y}=>G_normal.strictMono.le_iff_le }

theorem ordinary_full_nu_and_actual_wall_formula {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (I : i≤ω) :
    let a := G i
    kappaVal R a=a ∧ muVal R a=muBase 1 a ∧
      (∀ b≤muVal R a,nuVal R a b=fixedOps.nu [a] b) ∧
      lhVal a=a^ω+a*(a*ω+1)+(1+lhVal (RnWilken2006Veblen.logend i)) := by
  let a := G i
  obtain ⟨B,E,M⟩ := ordinary_mu_through_first_limit hR I
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have AP := B.trans_le (DotWilkenBridgeFirstRestartUpper.first_native_restart_le_point hR)
  have aB := AP.trans point_lt_BHO
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have N := M.trans (ordinary_G_branch_cycle_limit_wilken AP).symm
  refine ⟨K,N,fun b H=>native_repaired_nu_entire_common_domain hR aA E aB.le K b H
    (H.trans_eq N),?_⟩
  let q := native_ordinary_cycle_order_through_first_limit hR i I
  let x : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
  have J := (exact_native_cycle_wall_from_its_order_position hR q.symm (q x)).2
  have F : q.symm (q x)=x := q.symm_apply_apply _
  rw [F] at J
  exact J

open Wilken2021W99UniformFiniteKappaTail (global_nat)

private theorem finite_native_logend (n : Nat) : RnWilken2006Veblen.logend (n:O)=0 := by
  cases n with
  | zero => simp
  | succ n =>
    apply nonpos_iff_eq_zero.1
    by_contra! H
    have P : (0:O)<(n+1:Nat) := by exact_mod_cast Nat.succ_pos n
    have D := (RnWilken2006Veblen.le_logend_iff_opow_dvd P 1).1 (one_le_iff_pos.2 H)
    rw [opow_one] at D
    exact (natCast_lt_omega0 (n+1)).not_ge (Ordinal.le_of_dvd P.ne' D)

private theorem finite_wilken_logend (n : Nat) : logend (n:O)=0 := by
  cases n with
  | zero => simp [logend]
  | succ n => rw [Nat.cast_succ, logend_add_one]

private theorem omega_native_logend : RnWilken2006Veblen.logend (ω:O)=1 := by
  have P := RnWilken2006Veblen.le_logend_iff_opow_dvd (α := (ω:O)) omega0_pos
  apply le_antisymm
  · by_contra! H
    have D := (P _).1 (Order.add_one_le_of_lt H)
    apply ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (1:O))).not_ge
    simpa only [opow_one] using Ordinal.le_of_dvd omega0_ne_zero D
  · exact (P 1).2 (by rw [opow_one])

private theorem omega_wilken_logend : logend (ω:O)=1 := by
  rw [logend,if_neg omega0_ne_zero]
  change log ω (tEnd ω)=1
  rw [tEnd_of_principal isPrincipal_add_omega0 omega0_ne_zero]
  simpa only [opow_one] using (log_opow one_lt_omega0 (1:O) : log (ω:O) ((ω:O)^(1:O))=1)

private theorem finite_tracking_total (n : Nat) : (trackingPair [] (n:O)).total=(n:O) := by
  have H := (natCast_lt_omega0 n).trans omega0_lt_omega_one
  rw [trackingPair,if_pos rfl,dif_pos H,global_nat n H]
  change (n:O)+0=(n:O)
  exact add_zero _

private theorem logend_residuals_match {i : O} (I : i≤ω) :
    lhVal (RnWilken2006Veblen.logend i)=(trackingPair [] (logend i)).total := by
  rcases I.lt_or_eq with L|rfl
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 L
    rw [finite_native_logend,finite_wilken_logend,lhVal_zero,←Nat.cast_zero,finite_tracking_total]
  · rw [omega_native_logend,omega_wilken_logend,lhVal_one]
    simpa only [Nat.cast_one] using (finite_tracking_total 1).symm

theorem full_agreement_at_finite_and_first_limit_ordinary_cycles {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (I : i≤ω) :
    let a := G i
    kappaVal R a=a ∧ muVal R a=muBase 1 a ∧
      (∀ b≤muVal R a,nuVal R a b=fixedOps.nu [a] b) ∧
      lhVal a=(trackingPair [] a).total := by
  obtain ⟨K,M,N,W⟩ := ordinary_full_nu_and_actual_wall_formula hR I
  have AP := (ordinary_mu_through_first_limit hR I).1.trans_le
    (DotWilkenBridgeFirstRestartUpper.first_native_restart_le_point hR)
  exact ⟨K,M,N,by rw [W,ordinary_G_wall_exact_logend AP,logend_residuals_match I]⟩

section Numeric
open R1Calculator
private def oneCode : NONote := ⟨.oadd .zero 1 .zero,by decide⟩
private def twoCode : NONote := ⟨.oadd .zero 2 .zero,by decide⟩
private def threeCode : NONote := ⟨.oadd .zero 3 .zero,by decide⟩
theorem numeric_one_wall : endpoint oneCode.val=oneCode.val := by decide
theorem numeric_two_wall : endpoint twoCode.val=twoCode.val := by decide
theorem numeric_two_three : intervalCheck twoCode threeCode=false := by decide
end Numeric

#print axioms ordinary_mu_through_first_limit
#print axioms native_ordinary_cycle_order_through_first_limit
#print axioms ordinary_full_nu_and_actual_wall_formula
#print axioms full_agreement_at_finite_and_first_limit_ordinary_cycles
#print axioms numeric_one_wall
#print axioms numeric_two_wall
#print axioms numeric_two_three
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstOrdinaryLimitFull
