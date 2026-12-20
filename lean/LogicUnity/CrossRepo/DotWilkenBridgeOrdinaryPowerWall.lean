import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryFiniteOmegaBlocks
import LogicUnity.CrossRepo.DotWilkenBridgeCycleOrderCofinality

namespace LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryPowerWall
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
open DotWilkenBridgeOrdinaryOmegaBlock DotWilkenBridgeOrdinaryFiniteOmegaBlocks
open DotWilkenBridgeNativeCycleLimitAssembly (nu_limit_power)
open DotWilkenBridgeNativeCycleLimitRoom (Room idx offset)
open private finite_tracking_total from LogicUnity.CrossRepo.DotWilkenBridgeFirstOrdinaryLimitFull
noncomputable section
set_option maxHeartbeats 2600000

def native_ordinary_cycle_order_at_no_extra_frontier {R : Rows}
    (hR : presents (·≤2) false R) (i : O) (B : G i<FirstChartBeyondCycle R) (C : OnlyOrdinaryBelow R (G i)) :
    Set.Iio (i+1) ≃o CycleUpTo R (G i) := by
  let f (x : Set.Iio (i+1)) : CycleUpTo R (G i) :=
    ⟨G x.1,G_normal.monotone (Order.lt_add_one_iff.1 x.2),
      ordinary_exact_cycle_of_before_restart hR ((G_normal.monotone (Order.lt_add_one_iff.1 x.2)).trans_lt B)⟩
  have inj : Function.Injective f := fun a b H=>
    Subtype.ext (G_normal.strictMono.injective (congrArg Subtype.val H))
  have surj : Function.Surjective f := by
    intro a
    rcases a.2.1.lt_or_eq with L|J
    · have aH := a.2.2.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
      obtain ⟨j,J⟩ := C a.1 L aH a.2.2.2.1 a.2.2.2.2
      have W := G_normal.strictMono.lt_iff_lt.1 (J.trans_lt L)
      exact ⟨⟨j,W.trans (lt_add_one _)⟩,Subtype.ext J⟩
    · exact ⟨⟨i,Set.mem_Iio.mpr (lt_add_one i)⟩,Subtype.ext J.symm⟩
  exact { Equiv.ofBijective f ⟨inj,surj⟩ with
    map_rel_iff' := fun {x y}=>G_normal.strictMono.le_iff_le }

theorem ordinary_full_nu_and_wall_at_no_extra_frontier {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (B : G i<FirstChartBeyondCycle R)
    (C : OnlyOrdinaryBelow R (G i)) :
    let a := G i
    kappaVal R a=a ∧ muVal R a=muBase 1 a ∧
      (∀ b≤muVal R a,nuVal R a b=fixedOps.nu [a] b) ∧
      lhVal a=a^ω+a*(a*ω+1)+(1+lhVal (RnWilken2006Veblen.logend i)) := by
  let a := G i
  obtain ⟨_,E,M⟩ := ordinary_exact_cycle_of_before_restart hR B
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have AP := B.trans_le (DotWilkenBridgeFirstRestartUpper.first_native_restart_le_point hR)
  have aB := AP.trans point_lt_BHO
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have N := M.trans (ordinary_G_branch_cycle_limit_wilken AP).symm
  refine ⟨K,N,fun b H=>native_repaired_nu_entire_common_domain hR aA E aB.le K b H
    (H.trans_eq N),?_⟩
  let q := native_ordinary_cycle_order_at_no_extra_frontier hR i B C
  let x : Set.Iio (i+1) := ⟨i,lt_add_one i⟩
  have J := (exact_native_cycle_wall_from_its_order_position hR q.symm (q x)).2
  have F : q.symm (q x)=x := q.symm_apply_apply _
  rw [F] at J
  exact J

theorem native_logend_of_power (t : O) : RnWilken2006Veblen.logend ((ω:O)^t)=t := by
  have P := opow_pos t omega0_pos
  apply le_antisymm
  · have D := (RnWilken2006Veblen.le_logend_iff_opow_dvd P _).1 le_rfl
    exact (opow_le_opow_iff_right one_lt_omega0).1 (Ordinal.le_of_dvd P.ne' D)
  · exact (RnWilken2006Veblen.le_logend_iff_opow_dvd P t).2 dvd_rfl

theorem wilken_logend_of_power (t : O) : logend ((ω:O)^t)=t := by
  have P := opow_pos t omega0_pos
  exact (isNormal_opow one_lt_omega0).strictMono.injective
    (opow_logend_of_principal (isPrincipal_add_omega0_opow _) P.ne')

theorem full_agreement_at_finite_power_position {R : Rows}
    (hR : presents (·≤2) false R) (n : Nat) (B : G ((ω:O)^(n:O))<FirstChartBeyondCycle R)
    (C : OnlyOrdinaryBelow R (G ((ω:O)^(n:O)))) :
    let a := G ((ω:O)^(n:O))
    kappaVal R a=a ∧ muVal R a=muBase 1 a ∧
      (∀ b≤muVal R a,nuVal R a b=fixedOps.nu [a] b) ∧
      lhVal a=(trackingPair [] a).total ∧
      lhVal a=a^ω+a*(a*ω+1)+(1+(n:O)) := by
  obtain ⟨K,M,N,W⟩ := ordinary_full_nu_and_wall_at_no_extra_frontier hR B C
  rw [native_logend_of_power,lhVal_nat] at W
  have AP := B.trans_le (DotWilkenBridgeFirstRestartUpper.first_native_restart_le_point hR)
  refine ⟨K,M,N,?_,W⟩
  rw [W,ordinary_G_wall_exact_logend AP,wilken_logend_of_power,finite_tracking_total]

theorem omega_opow_two : (ω:O)^(2:O)=ω*ω := by
  rw [←one_add_one_eq_two,opow_add,opow_one]

theorem omega_squared_ordinary_full_agreement {R : Rows}
    (hR : presents (·≤2) false R) :
    let a := G (ω*(ω:O))
    kappaVal R a=a ∧ muVal R a=muBase 1 a ∧
      (∀ b≤muVal R a,nuVal R a b=fixedOps.nu [a] b) ∧
      lhVal a=(trackingPair [] a).total ∧ lhVal a=a^ω+a*(a*ω+1)+3 := by
  have Eq : (ω:O)^((2:Nat):O)=ω*ω := by exact_mod_cast omega_opow_two
  have P := full_agreement_at_finite_power_position hR 2
  rw [Eq] at P
  have J := P (omega_squared_ordinary_before_restart hR) (omega_squared_ordinary_no_extras hR)
  simpa only [Nat.cast_ofNat,show (1:O)+2=3 by
    rw [←one_add_one_eq_two,←add_assoc,one_add_one_eq_two,two_add_one_eq_three]] using J

section Numeric
open R1Calculator
private def three : NONote := ⟨.oadd .zero 3 .zero,by decide⟩
private def four : NONote := ⟨.oadd .zero 4 .zero,by decide⟩
theorem numeric_three_wall : endpoint three.val=three.val := by decide
theorem numeric_three_four : intervalCheck three four=false := by decide
end Numeric

#print axioms native_ordinary_cycle_order_at_no_extra_frontier
#print axioms full_agreement_at_finite_power_position
#print axioms omega_squared_ordinary_full_agreement
#print axioms numeric_three_wall
#print axioms numeric_three_four
end
end LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryPowerWall
