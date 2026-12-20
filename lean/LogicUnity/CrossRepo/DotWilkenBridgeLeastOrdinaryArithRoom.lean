import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartRawTest
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryRepairedWall
import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
import LogicUnity.CrossRepo.DotWilkenBridgeRestartStrictArithWall
import LogicUnity.CrossRepo.DotWilkenBridgeRestartCycleHostClassification

namespace LogicUnity.CrossRepo.DotWilkenBridgeLeastOrdinaryArithRoom
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open DotWilkenBridgeSecondTowerTheta (point point_lt_BHO)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeOrdinaryWallLogEnd
open DotWilkenBridgeNativeResidualUsesEarlierWall
open DotWilkenBridgeRestartStrictArithWall
open DotWilkenBridgeRestartCycleHostClassification
open DotWilkenBridgeFirstRestartUpper
open DotWilkenBridgeLeastNativeRoomWall
open DotWilkenBridgeEpsilonGridIdentity
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W197PublicScopeProjection (virtual_state_is_global)
open DotWilkenBridgeDepthCone
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open private i_lt_G_before_fixed from LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
noncomputable section
set_option maxHeartbeats 1800000

theorem arithmetic_empty_scope_wall_below_epsilon {x z : O}
    (E : IsEps x) (H : x≤towerID 1) (Z : z<x) :
    (trackingPair [] z).total<x := by
  have I := Z.trans (eps_first_sector_bho_inf H)
  let u : State primaryBlock := ⟨.unit,z,trivial,
    by change z ≤ infOp primaryBlock.floor; rw [primary_floor]; exact I.le,
    by change z < infOp primaryBlock.floor; rw [primary_floor]; exact I⟩
  have ub : u.stack.base < x := by change primaryBlock.floor < x; rw [primary_floor]; exact one_lt_of_eps E
  have ct : z < (ω₁:O) := I.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  obtain ⟨k,dp⟩ := local_kappa_depth_below primary_floor E H u Z ub
  rw [trackingPair,if_pos rfl,dif_pos ct,←virtual_state_is_global u rfl ct]
  exact (principal_of_eps E) k dp

def ArithCycleRoom (m a : O) : Prop :=
  IsEps a ∧ a<point ∧ m<a ∧
  a^ω+a*(a*ω+1)+m≤(trackingPair [] a).total

theorem least_repaired_room_host_of_earlier_epsilon {x : O}
    (E : IsEps x) (I : G ((ω:O)^x)<point) (W : (ω:O)≤(trackingPair [] x).total) :
    IsLeast {a | ArithCycleRoom (trackingPair [] x).total a} (G ((ω:O)^x)) := by
  let m := (trackingPair [] x).total
  let b := G ((ω:O)^x)
  have xb : x<b := E.symm.trans_lt (i_lt_G_before_fixed I)
  have bH : b≤towerID 1 := (I.trans point_lt_BHO).le
  have mb : m<b := arithmetic_empty_scope_wall_below_epsilon (G_eps ((ω:O)^x)) bH xb
  have H0 : 1+m=m := by
    have F := Ordinal.add_sub_cancel_of_le W
    calc 1+m=1+(ω+(m-ω)) := congrArg (fun z : O=>1+z) F.symm
         _=m := by rw [←add_assoc,one_add_omega0,F]
  have Lx : logend ((ω:O)^x)=x :=
    (opow_logend (opow_pos x omega0_pos).ne').trans
      (tEnd_of_principal (isPrincipal_add_omega0_opow x) (opow_pos x omega0_pos).ne')
      |> (isNormal_opow one_lt_omega0).strictMono.injective
  have V := ordinary_G_wall_exact_logend I
  rw [Lx] at V
  change (trackingPair [] b).total=b^ω+b*(b*ω+1)+(1+m) at V
  rw [H0] at V
  refine ⟨⟨G_eps _,I,mb,V.ge⟩,?_⟩
  intro a A
  change ArithCycleRoom m a at A
  refine le_of_not_gt fun Q=>?_
  obtain ⟨Ea,ap,am,wall⟩ := A
  have U := earlier_arithmetic_does_not_restart Ea ap
  by_cases Full : muBase 1 a=a^ω
  · obtain ⟨j,ja,J⟩ := (exact_arithmetic_cycle_host_iff_G Ea ap).1 Full
    have jx : j < (ω:O)^x := by
      by_contra! N
      exact Q.not_ge ((G_normal.monotone N).trans_eq J)
    have zx : logend j < x := by
      by_cases Z : j=0
      · rw [Z,(Wilken2021W72FirstBandLambda.logend_zero_iff_zero_or_succ 0).2 (.inl rfl)]
        exact (one_lt_of_eps E).pos
      · apply (opow_lt_opow_iff_right one_lt_omega0).1
        exact ((opow_logend Z).trans_le (tEnd_le Z)).trans_lt jx
    have XH : x≤towerID 1 := xb.le.trans bH
    have s := arithmetic_empty_scope_wall_below_epsilon E XH zx
    have kx : (trackingPair [] x).1=x := first_sector_epsilon_grid_identity E XH
    have xm : x≤m := kx.symm.trans_le le_self_add
    have zM := s.trans_le xm
    have R : 1+(trackingPair [] (logend j)).total<m :=
      ((add_lt_add_iff_left 1).2 zM).trans_eq H0
    have C := ordinary_G_wall_exact_logend (J.trans_lt ap)
    rw [J] at C
    exact ((add_lt_add_iff_left (a^ω+a*(a*ω+1))).2 R).not_ge (wall.trans_eq C)
  · have S := repaired_wall_strict_below_cycle_roof Ea ap (U.lt_of_ne Full)
    exact S.not_ge (le_self_add.trans (le_self_add.trans wall))


open AnswerCoreFirstChainThreshold

theorem native_le_repaired_first_room_at_matched_fixed_epsilon {R : Rows}
    (hR : presents (·≤2) false R) {x : O}
    (X : x<FirstChartBeyondCycle R) (E : IsEps x) (K : kappaVal R x=x)
    (M : lhVal x=(trackingPair [] x).total) (I : G ((ω:O)^x)<point) :
    leastRoomHost R (lhVal x) ≤ G ((ω:O)^x) ∧
      IsLeast {a | ArithCycleRoom (lhVal x) a} (G ((ω:O)^x)) := by
  have B := X.trans (firstChartBeyondCycle_spec hR).1.1
  have W : (ω:O)≤(trackingPair [] x).total :=
    (omega0_le_of_opow_self E).trans ((le_kappaVal hR B).trans
      ((kappaVal_le_lhVal hR B).trans_eq M))
  have L := least_native_wall_room_le_branch_at_root_power hR (one_lt_of_eps E).pos X
  rw [K] at L
  exact ⟨L,M.symm ▸ least_repaired_room_host_of_earlier_epsilon E I W⟩


open RnTernaryVeblen (phiOmega00 omega0_opow_phiOmega00)
open DotWilkenBridgeFirstRestartRawTest (first_native_restart_strictly_after_tau)
open DotWilkenBridgeTernaryNativeWall (ternary_kappa_fixed)
open DotWilkenBridgeTernaryRepairedWall (exact_native_repaired_ternary_wall)

theorem first_room_comparison_from_native_ternary_wall {R : Rows}
    (hR : presents (·≤2) false R) :
    leastRoomHost R (lhVal phiOmega00) ≤ G phiOmega00 ∧
      IsLeast {a | ArithCycleRoom (lhVal phiOmega00) a} (G phiOmega00) := by
  have X := first_native_restart_strictly_after_tau hR
  have P : phiOmega00<point := X.trans_le (first_native_restart_le_point hR)
  have GP : G point=point := DotWilkenBridgeNativeSecondTower.nextCheck_fixed
  have I : G ((ω:O)^phiOmega00)<point := by
    rw [omega0_opow_phiOmega00]
    exact (G_normal.strictMono P).trans_eq GP
  have C := native_le_repaired_first_room_at_matched_fixed_epsilon hR X omega0_opow_phiOmega00
    (ternary_kappa_fixed hR) (exact_native_repaired_ternary_wall hR) I
  rwa [omega0_opow_phiOmega00] at C

#print axioms least_repaired_room_host_of_earlier_epsilon
#print axioms native_le_repaired_first_room_at_matched_fixed_epsilon
#print axioms first_room_comparison_from_native_ternary_wall
end
end LogicUnity.CrossRepo.DotWilkenBridgeLeastOrdinaryArithRoom
