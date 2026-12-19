import LogicUnity.CrossRepo.DotWilkenBridgeLimitLandmarks

namespace LogicUnity.CrossRepo.DotWilkenBridgeWilkenTopClosedForm
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open DotWilkenBridgePairedCofinality DotWilkenBridgeRawTopComparison
open DotWilkenBridgePairedWall DotWilkenBridgeWilkenExactFanLandmarks
open DotWilkenBridgePairedFanLandmarks DotWilkenBridgeExactRelativeGridFan
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeLowKappaLinear (singletonScope singleton_scope_mu)
open Wilken2021W98RecursiveEmptyScopeKappa
noncomputable section

theorem repaired_Wilken_top_closed_form (n : Nat) :
    let b := wBase n
    wilkenTop n=b*fanCut b n+leastRack b (n+1) := by
  let b := wBase n
  let q := fanCut b n
  have E : IsEps b := (wilken_first_exact_grid_fan_cut n).1.2.1
  have H := wBase_lt_host n
  have I : b < infOp 1 := eps_first_sector_bho_inf H.le
  have Q : muBase 1 b=q := wilken_fan_threshold_at_donor n
  have P : IsAddPrincipal q := ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
  have q1 : 1<q := one_lt_opow.2 ⟨one_lt_omega0,(lt_add_one _).pos.ne'⟩
  have M := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E H
  let S := singletonScope b E I
  have N := repaired_principal_nu_next_epsilon E H.le P q1 Q.ge (Q.symm.trans_le M.le) S (singleton_scope_mu E I)
  have B : b+b*q=b*q := by
    calc
      b+b*q=b*(1+q) := by rw [mul_add,mul_one]
      _=b*q := by rw [P.1.add_eq_right q1]
  have Z : (trackingPair [b] (lambdaOp stdΩ (baseΩ b) b)).total=leastRack b (n+1) := actual_named_local_total n
  change (trackingPair [] b).total=b*q+leastRack b (n+1)
  rw [DotWilkenBridgeGlobalWall.global_epsilon_wall_formula E I (q1.trans_eq Q.symm),
    first_sector_epsilon_grid_identity E H.le,Z,Q,N,←add_assoc,B]

theorem repaired_second_Wilken_top_explicit :
    let b := wBase 1
    wilkenTop 1=b*((ω:O)^((ω:O)^(b*b)+1))+(b*(ω:O)^(b*b)+(b*b+b)) := by
  let b := wBase 1
  have E : IsEps b := (wilken_first_exact_grid_fan_cut 1).1.2.1
  have P : rootPower b 1=b*b := by
    change b*(ω:O)^b=b*b
    rw [show (ω:O)^b=b from E]
  change wilkenTop 1=_
  rw [show wilkenTop 1=b*fanCut b 1+leastRack b (1+1) from repaired_Wilken_top_closed_form 1,
    leastRack_succ E,leastRack_succ E,leastRack_zero E,
    show rootPower b 2=b*(ω:O)^rootPower b 1 from rfl,fanCut,P]

#print axioms repaired_Wilken_top_closed_form
#print axioms repaired_second_Wilken_top_explicit
end
end LogicUnity.CrossRepo.DotWilkenBridgeWilkenTopClosedForm

