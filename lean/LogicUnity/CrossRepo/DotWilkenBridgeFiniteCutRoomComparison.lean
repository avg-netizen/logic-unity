import LogicUnity.CrossRepo.DotWilkenBridgeRawRoomDemandRank
import LogicUnity.CrossRepo.DotWilkenBridgeLeastOrdinaryArithRoom

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteCutRoomComparison
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenBridgeSecondTowerTheta (point)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps nextCheck_fixed)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeLeastOrdinaryArithRoom DotWilkenBridgeRawRoomDemandRank
open DotWilkenBridgeInclusiveRoomDemand DotWilkenBridgeLeastNativeRoomWall
open DotWilkenBridgeFirstRestartRawTest (first_native_restart_strictly_after_tau)
open DotWilkenBridgeFirstRestartUpper
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnTernaryVeblen (phiOmega00)
open AnswerCoreFirstChainThreshold
open Wilken2021W98RecursiveEmptyScopeKappa
open private G_eq_V from LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
noncomputable section
set_option maxHeartbeats 2200000

def cut (n : Nat) : O := (G^[n]) 0

private theorem point_is_sup_cut : point=⨆ n : Nat,cut n := by
  apply le_antisymm
  · change deriv G 0≤_
    rw [deriv_zero_right]
    exact nfp_le fun n=>Ordinal.le_iSup cut n
  · apply Ordinal.iSup_le
    intro n
    induction n with
    | zero => exact zero_le
    | succ n IH =>
      change (G^[n+1]) 0 ≤ point
      rw [Function.iterate_succ_apply']
      exact (G_normal.monotone IH).trans_eq nextCheck_fixed

private theorem cut_next (n : Nat) : cut (n+1)=G (cut n) := Function.iterate_succ_apply' G n 0

private theorem cut_one : cut 1=phiOmega00 := by
  change G 0=phiOmega00
  rw [G_eq_V]
  rfl

theorem early_restart_has_finite_cut_compound_demand_gap {R : Rows}
    (hR : presents (·≤2) false R) (H : FirstChartBeyondCycle R < point) :
    ∃ n : Nat, let c := cut n
      let m := lhVal c
      let b := leastRoomHost R m
      c<FirstChartBeyondCycle R ∧ FirstChartBeyondCycle R ≤ cut (n+1) ∧
      c < b ∧ b<FirstChartBeyondCycle R ∧
      (∃ Y : Finset O, IsLeast {u | InclusivePostTail R Y u} (lhVal b)) ∧
      (lhVal c<(trackingPair [] c).total ∨ (trackingPair [] b).total < lhVal b) := by
  let β := FirstChartBeyondCycle R
  have Ex : ∃ n, β ≤ cut n := by
    have U : β<⨆ n : Nat,cut n := H.trans_eq point_is_sup_cut
    obtain ⟨n,N⟩ := Ordinal.lt_iSup_iff.1 U
    exact ⟨n,N.le⟩
  have bpos : 0<β := (one_lt_of_eps (firstChartBeyondCycle_spec hR).1.2.1).pos
  have F0 : Nat.find Ex≠0 := fun Z=>by
    have L := Nat.find_spec Ex
    rw [Z] at L
    exact bpos.not_ge L
  obtain ⟨n,E⟩ := Nat.exists_eq_succ_of_ne_zero F0
  have F : β ≤ cut (n+1) := by
    have X := Nat.find_spec Ex
    rw [E] at X
    exact X
  have N : n<Nat.find Ex := by rw [E]; exact Nat.lt_succ_self _
  have CB : cut n<β := lt_of_not_ge (Nat.find_min Ex N)
  have np : n≠0 := fun Z=>by
    have L := F
    rw [Z,zero_add,cut_one] at L
    exact (first_native_restart_strictly_after_tau hR).not_ge L
  let c := cut n
  let m := lhVal c
  let b := leastRoomHost R m
  have Ec : IsEps c := by
    obtain ⟨j,J⟩ := Nat.exists_eq_succ_of_ne_zero np
    change IsEps (cut n)
    rw [J,cut_next]
    exact G_eps _
  have cA := CB.trans (firstChartBeyondCycle_spec hR).1.1
  have M : m<β := (lhVal_lt_kappaVal_of_lt hR CB (firstChartBeyondCycle_spec hR).1.1).trans_eq
    (firstChartBeyondCycle_is_native_wall hR).1
  have cm : c ≤ m := (le_kappaVal hR cA).trans (kappaVal_le_lhVal hR cA)
  have mp := (one_lt_of_eps Ec).pos.trans_le cm
  have B : ExactCycleRoom R m b := (least_room_host hR M).1
  obtain ⟨Y,V,Raw⟩ := raw_room_demand_minimum hR mp M (lhVal_mem cA)
  refine ⟨n,CB,F,cm.trans_lt B.2.2.2.1,B.1,⟨Y,Raw.symm ▸ V⟩,?_⟩
  by_cases gap : m<(trackingPair [] c).total
  · exact Or.inl gap
  · right
    have mc : (trackingPair [] c).total ≤ m := le_of_not_gt gap
    have pG : G c < point := (G_normal.strictMono (CB.trans H)).trans_eq nextCheck_fixed
    have I : G ((ω:O)^c)<point := Ec.symm ▸ pG
    have w : (ω:O)≤(trackingPair [] c).total := by
      have K := DotWilkenBridgeEpsilonGridIdentity.first_sector_epsilon_grid_identity Ec
        ((CB.trans H).trans DotWilkenBridgeSecondTowerTheta.point_lt_BHO).le
      have N : c≤(trackingPair [] c).total := K.symm.trans_le le_self_add
      exact (omega0_le_of_opow_self Ec).trans N
    have U := (least_repaired_room_host_of_earlier_epsilon Ec I w).2
    by_contra! T
    have bH := B.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
    have bA := bH.trans (nativeChainIndex_lt_A 1)
    have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bH.le B.2.1
    have E0 : idx b ≤ muVal R b := (idx_power B.2.1).trans_le B.2.2.1.ge
    have ν := nu_limit_power hR bA B.2.1 Kb E0
    have L : b^ω+b*(b*ω+1)+m=lhVal b := by
      change lhVal b=crest R b+m at Raw
      simpa only [crest,ν,offset,add_zero] using Raw.symm
    have AA : ArithCycleRoom (trackingPair [] c).total b :=
      ⟨B.2.1,B.1.trans H,mc.trans_lt B.2.2.2.1,
        ((add_le_add_right mc _).trans_eq L).trans T⟩
    have J : G c ≤ b := by
      have X := U AA
      change G ((ω:O)^c)≤b at X
      rwa [Ec] at X
    have cb : b<G c := B.1.trans_le (F.trans_eq (cut_next n))
    exact cb.not_ge J

#print axioms early_restart_has_finite_cut_compound_demand_gap
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteCutRoomComparison
