import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapGeometry
import LogicUnity.CrossRepo.DotWilkenBridgeRankedCapPressure
import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartRecurrence

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedCapDivisibility
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
noncomputable section
set_option maxHeartbeats 2900000

theorem grid_rank_seed_forces_local_divisor {R : Rows} (hR : presents (·≤2) false R)
    {b η j δ ξ p t : O} (BH : b ≤ nativeChainIndex 1) (E : IsEps b)
    (HB : η < b) (DP : 0<δ) (DB : δ<b) (D : j=b*ω+δ)
    (Q : ξ ≤ muVal R b)
    (PE : p ≤ t) (TE : t ≤ lhVal b) (Reach : R 1 p t)
    (Grid : p=nuVal R b ξ+kappaVal R b*j) (Edge : R 2 (nuVal R b ξ) p)
    {Y : Finset O} {f : O→O} (Seed : SeedMap R Y f)
    (Bounds : ∀ y∈Y,p < f y ∧ f y ≤ t) (Rank : SeedRank R Y (lhVal η)) :
    (ω:O)^η∣δ := by
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  let v := nuVal R b ξ
  have PP := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 Edge)
  have J0 : 0<j := (zero_le.trans_lt (lt_add_of_pos_right (b*ω) DP)).trans_eq D.symm
  obtain ⟨β,ΒA,Bd,Raw⟩ : ∃ β<b,(ω:O)^β∣δ ∧ ReachWall (rel1 b) (b*j) (b*j+β) := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with Z|⟨r,rfl⟩|L
    · exact (DP.ne' Z).elim
    · have J : j=(b*ω+r)+1 := D.trans (by rw [Order.succ_eq_add_one,add_assoc])
      refine ⟨0,b1.pos,by rw [opow_zero]; exact one_dvd _,?_⟩
      rw [J,add_zero]
      exact rel_isLh_succ_mul b1.pos
    · obtain ⟨r,R,β,BP,Align,F,_⟩ := limit_index_aligned_last_power L
      have βA : β<b := ((Ordinal.right_le_opow β one_lt_omega0).trans
         (F ▸ le_add_self)).trans_lt DB
      have Z := (principal_tail_after_cut_grid E BP (F.symm.trans_lt DB)
        (all_cut_grid_wall_bound E r (R.trans DB))).2.2
      rw [←F,cutGrid,cutExp,←D] at Z
      exact ⟨β,βA,F.symm ▸ dvd_add Align (dvd_refl _),Z⟩
  apply dvd_trans (opow_dvd_opow ω ?_) Bd
  apply le_of_not_gt
  intro Βη
  have bb : β+1 < b := (NativeMuFirstLevel.eps_limit E b1.pos).add_one_lt (Βη.trans HB)
  let r := kappaVal R (β+1)
  have RL : r < kappaVal R b := kappaVal_strictMono hR bb AA
  have rK : kIndex r=β+1 := by
    exact kIndex_kappaVal hR (bb.trans AA)
  have Rβ : r=lhVal β+1 := kappaVal_succ hR (bb.trans AA)
  have tP : t < p+r := lt_of_not_ge fun F=>by
    have PBar : p+r∈blockJBar R b ξ := by
      rcases Q.lt_or_eq with N|N
      · unfold blockJBar
        rw [if_pos N]
        have P2 := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR b1 AA bi Q).1 Edge).1.2
        have V := nuVal_succ_eq_lh2_add_kappa hR b1 AA bi N
        exact ⟨(in_bar_lower PP.1).trans le_self_add,
          (((add_lt_add_iff_left _).2 RL).trans_le (add_le_add_left P2 _)).trans_eq V.symm⟩
      · unfold blockJBar
        rw [if_neg N.not_lt]
        exact ⟨(in_bar_lower PP.1).trans le_self_add,F.trans TE⟩
    have R' := (laws hR).between Reach le_self_add F
    have PBar' : v+kappaVal R b*j+r∈blockJBar R b ξ := by
      rw [show v+kappaVal R b*j=p from Grid.symm]
      exact PBar
    have H := (native_grid_to_residual hR AA E Q J0 RL PBar').1.1
      (by rwa [show v+kappaVal R b*j=p from Grid.symm])
    rw [rK] at H
    exact (lt_add_one (b*j+β)).not_ge (by rw [add_assoc]; exact Raw.2 H)
  rw [Rβ,←add_assoc] at tP
  have TT : t ≤ p+lhVal β := Order.lt_add_one_iff.1 tP
  have TT' : t-p ≤ lhVal β := (add_le_add_iff_left _).1
    ((Ordinal.add_sub_cancel_of_le PE).trans_le TT)
  have βA := Βη.trans (HB.trans AA)
  have hβ : lhVal β < b := (lhVal_lt_kappaVal_of_lt hR (Βη.trans HB) AA).trans_eq K
  have R0 := seeded_rank_read_inside_any_grid_cell hR AA E K PP.2 PE (TT'.trans_lt hβ) Seed Bounds Rank
  exact (lhVal_strictMono Βη (HB.trans AA)).not_ge (R0.trans TT')

#print axioms grid_rank_seed_forces_local_divisor
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedCapDivisibility
