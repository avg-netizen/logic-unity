import LogicUnity.CrossRepo.DotWilkenBridgeRankedCapWidth
import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartRecurrence

namespace LogicUnity.CrossRepo.DotWilkenBridgeRankedCapPressure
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
noncomputable section
set_option maxHeartbeats 2900000

abbrev SeedRank (R : Rows) (Y : Finset O) (r : O) : Prop :=
  ∀ g : O→O, SeedMap R Y g → (∀ p∈Y,0 < g p) →
    ∀ x : O,(∀ p∈Y,g p ≤ x) → r ≤ x

theorem seeded_rank_read_inside_any_grid_cell {R : Rows} (hR : presents (·≤2) false R)
    {b e p r : O} (AA : b < A) (E : IsEps b) (K : kappaVal R b=b)
    (D : kappaVal R b∣p) (P : p ≤ e) (B : e-p < b)
    {Y : Finset O} {f : O→O} (F : SeedMap R Y f)
    (YB : ∀ y∈Y,p < f y ∧ f y ≤ e) (Rank : SeedRank R Y r) : r ≤ e-p := by
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  obtain ⟨j,J⟩ := D
  let g (u : O) := f u-p
  have gE (u) (U : u∈Y) : p+g u=f u := Ordinal.add_sub_cancel_of_le (YB u U).1.le
  have gL (u) (U : u∈Y) : g u ≤ e-p := (add_le_add_iff_left p).1
    ((gE u U).trans_le ((YB u U).2.trans_eq (Ordinal.add_sub_cancel_of_le P).symm))
  have gp (u) (U : u∈Y) : 0 < g u := (add_lt_add_iff_left p).1 (by rw [add_zero,gE u U]; exact (YB u U).1)
  have gl (u) (U : u∈Y) (w) (W : w∈Y) (L : u < w) : g u < g w :=
    (add_lt_add_iff_left p).1 ((gE u U).trans_lt ((F.1 u U w W L).trans_eq (gE w W).symm))
  have GG : SeedMap R Y g := by
    refine ⟨gl,?_,?_⟩
    · intro p P q Q L U
      have T := F.2.1 p P q Q L U
      rw [←gE p P,←gE q Q,J] at T
      exact (smallInterval_recurrence hR b1 AA bi j _ _ (gp p P) (gl p P q Q L).le
        (((gL q Q).trans_lt B).le.trans_eq K.symm)).1.1 T
    · intro p P q Q L U
      have T := F.2.2 p P q Q L U
      rw [←gE p P,←gE q Q,J] at T
      exact (smallInterval_recurrence hR b1 AA bi j _ _ (gp p P) (gl p P q Q L).le
        (((gL q Q).trans_lt B).le.trans_eq K.symm)).2.1 T
  exact Rank g GG gp _ gL

theorem rank_pressure_forces_ranked_index {R : Rows} (hR : presents (·≤2) false R)
    {b η j ξ p t : O} (BH : b ≤ nativeChainIndex 1) (E : IsEps b)
    (HP : 0 < η) (HB : η < b) (Cut : phaseIndex b 0 ≤ muVal R b)
    (Q : ξ ≤ muVal R b) (J0 : b*ω < j)
    (PE : p < t) (TE : t ≤ lhVal b) (Reach : R 1 p t)
    (Grid : p=nuVal R b ξ+kappaVal R b*j) (Edge : R 2 (nuVal R b ξ) p)
    {Y : Finset O} {f : O→O} (Seed : SeedMap R Y f)
    (Bounds : ∀ y∈Y,p < f y ∧ f y ≤ t) (Rank : SeedRank R Y (lhVal η)) :
    rankedIndex b η ≤ muVal R b := by
  by_contra! M
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  let v := nuVal R b ξ
  have PP := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 Edge)
  have J1 := grid_coefficient_bounds_for_small_ranked_mu hR AA E HP HB Cut M Q PP.1 Grid
  obtain ⟨δ,D⟩ := exists_add_of_le J0.le
  have DP : 0 < δ := pos_of_ne_zero fun Z=>J0.ne (D.trans (by rw [Z,add_zero])).symm
  have Dη : δ<(ω:O)^η := (add_lt_add_iff_left _).1 (D.symm.trans_lt J1)
  have DB : δ < b := Dη.trans (((isNormal_opow one_lt_omega0).strictMono HB).trans_eq E)
  obtain ⟨β,Βη,Raw⟩ : ∃ β < η,ReachWall (rel1 b) (b*j) (b*j+β) := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with Z|⟨r,rfl⟩|L
    · exact (DP.ne' Z).elim
    · have J : j=(b*ω+r)+1 := D.trans (by rw [Order.succ_eq_add_one,add_assoc])
      refine ⟨0,HP,?_⟩
      rw [J,add_zero]
      exact rel_isLh_succ_mul b1.pos
    · obtain ⟨β,BP,BA,BD,_,_,L⟩ := raw_cut_grid_of_limit E DB L
      exact ⟨β,(isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (BD.trans_lt Dη),
        by simpa only [cutGrid,cutExp,←D] using L⟩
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
    have H := (native_grid_to_residual hR AA E Q J0.bot_lt RL PBar').1.1
      (by rwa [show v+kappaVal R b*j=p from Grid.symm])
    rw [rK] at H
    exact (lt_add_one (b*j+β)).not_ge (by rw [add_assoc]; exact Raw.2 H)
  rw [Rβ,←add_assoc] at tP
  have TT : t ≤ p+lhVal β := Order.lt_add_one_iff.1 tP
  have TT' : t-p ≤ lhVal β := (add_le_add_iff_left _).1
    ((Ordinal.add_sub_cancel_of_le PE.le).trans_le TT)
  have βA := Βη.trans (HB.trans AA)
  have hβ : lhVal β < b := (lhVal_lt_kappaVal_of_lt hR (Βη.trans HB) AA).trans_eq K
  have R0 := seeded_rank_read_inside_any_grid_cell hR AA E K PP.2 PE.le (TT'.trans_lt hβ) Seed Bounds Rank
  exact (lhVal_strictMono Βη (HB.trans AA)).not_ge (R0.trans TT')

#print axioms seeded_rank_read_inside_any_grid_cell
#print axioms rank_pressure_forces_ranked_index
end
end LogicUnity.CrossRepo.DotWilkenBridgeRankedCapPressure
