import LogicUnity.CrossRepo.DotWilkenBridgeOffBranchSuccessorGap
import LogicUnity.CrossRepo.DotWilkenBridgeCycleOrderCofinality
import LogicUnity.CrossRepo.DotWilkenBridgeNativeRoomContinuity

namespace LogicUnity.CrossRepo.DotWilkenBridgeLargeCycleGap
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeSecondTowerTheta (point)
open DotWilkenBridgeFirstOffBranchIsolated
open DotWilkenBridgeOffBranchSuccessorGap
open DotWilkenBridgeCycleOrderCofinality DotWilkenBridgeNativeRoomContinuity
open DotWilkenBridgeLeastNativeRoomWall DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeRestartResidualSeed
open private normal_below_restart_exceeds_early_epsilon from LogicUnity.CrossRepo.DotWilkenBridgeEarlyRestartHasExtraHosts
noncomputable section
set_option maxHeartbeats 2300000

abbrev CycleInOpenGap (R : Rows) (i : O) :=
  {a : O // ExactCycle R a ∧ G i<a ∧ a<G (i+1)}

theorem native_cycle_has_bucket {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (E : ExactCycle R a) : ∃ i, G i≤a ∧ a<G (i+1) := by
  by_cases H : a∈Set.range G
  · obtain ⟨i,rfl⟩ := H
    exact ⟨i,le_rfl,G_normal.strictMono (lt_add_one _)⟩
  · obtain ⟨i,⟨L,U⟩,_⟩ := every_off_branch_native_cycle_has_a_unique_gap hR
      ⟨E.1,E.2.1,E.2.2,H⟩
    exact ⟨i,L.le,U⟩

/-- If the restart were early, no uniform ordinal strictly below it
could bound the order types of the extras in the individual gaps.
This rules out all bounded-padding scenarios, not just one extra. -/
theorem early_restart_forces_arbitrarily_large_individual_cycle_gap {R : Rows}
    (hR : presents (·≤2) false R) (H : FirstChartBeyondCycle R<point) :
    ∀ z<FirstChartBeyondCycle R, ∃ i<FirstChartBeyondCycle R,
      ¬ Nonempty (CycleInOpenGap R i ↪o Set.Iio z) := by
  let β := FirstChartBeyondCycle R
  intro z Z
  by_contra! C
  have EP : IsEps β := (firstChartBeyondCycle_spec hR).1.2.1
  have βA : β<A := (firstChartBeyondCycle_spec hR).1.1
  have BL := NativeMuFirstLevel.eps_limit EP (one_lt_of_eps EP).pos
  obtain ⟨j,J,U⟩ := normal_below_restart_exceeds_early_epsilon EP H
  let width := z+1
  let bound := width*j
  have wP : 0<width := zero_le.trans_lt (lt_add_one _)
  have low : bound<β := (epsMult₁₉ EP).1 (BL.add_one_lt Z) J
  let gap (a : {a : O // ExactCycle R a}) : O := (native_cycle_has_bucket hR a.2).choose
  have G1 (a : {a : O // ExactCycle R a}) : G (gap a)≤a.1 :=
    (native_cycle_has_bucket hR a.2).choose_spec.1
  have G2 (a : {a : O // ExactCycle R a}) : a.1<G (gap a+1) :=
    (native_cycle_has_bucket hR a.2).choose_spec.2
  have gB (a : {a : O // ExactCycle R a}) : gap a<j := lt_of_not_ge fun N=>
    (a.2.1.trans U).not_ge ((G_normal.monotone N).trans (G1 a))
  let F (i : O) (I : i<β) : CycleInOpenGap R i ↪o Set.Iio z :=
    Classical.choice (C i I)
  let loc (a : {a : O // ExactCycle R a}) : O :=
    if L : G (gap a)<a.1 then
      ((F (gap a) ((gB a).trans J)) ⟨a.1,a.2,L,G2 a⟩).1+1
    else 0
  have locB (a : {a : O // ExactCycle R a}) : loc a<width := by
    unfold loc
    split
    · rename_i T
      let c : CycleInOpenGap R (gap a) := ⟨a.1,a.2,T,G2 a⟩
      have Q : ((F (gap a) ((gB a).trans J) c).1:O)<z := (F (gap a) ((gB a).trans J) c).2
      simpa only [Order.succ_eq_add_one] using (Order.succ_lt_succ Q)
    · exact wP
  let code (a : {a : O // ExactCycle R a}) := width*gap a + loc a
  have codeB (a : {a : O // ExactCycle R a}) : code a<bound := by
    have Q := (add_lt_add_iff_left (width*gap a)).2 (locB a)
    rw [←mul_add_one] at Q
    exact Q.trans_le (mul_le_mul_right (Order.add_one_le_of_lt (gB a)) width)
  have codeMono : StrictMono code := by
    intro a b L
    have LF : a.1<b.1 := L
    have Gm : gap a≤gap b := le_of_not_gt fun X=>
      ((G2 b).trans_le ((G_normal.monotone (Order.add_one_le_of_lt X)).trans (G1 a))).not_ge LF.le
    rcases Gm.lt_or_eq with Glt|Ge
    · have Q := (add_lt_add_iff_left (width*gap a)).2 (locB a)
      rw [←mul_add_one] at Q
      exact Q.trans_le ((mul_le_mul_right (Order.add_one_le_of_lt Glt) width).trans le_self_add)
    · have Bpos : G (gap b)<b.1 := Ge ▸ (G1 a).trans_lt LF
      have locLT : loc a<loc b := by
        dsimp only [loc]
        rw [dif_pos Bpos]
        split
        · rename_i Apos
          have T : ((F (gap b) ((gB b).trans J)) ⟨a.1,a.2,Ge ▸ Apos,Ge ▸ G2 a⟩).1 <
                ((F (gap b) ((gB b).trans J)) ⟨b.1,b.2,Bpos,G2 b⟩).1 :=
            (F (gap b) ((gB b).trans J)).strictMono (show
              (⟨a.1,a.2,Ge ▸ Apos,Ge ▸ G2 a⟩ : CycleInOpenGap R (gap b))<
                ⟨b.1,b.2,Bpos,G2 b⟩ from LF)
          have EQ (i j : O) (H : i=j) (I : i<β) (J : j<β)
              (L : G i<a.1) (U : a.1<G (i+1)) :
              ((F i I) ⟨a.1,a.2,L,U⟩).1 =
                ((F j J) ⟨a.1,a.2,H ▸ L,H ▸ U⟩).1 := by
            subst j
            rfl
          have S := (EQ _ _ Ge ((gB a).trans J) ((gB b).trans J) Apos (G2 a)).trans_lt T
          simpa only [Order.succ_eq_add_one] using Order.succ_lt_succ S
        · exact zero_le.trans_lt (lt_add_one _)
      change width*gap a + loc a < width*gap b + loc b
      rw [Ge]
      exact (add_lt_add_iff_left _).2 locLT
  let d : O := bound+1
  let inp (u : Set.Iio d) : O := (ω:O)+u.1
  have inpB (u : Set.Iio d) : inp u<β := (principal_of_eps EP)
    (by have s := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps EP)
        rwa [opow_one,EP] at s)
    ((Order.lt_add_one_iff.1 u.2).trans_lt low)
  let host (u : Set.Iio d) : O := roomHostIndex R (inp u)
  have hostE (u : Set.Iio d) : ExactCycle R (host u) := by
    have m : kappaVal R (inp u)<β :=
      (kappaVal_strictMono hR (inpB u) βA).trans_eq (firstChartBeyondCycle_is_native_wall hR).1
    exact ⟨(least_room_host hR m).1.1,(least_room_host hR m).1.2.1,(least_room_host hR m).1.2.2.1⟩
  let f (u : Set.Iio d) : O := code ⟨host u,hostE u⟩
  have fm : StrictMono f := fun u v L=>codeMono (show host u<host v from
    room_host_index_strict hR (show (ω:O) ≤ inp u from le_self_add)
      ((add_lt_add_iff_left _).2 L) (inpB v))
  have infl (x : O) (X : x<d) : x≤f ⟨x,X⟩ := by
    induction x using Ordinal.lt_wf.induction with
    | h x IH =>
      by_contra! L
      let y := f ⟨x,X⟩
      have yD : y<d := L.trans X
      exact (fm (show (⟨y,yD⟩ : Set.Iio d)<⟨x,X⟩ from L)).not_ge (IH y L yD)
  let t : Set.Iio d := ⟨bound,show bound<d from lt_add_one bound⟩
  exact (codeB ⟨host t,hostE t⟩).not_ge (show bound≤f t from infl bound t.2)

#print axioms early_restart_forces_arbitrarily_large_individual_cycle_gap

theorem first_restart_matches_of_uniform_gap_bound {R : Rows}
    (hR : presents (·≤2) false R) {z : O} (Z : z<FirstChartBeyondCycle R)
    (S : ∀ i<FirstChartBeyondCycle R,Nonempty (CycleInOpenGap R i ↪o Set.Iio z)) :
    FirstChartBeyondCycle R=point := by
  refine le_antisymm (DotWilkenBridgeFirstRestartUpper.first_native_restart_le_point hR) ?_
  exact le_of_not_gt fun H=>by
    obtain ⟨i,I,N⟩ := early_restart_forces_arbitrarily_large_individual_cycle_gap hR H z Z
    exact N (S i I)

#print axioms first_restart_matches_of_uniform_gap_bound
end
end LogicUnity.CrossRepo.DotWilkenBridgeLargeCycleGap
