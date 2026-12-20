import LogicUnity.CrossRepo.DotWilkenBridgeNativeRoomContinuity
import LogicUnity.CrossRepo.DotWilkenBridgeRestartCycleHostClassification

namespace LogicUnity.CrossRepo.DotWilkenBridgeEarlyRestartHasExtraHosts
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenBridgeSecondTowerTheta (point)
open DotWilkenBridgeNativeSecondTower (G G_normal nextCheck_fixed)
open DotWilkenBridgeFirstRestartUpper DotWilkenBridgeLeastNativeRoomWall
open DotWilkenBridgeNativeRoomContinuity DotWilkenBridgeRestartCycleHostClassification
open DotWilkenBridgeNativeCycleLimitRoom
open private i_lt_G_before_fixed from LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 1850000

private theorem normal_below_restart_exceeds_early_epsilon {b : O}
    (E : IsEps b) (B : b < point) : ∃ i < b,b<G i := by
  have GP : G point=point := nextCheck_fixed
  have Gb : G b < point := (G_normal.strictMono B).trans_eq GP
  have L : IsSuccLimit b := E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (one_lt_of_eps E).pos
  have J := i_lt_G_before_fixed Gb
  by_contra! H
  apply J.not_ge
  rw [G_normal.apply_of_isSuccLimit L]
  exact Ordinal.iSup_le fun j=>H j.val j.property

private theorem branch_rank_counterexample {R : Rows} (hR : presents (·≤2) false R)
    {b i s : O} (E : IsEps b) (Hb : b=FirstChartBeyondCycle R)
    (W : (ω:O)≤s) (S : s < b) (I : i < b) (G' : b<G i) :
    ∃ x, s ≤ x ∧ x < b ∧ ¬∃ j < b,G j=roomHostIndex R x := by
  by_contra! Contra
  let U := Set.Iio (i+1)
  have lp {q : O} (Q : q < i+1) : s+q < b :=
    (principal_of_eps E) S ((Order.le_of_lt_succ Q).trans_lt I)
  let f (q : U) : O :=
    Classical.choose (Contra (s+q.val) le_self_add (lp q.property))
  have rep (q : U) : G (f q)=roomHostIndex R (s+q.val) :=
    (Classical.choose_spec (Contra (s+q.val) le_self_add (lp q.property))).2
  have hostPrior {x : O} (X : x < b) : roomHostIndex R x < b := by
    have bA : b<A := Hb ▸ (firstChartBeyondCycle_spec hR).1.1
    have m : kappaVal R x<FirstChartBeyondCycle R :=
      (kappaVal_strictMono hR X bA).trans_eq
        (Hb.symm ▸ (firstChartBeyondCycle_is_native_wall hR).1)
    change leastRoomHost R (kappaVal R x)<b
    exact ((least_room_host hR m).1 : ExactCycleRoom R (kappaVal R x) _).1.trans_eq Hb.symm
  have ub (q : U) : f q < i := by
    by_contra! T
    have V := (G_normal.monotone T).trans_eq (rep q)
    exact (hostPrior (lp q.property)).not_ge (G'.le.trans V)
  have inc (p q : U) (Q : p.val < q.val) : f p < f q := by
    have P := room_host_index_strict hR (W.trans le_self_add)
      ((add_lt_add_iff_left s).2 Q) (Hb ▸ lp q.property)
    apply (G_normal.strictMono.lt_iff_lt).1
    exact (rep p).trans_lt (P.trans_eq (rep q).symm)
  have inflation (q : O) (Q : q < i+1) : q ≤ f ⟨q,Q⟩ := by
    induction q using WellFoundedLT.induction with
    | ind x IH =>
      by_contra! H
      let y : O := f ⟨x,Q⟩
      have Y : y < i+1 := H.trans Q
      exact (inc ⟨y,Y⟩ ⟨x,Q⟩ H).not_ge (IH y H Y)
  let t : U := ⟨i,show i < i+1 from lt_add_one _⟩
  exact (ub t).not_ge (inflation i t.property)

/-- An early native restart necessarily has strictly extra native
cycle-limit hosts cofinally below it. Agreement on the ordinary G
branch alone is therefore not the missing comparison. -/
theorem early_restart_forces_cofinal_off_G_mu_gap {R : Rows}
    (hR : presents (·≤2) false R) (H : FirstChartBeyondCycle R < point) :
    ∀ z r : O, z < FirstChartBeyondCycle R → r < FirstChartBeyondCycle R →
      ∃ x, let a := roomHostIndex R x
        z < a ∧ a < FirstChartBeyondCycle R ∧ IsEps a ∧ muVal R a=a^ω ∧
        Room R a r ∧ muBase 1 a < muVal R a ∧ ¬∃ j,G j=a := by
  let b := FirstChartBeyondCycle R
  have E : IsEps b := (firstChartBeyondCycle_spec hR).1.2.1
  have BL : IsSuccLimit b := E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (one_lt_of_eps E).pos
  have wb : (ω:O)<b := by
    have J := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps E)
    rwa [opow_one,E] at J
  obtain ⟨i,ib,bG⟩ := normal_below_restart_exceeds_early_epsilon E H
  intro z r Z R'
  let s := max (max z r) (ω:O)+1
  have S : s < b := BL.add_one_lt (max_lt (max_lt Z R') wb)
  have wS : (ω:O)≤s := (le_max_right _ _).trans le_self_add
  obtain ⟨x,sx,xb,off⟩ := branch_rank_counterexample hR E (show b=FirstChartBeyondCycle R from rfl)
    wS S ib bG
  have B := (firstChartBeyondCycle_spec hR).1.1
  have XA := xb.trans B
  have M : kappaVal R x<FirstChartBeyondCycle R :=
    (kappaVal_strictMono hR xb B).trans_eq (firstChartBeyondCycle_is_native_wall hR).1
  let a := roomHostIndex R x
  have A0 : ExactCycleRoom R (kappaVal R x) a := (least_room_host hR M).1
  have zr : max z r < x := ((le_max_left _ _).trans_lt
    (lt_add_one (max (max z r) (ω:O)))).trans_le sx
  have za : z < a := ((le_max_left z r).trans_lt zr).trans
    ((le_kappaVal hR XA).trans_lt A0.2.2.2.1)
  have RK : r < kappaVal R x := ((le_max_right z r).trans_lt zr).trans_le (le_kappaVal hR XA)
  have RoomR : Room R a r := ⟨RK.trans A0.2.2.2.1,
    (add_le_add_right (add_le_add_right RK.le _) _).trans A0.2.2.2.2⟩
  have ab : a < b := A0.1
  have ap : a < point := ab.trans H
  have E' := A0.2.1
  have Mu := A0.2.2.1
  have missing : ¬∃ j,G j=a := by
    rintro ⟨j,J⟩
    have Ja := G_normal.strictMono.le_apply (x:=j)
    exact off ⟨j,(Ja.trans_eq J).trans_lt ab,J⟩
  have U := earlier_arithmetic_does_not_restart E' ap
  have ne : muBase 1 a≠a^ω := fun M'=>by
    obtain ⟨j,_,J⟩ := (exact_arithmetic_cycle_host_iff_G E' ap).1 M'
    exact missing ⟨j,J⟩
  exact ⟨x,za,ab,E',Mu,RoomR,(U.lt_of_ne ne).trans_eq Mu.symm,missing⟩

#print axioms early_restart_forces_cofinal_off_G_mu_gap
end
end LogicUnity.CrossRepo.DotWilkenBridgeEarlyRestartHasExtraHosts
