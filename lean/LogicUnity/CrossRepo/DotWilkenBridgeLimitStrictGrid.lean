import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictFull

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictGrid
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1 on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeNativeCellFold (in_bar_below_core bar_bounds in_bar_lower)
open RnKappaIndex (laws)
open RnCarlson2016Part1Sec2 (div_rem_unique)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2100000
theorem pentagon_top_ge_local_grid {R : Rows} (hR : presents (· ≤ 2) false R)
    {p0 p1 p2 p3 p4 α ξ : O} (pat : BeyondCyclePat R p0 p1 p2 p3 p4)
    (aa : α < A) (ep : (ω : O)^α = α) (dom : ξ ≤ muVal R α)
    (M : p4 ∈ blockJBar R α ξ)
    (d1 : kappaVal R α ∣ p1) (d2 : kappaVal R α ∣ p2) (d4 : kappaVal R α ∣ p4) :
    nuVal R α ξ + kappaVal R α * (α * ω + 2) ≤ p4 := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  let v := nuVal R α ξ
  let k := kappaVal R α
  have C : v ≤ p0 := le_of_not_gt (fun h =>
    native_no_external_second_bar hR aa ep dom h M pat.2.2.2.2.2.2.1)
  have V := (nuVal_mem_nuSet hR a1 aa ai dom).2.1
  obtain ⟨g1, eg1⟩ := on_grid kp V d1 (C.trans pat.1.le)
  obtain ⟨g2, eg2⟩ := on_grid kp V d2 (C.trans (pat.1.trans pat.2.1).le)
  obtain ⟨g4, eg4⟩ := on_grid kp V d4 ((in_bar_lower M))
  change p1 = v + k * g1 at eg1
  change p2 = v + k * g2 at eg2
  change p4 = v + k * g4 at eg4
  have g1p : 0 < g1 := by
    by_contra! h
    have z := nonpos_iff_eq_zero.1 h
    rw [z, mul_zero, add_zero] at eg1
    exact (C.trans_lt pat.1).ne eg1.symm
  have g12 : g1 < g2 := (mul_lt_mul_iff_right₀ kp).1
    ((add_lt_add_iff_left v).1 (eg1.symm.trans_lt (pat.2.1.trans_eq eg2)))
  have g24 : g2 < g4 := (mul_lt_mul_iff_right₀ kp).1
    ((add_lt_add_iff_left v).1 (eg2.symm.trans_lt ((pat.2.2.1.trans pat.2.2.2.1).trans_eq eg4)))
  -- Map `p1` and `p2 + 1` down via `liftChart R α v`
  have lift (l : O) : liftChart R α v (α * l) = v + k * l := by
    rw [← add_zero (α * l), lift_mul_add p, kappaVal_zero hR, add_zero]
  have L1 : liftChart R α v (α * g1) = p1 := (lift g1).trans eg1.symm
  have hk1 : kappaVal R 1 = 1 := by
    have h1A : (0 : O) + 1 < A := by simpa using a1.trans aa
    simpa only [zero_add, lhVal_zero] using kappaVal_succ hR h1A
  let t := α * g2 + 1
  have Lt : liftChart R α v t = p2 + 1 := by
    have dr := div_rem_unique a1 (rfl : α * g2 + 1 = α * g2 + 1)
    have hmod : (α * g2 + 1) % α = 1 := dr.2.symm
    unfold liftChart t
    rw [← dr.1, hmod, hk1, eg2]
  have p21_le_p3 : p2 + 1 ≤ p3 := Order.add_one_le_of_lt pat.2.2.1
  have p21M : p2 + 1 ∈ blockJBar R α ξ :=
    bar_bounds M (C.trans (pat.1.trans (pat.2.1.trans (lt_add_one p2))).le)
      (p21_le_p3.trans pat.2.2.2.1.le)
  have p21C := in_bar_below_core hR aa ep dom p21M
  have r1_p21 : R 1 p1 (p2 + 1) :=
    (laws hR).between pat.2.2.2.2.2.2.2 (pat.2.1.trans (lt_add_one p2)).le p21_le_p3
  have r1t : rel1 α (α * g1) t := by
    have red := (chart_order_reduction_bar hR aa ep dom (mul_pos p g1p) (Lt.symm ▸ p21M)
      (Lt.symm ▸ p21C)).1
    exact red.2 (by rwa [L1, Lt])
  have lt2t : α * g2 < t := lt_add_one _
  have ge_cycle : α * ω ≤ g1 := by
    by_contra! h
    have reach := relative_reach_le_succ_below_cycle_limit ep g1p h r1t
    have le2 : α * (g1 + 1) ≤ α * g2 :=
      (mul_le_mul_iff_right₀ p).2 (Order.add_one_le_of_lt g12)
    exact (le2.trans_lt lt2t).not_ge reach
  have g4_ge : α * ω + 2 ≤ g4 := by
    have h1 : α * ω + 1 ≤ g2 := (add_le_add ge_cycle le_rfl).trans (Order.add_one_le_of_lt g12)
    have h2 : (α * ω + 1) + 1 ≤ g4 := (add_le_add h1 le_rfl).trans (Order.add_one_le_of_lt g24)
    simpa only [add_assoc, one_add_one_eq_two] using h2
  rw [eg4]
  exact add_le_add_right (mul_le_mul_right g4_ge k) v


theorem no_pentagon_in_bar_below_strict_successor {R : Rows}
    (hR : presents (·≤2) false R) {a q x y z s d : O}
    (AA : a<A) (E : IsEps a) (M : muVal R a=(ω:O)^(a*ω+1))
    (Q : q<muVal R a) (P : BeyondCyclePat R x y z s d)
    (D : d∈blockJBar R a q) (Y : kappaVal R a∣y)
    (Z : kappaVal R a∣z) (DD : kappaVal R a∣d) :
    False := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have kp := (native_kappa_gt_one hR AA E).pos
  let v := nuVal R a q
  let k := kappaVal R a
  have L := pentagon_top_ge_local_grid hR P AA E Q.le D Y Z DD
  have R2 := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q.le).2 ⟨D,DD⟩
  have DW := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 AA ai Q.le).1 R2 |>.1.2
  have Need : k*(a*ω+3)≤nuWidth R a q := by
    have W := add_le_add_left (L.trans DW) k
    change v+k*(a*ω+2)+k≤lh2 R v+k at W
    rw [add_assoc,←mul_add_one, add_assoc,show (2:O)+1=3 by norm_num,
      ←nuVal_succ_eq_lh2_add_kappa hR a1 AA ai Q,←nuWidth_endpoint hR AA E Q] at W
    exact (add_le_add_iff_left v).1 W
  have Up : nuWidth R a q≤k*(a*ω+2) := by
    rcases eq_zero_or_pos q with Z|Qp
    · have W := nuWidth_endpoint hR AA E Q
      have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai Q
      rw [Z,lh2_nuVal_zero hR a1 AA ai] at V
      rw [Z,nuVal_zero hR a1 AA ai] at W
      have EQ := (add_left_cancel (W.trans V)) 
      rw [Z,EQ]
      change k≤k*(a*ω+2)
      exact (mul_one k).symm.trans_le
        (mul_le_mul_right ((one_lt_two : (1:O)<2).le.trans le_add_self) k)
    · obtain ⟨η,j,J⟩ := exact_last_power Qp
      have B : (ω:O)^η≤q := by
        rw [J]
        conv_lhs => rw [←mul_one ((ω:O)^η)]
        exact mul_le_mul_right (one_le_iff_pos.2 (lt_add_one j).bot_lt) _
      have Pq := B.trans_lt Q
      have EL : η≤a*ω := Order.lt_add_one_iff.1
        ((isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (Pq.trans_eq M))
      have W : nuWidth R a q=k*powerWidthIdx R a η := by
        have U : q=(ω:O)^η*j+(ω:O)^η := J.trans (mul_add_one _ _)
        rw [U,nuWidth_shift hR AA E (opow_pos _ omega0_pos) (U ▸ Q),
          ←powerWidthIdx_mul hR AA E Pq]
      have Cap : powerWidthIdx R a η≤a*ω+2 := by
        rcases EL.lt_or_eq with LT|EQ
        · have H := powerCap_first_cycles hR AA E LT Pq
          change a*powerWidthIdx R a η=a*(η+1) at H
          rw [mul_left_cancel₀ a1.pos.ne' H]
          exact (add_one_le_of_lt LT).trans (le_self_add)
        · rw [EQ]
          have H := powerCap_cycle_limit_exact hR AA E (EQ ▸ Pq)
          exact (mul_left_cancel₀ a1.pos.ne' H).le
      exact W.trans_le (mul_le_mul_right Cap k)
  have T : a*ω+2<a*ω+3 := by
    rw [show (3:O)=2+1 by norm_num,←add_assoc]
    exact lt_add_one _
  exact ((isNormal_mul_right kp).strictMono T).not_ge (Need.trans Up)

#print axioms pentagon_top_ge_local_grid
#print axioms no_pentagon_in_bar_below_strict_successor
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictGrid
