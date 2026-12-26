-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenBridgePowerTerminal; 107 of 126 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenBridgePowerStarts

/-! # DotWilkenBridgePowerTerminal

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenBridgePowerTerminal:
`powerTail`, `terminal_wall_power_bounds`, `power_tail_rebase_address`.
-/

namespace LogicUnity.CrossRepo.DotWilkenBridgePowerTerminal

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight

open DotWilkenBridgeBlockFold DotWilkenBridgePowerStarts

open RnCarlsonRecurrence (exists_add_opow_last)

noncomputable def powerTail (R : Rows) (α η j : O) : O :=
    kappaVal R α*((ω:O)^η+η)+j

theorem terminal_cap_floor {R : Rows} (hR : presents (·≤2) false R) {α η : O}
    (aA : α<A) (ep : (ω:O)^α=α) (ηa : η<α) (E : (ω:O)^η=muVal R α) :
    α*η≤terminalCap R α η := by
  induction η using Ordinal.limitRecOn with
  | zero => simp
  | add_one i _ =>
    have prior := ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one i)).trans_eq E
    obtain ⟨d,_,C⟩ := terminal_succ_cap hR aA ep E
    rw [C,powerCap_below_base hR aA ep ((lt_add_one i).trans ηa) prior]
    exact le_self_add
  | limit i l _ =>
    obtain ⟨d,D,_,lo,_⟩ := terminal_finite_tail_cut_bounds hR aA ep l 0
      (by simpa only [Nat.cast_zero,add_zero] using E)
    have eq := limit_cut_through_base hR aA ep l ηa.le E.le
    rw [eq] at D
    exact (DotAnswerCoreWall.rel1_le D.1).trans (by simpa only [Nat.cast_zero,add_zero] using lo)

theorem terminal_wall_power_bounds {R : Rows} (hR : presents (·≤2) false R) {α η : O}
    (aA : α<A) (ep : (ω:O)^α=α) (pos : 0<η)
    (E : (ω:O)^η=muVal R α) (small : muVal R α<α) :
    powerTail R α η 0≤lhVal α ∧ lhVal α<powerTail R α η (kappaVal R α) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have ηa := (right_le_opow η one_lt_omega0).trans_lt (E.trans_lt small)
  have v := (nuVal_mem_nuSet hR a1 aA ai E.le).1.2
  have H : α*η≤terminalCap R α η := terminal_cap_floor hR aA ep ηa E
  have T : liftChart R α (nuVal R α (muVal R α)) (α*η)≤lhVal α := by
    unfold terminalCap at H
    rw [E] at H
    exact (chart_adjunction hR aA ep (E ▸ v)).2 H
  have N := nuVal_power_exact_of_small hR aA ep small pos E.le
  rw [←add_zero (α*η),lift_mul_add ap,kappaVal_zero hR,add_zero,←E,N,←mul_add] at T
  have U := terminal_wall_before_next_cell hR aA ep ηa E.symm
  rw [←E,N,mul_add_one,←add_assoc,←mul_add] at U
  exact ⟨by simpa only [powerTail,add_zero] using T, U⟩

theorem power_tail_rebase_address {R : Rows} (hR : presents (·≤2) false R)
    {α β η ξ q r j : O} (aA : α<A) (bA : β<A) (ae : (ω:O)^α=α) (be : (ω:O)^β=β)
    (p : 0<η) (Ma : muVal R α=(ω:O)^η) (Mb : muVal R β=(ω:O)^η)
    (sa : (ω:O)^η<α) (sb : (ω:O)^η<β) (ξm : ξ≤(ω:O)^η)
    (rb : r<kappaVal R β) (ja : j<kappaVal R α)
    (X : address R α ξ q r∈blockJBar R α ξ)
    (span : address R α ξ q r≤powerTail R α η j)
    (donor : powerTail R β η j≤lhVal β) :
    q<α ∧ q<β ∧ address R β ξ q r∈blockJBar R β ξ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ae
  obtain ⟨b1,bi⟩ := admissible_epsilon be
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ae)
  have aL : Order.IsSuccLimit α := ae ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (zero_lt_one.trans a1)
  have bL : Order.IsSuccLimit β := be ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (zero_lt_one.trans b1)
  let k := kappaVal R α
  let l := kappaVal R β
  rcases ξm.lt_or_eq with nt|e
  · have ant := Ma.symm ▸ nt
    have bnt := Mb.symm ▸ nt
    have W : ∃ w, w<α ∧ w<β ∧
        nuWidth R α ξ=k*w ∧ nuWidth R β ξ=l*w := by
      rcases eq_zero_or_pos ξ with rfl|xp
      · refine ⟨1,a1,b1,?_,?_⟩
        · simpa only [mul_one] using zero_width hR aA ae ant
        · simpa only [mul_one] using zero_width hR bA be bnt
      · obtain ⟨σ,i,E,P⟩ := exists_add_opow_last ξ xp
        have ia := (right_le_opow i one_lt_omega0).trans_lt (P.trans_lt (nt.trans sa))
        have ib := (right_le_opow i one_lt_omega0).trans_lt (P.trans_lt (nt.trans sb))
        exact ⟨i+1,aL.add_one_lt ia,bL.add_one_lt ib,
          nonterminal_width_of_last_power hR aA ae ia ant E,
          nonterminal_width_of_last_power hR bA be ib bnt E⟩
    obtain ⟨w,wa,wb,Va,Vb⟩ := W
    have endA := nuWidth_endpoint hR aA ae ant
    have endB := nuWidth_endpoint hR bA be bnt
    rw [Va] at endA
    rw [Vb] at endB
    rw [blockJBar,if_pos ant,←endA] at X
    have qw : q<w := (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left _).1 (le_self_add.trans_lt X.2))
    refine ⟨qw.trans wa,qw.trans wb,?_⟩
    rw [blockJBar,if_pos bnt,←endB]
    refine ⟨le_self_add.trans le_self_add,?_⟩
    unfold address
    have rLt : nuVal R β ξ+l*q+r < nuVal R β ξ+l*q+l :=
      (add_lt_add_iff_left (nuVal R β ξ+l*q)).2 rb
    have eq : nuVal R β ξ+l*q+l = nuVal R β ξ+l*(q+1) := by
      rw [mul_add_one,←add_assoc]
    exact (rLt.trans_eq eq).trans_le (add_le_add_right (mul_le_mul_right (Order.add_one_le_of_lt qw) l) _)
  · subst ξ
    have ηa := (right_le_opow η one_lt_omega0).trans_lt sa
    have ηb := (right_le_opow η one_lt_omega0).trans_lt sb
    have Va := nuVal_power_exact_of_small hR aA ae (Ma.symm ▸ sa) p Ma.ge
    have Vb := nuVal_power_exact_of_small hR bA be (Mb.symm ▸ sb) p Mb.ge
    have span' : k*q+r≤k*η+j := by
      unfold address powerTail at span
      rw [Va,mul_add,add_assoc,add_assoc] at span
      exact (add_le_add_iff_left (k*(ω:O)^η)).1 span
    have qη1 : q<η+1 := (mul_lt_mul_iff_right₀ kp).1
      (le_self_add.trans_lt (span'.trans_lt (by rw [mul_add_one]; exact (add_lt_add_iff_left _).2 ja)))
    have qη := Order.lt_add_one_iff.1 qη1
    have rB : l*q+r≤l*η+j := by
      rcases qη.lt_or_eq with lt|e
      · exact (((add_lt_add_iff_left _).2 rb).trans_eq (mul_add_one l q).symm).le.trans
          ((mul_le_mul_right (Order.add_one_le_of_lt lt) l).trans le_self_add)
      · rw [e] at span' ⊢
        exact add_le_add_right ((add_le_add_iff_left _).1 span') _
    refine ⟨qη.trans_lt ηa,qη.trans_lt ηb,?_⟩
    unfold blockJBar address
    rw [Mb,if_neg (lt_irrefl _),Vb]
    refine ⟨le_self_add.trans le_self_add,?_⟩
    exact ((by simpa only [add_assoc] using (add_le_add_right rB (l*(ω:O)^η)) :
      l*(ω:O)^η+l*q+r≤l*(ω:O)^η+l*η+j)).trans (by simpa only [powerTail,mul_add] using donor)

end LogicUnity.CrossRepo.DotWilkenBridgePowerTerminal
