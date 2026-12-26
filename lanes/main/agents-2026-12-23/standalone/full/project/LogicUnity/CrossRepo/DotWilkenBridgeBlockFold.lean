-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenBridgeBlockFold; 102 of 119 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightBelowBaseCaps

/-! # DotWilkenBridgeBlockFold

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenBridgeBlockFold:
`address`, `nonterminal_width_of_last_power`, `zero_width`, `terminal_wall_before_next_cell`,
`fold_block_address`.
-/

namespace LogicUnity.CrossRepo.DotWilkenBridgeBlockFold

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight

open RnCarlsonRecurrence (exists_add_opow_last)

noncomputable def address (R : Rows) (α ξ q r : O) : O :=
    nuVal R α ξ + kappaVal R α * q + r

theorem nonterminal_width_of_last_power {R : Rows} (hR : presents (· ≤ 2) false R)
    {α ξ η σ : O} (aA : α<A) (ep : (ω:O)^α=α) (ηa : η<α)
    (nt : ξ<muVal R α) (E : ξ=σ+(ω:O)^η) :
    nuWidth R α ξ = kappaVal R α*(η+1) := by
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  have le : (ω:O)^η≤ξ := E ▸ le_add_self
  have pt := le.trans_lt nt
  have P := powerCap_below_base hR aA ep ηa pt
  have J : powerWidthIdx R α η=η+1 := mul_left_cancel₀ ap.ne' P
  rw [E,nuWidth_shift hR aA ep (opow_pos _ omega0_pos) (E ▸ nt),
    ← powerWidthIdx_mul hR aA ep pt,J]

theorem zero_width {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aA : α<A) (ep : (ω:O)^α=α) (nt : 0<muVal R α) :
    nuWidth R α 0 = kappaVal R α := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  rw [nuWidth,nuVal_succ_eq_lh2_add_kappa hR a1 aA ai nt,
    lh2_nuVal_zero hR a1 aA ai,nuVal_zero hR a1 aA ai,Ordinal.add_sub_cancel]

theorem terminal_wall_before_next_cell {R : Rows} (hR : presents (· ≤ 2) false R)
    {α η : O} (aA : α<A) (ep : (ω:O)^α=α) (ηa : η<α)
    (eq : muVal R α=(ω:O)^η) :
    lhVal α < nuVal R α (muVal R α) + kappaVal R α*(η+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have cap := terminal_cap_below_base hR aA ep ηa eq.symm
  let v := nuVal R α (muVal R α)
  have V := (nuVal_mem_nuSet hR a1 aA ai (ξ:=muVal R α) le_rfl).1
  by_contra! ge
  have H : liftChart R α v (α*(η+1))≤lhVal α := by
    rw [←add_zero (α*(η+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]
    exact ge
  have F := (chart_adjunction hR aA ep V.2).1 H
  have e : terminalCap R α η = lowerChart R α v (lhVal α) := by
    unfold terminalCap
    rw [←eq]
  exact cap.not_ge (e.symm ▸ F)

private theorem address_in_block_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {α ξ q r w : O} (aA : α<A) (ep : (ω:O)^α=α)
    (nt : ξ<muVal R α) (E : nuWidth R α ξ=kappaVal R α*w)
    (rk : r<kappaVal R α) :
    address R α ξ q r∈blockJBar R α ξ ↔ q<w := by
  let v := nuVal R α ξ
  let k := kappaVal R α
  have p := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  unfold blockJBar
  rw [if_pos nt]
  have edge : nuVal R α (ξ+1)=v+k*w := (nuWidth_endpoint hR aA ep nt).symm.trans (congrArg (v+·) E)
  rw [edge]
  constructor
  · intro M
    exact (mul_lt_mul_iff_right₀ p).1 ((add_lt_add_iff_left v).1
      (le_self_add.trans_lt M.2 : v+k*q<v+k*w))
  · intro qw
    refine ⟨(le_self_add : v≤v+k*q).trans le_self_add,?_⟩
    change v+k*q+r<v+k*w
    rw [add_assoc]
    exact (add_lt_add_iff_left v).2
      (((add_lt_add_iff_left (k*q)).2 rk).trans_le
        ((mul_add_one k q).symm.le.trans (mul_le_mul_right (Order.add_one_le_of_lt qw) k)))

/-- An address in the smaller-μ component lands in the matching
(nonterminal) block of the donor component after rescaling its
grid coordinate and keeping its remainder. -/
theorem fold_block_address {R : Rows} (hR : presents (· ≤ 2) false R) {α β ξ q r : O}
    (aA : α<A) (bA : β<A) (ae : (ω:O)^α=α) (be : (ω:O)^β=β)
    (μa : muVal R α<α) (μb : muVal R α<β) (high : muVal R α<muVal R β)
    (ξμ : ξ≤muVal R α) (ra : r<kappaVal R α) (rb : r<kappaVal R β)
    (M : address R α ξ q r∈blockJBar R α ξ) :
    q<α ∧ q<β ∧ address R β ξ q r∈blockJBar R β ξ := by
  have tnt := ξμ.trans_lt high
  have ali := ae ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (zero_lt_one.trans (admissible_epsilon ae).1)
  have bli := be ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (zero_lt_one.trans (admissible_epsilon be).1)
  rcases eq_zero_or_pos ξ with rfl|p
  · have a0 := muVal_pos_of_epsilon hR aA ae
    have qa := (address_in_block_iff (w:=1) hR aA ae a0
       (by simpa using zero_width hR aA ae a0) ra).1 M
    exact ⟨qa.trans (admissible_epsilon ae).1,qa.trans (admissible_epsilon be).1,
      (address_in_block_iff (w:=1) hR bA be tnt (by simpa using zero_width hR bA be tnt) rb).2 qa⟩
  · rcases ξμ.lt_or_eq with nt|e
    · obtain ⟨σ,η,E,P⟩ := exists_add_opow_last ξ p
      have ημ := (right_le_opow η one_lt_omega0).trans (P.trans ξμ)
      have W := nonterminal_width_of_last_power hR aA ae (ημ.trans_lt μa) nt E
      have W' := nonterminal_width_of_last_power hR bA be (ημ.trans_lt μb) tnt E
      have qa := (address_in_block_iff hR aA ae nt W ra).1 M
      exact ⟨qa.trans (ali.add_one_lt (ημ.trans_lt μa)),
        qa.trans (bli.add_one_lt (ημ.trans_lt μb)),
        (address_in_block_iff hR bA be tnt W' rb).2 qa⟩
    · subst ξ
      obtain ⟨η,_,E⟩ := muVal_exists_opow hR aA ae
      have ημ := (right_le_opow η one_lt_omega0).trans_eq E.symm
      have upper := terminal_wall_before_next_cell hR aA ae (ημ.trans_lt μa) E
      have W' := nonterminal_width_of_last_power hR bA be (ημ.trans_lt μb) high
        (show muVal R α=0+ω^η by rw [zero_add,E])
      rw [blockJBar,if_neg (lt_irrefl _)] at M
      have l : nuVal R α (muVal R α) + kappaVal R α * q <
          nuVal R α (muVal R α) + kappaVal R α * (η+1) :=
        le_self_add.trans_lt (M.2.trans_lt upper)
      have qa : q<η+1 := (mul_lt_mul_iff_right₀
        (zero_lt_one.trans (native_kappa_gt_one hR aA ae))).1 ((add_lt_add_iff_left _).1 l)
      exact ⟨qa.trans (ali.add_one_lt (ημ.trans_lt μa)),
        qa.trans (bli.add_one_lt (ημ.trans_lt μb)),
        (address_in_block_iff hR bA be high W' rb).2 qa⟩

end LogicUnity.CrossRepo.DotWilkenBridgeBlockFold
