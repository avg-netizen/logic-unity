import LogicUnity.CrossRepo.Wilken2021W186StrictNuLower
namespace LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open LogicUnity.CrossRepo.Wilken2021W186StrictNuLower
noncomputable section

theorem actual_operand_mem (c : IndexChain) {i j : ℕ} (il : 1 ≤ i) (ih : i ≤ c.rows.length)
    (jl : 1 ≤ j) (jh : j ≤ (rowAt c.rows i).length) :
    nth c.rows i j∈rowAt c.rows i := by
  rw [nth_current il ih jl jh]
  exact List.getElem_mem _

theorem countable_operands (c : IndexChain) (G : GuardedRegular c) : CountableGrid c.rows := by
  intro i j il ih jl jh
  exact G.2.2 _ (List.mem_of_getElem? (row_lookup il ih)) _ (actual_operand_mem c il ih jl jh)

theorem evaluation_row_handoff (c : IndexChain) (G : GuardedRegular c) (nz : c.rows≠[[0]])
    {i : ℕ} (I : i < c.rows.length) :
    valueAt fixedOps c.rows i (rowAt c.rows i).length < valueAt fixedOps c.rows (i+1) 1 := by
  have il : 1 ≤ i+1 := by omega
  have ih : i+1 ≤ c.rows.length := by omega
  have R := List.mem_of_getElem? (row_lookup il ih)
  have jf := List.length_pos_iff.2 (c.nonemptyRow _ R)
  have n := (good_regular c G.1 nz).pos _ R _ (actual_operand_mem c il ih le_rfl jf)
  have V := valid_head G.1 G.2.1 (countable_operands c G) il ih le_rfl
  have z := tracking_kappa_positive V n
  rw [valueAt]
  apply lt_add_of_pos_right
  exact z

theorem evaluation_column_handoff (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {i j : ℕ} (il : 1 ≤ i) (ih : i ≤ c.rows.length)
    (jl : 1 ≤ j) (jh : j < (rowAt c.rows i).length) :
    valueAt fixedOps c.rows i j < valueAt fixedOps c.rows i (j+1) := by
  have n := (good_regular c G.1 nz).pos _ (List.mem_of_getElem? (row_lookup il ih)) _
    (actual_operand_mem c il ih (show 1≤j+1 by omega) (show j+1≤(rowAt c.rows i).length by omega))
  have V := valid_tail_nu G.1 G.2.1 (countable_operands c G) il ih jl jh le_rfl
  have L := operator_nu_strict_base V n
  have tv := nonfinal_tail_is_eval c G T nz il ih jl jh
  rw [ers_row_entry _ il jl,← tv] at L
  have v : indexValue fixedOps c.rows i (j+1)=fixedOps.nu (ers c.rows i (j+1)) (nth c.rows i (j+1)) := by
    unfold indexValue evalArgument
    rw [if_neg (show j+1≠1 by omega)]
  rw [ers_row_entry _ il jl] at v
  rw [← v] at L
  have H : valueAt fixedOps c.rows i (j+1) = valueAt fixedOps c.rows i j +
      (indexValue fixedOps c.rows i (j+1)-tailValue fixedOps c.rows i j) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [valueAt]
  rw [H]
  have P : 0 < indexValue fixedOps c.rows i (j+1)-tailValue fixedOps c.rows i j := by
    apply pos_iff_ne_zero.2
    intro Z
    have C := Ordinal.add_sub_cancel_of_le L.le
    rw [Z,add_zero] at C
    exact L.ne C
  exact lt_add_of_pos_right _ P

theorem evaluation_row_mono (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {i j k : ℕ} (il : 1 ≤ i) (ih : i ≤ c.rows.length)
    (jl : 1 ≤ j) (jk : j ≤ k) (K : k ≤ (rowAt c.rows i).length) :
    valueAt fixedOps c.rows i j ≤ valueAt fixedOps c.rows i k := by
  induction k,jk using Nat.le_induction with
  | base => exact le_rfl
  | succ k jK ih' =>
    exact (ih' (by omega)).trans (evaluation_column_handoff c G T nz il ih (by omega) (by omega)).le

private theorem row_end_mono (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {i k : ℕ} (ik : i ≤ k) (K : k ≤ c.rows.length) :
    valueAt fixedOps c.rows i (rowAt c.rows i).length ≤ valueAt fixedOps c.rows k (rowAt c.rows k).length := by
  induction k,ik using Nat.le_induction with
  | base => exact le_rfl
  | succ k iK H =>
    have kl : 1 ≤ k+1 := by omega
    have R := List.mem_of_getElem? (row_lookup kl K)
    have jr := List.length_pos_iff.2 (c.nonemptyRow _ R)
    have between := evaluation_row_handoff c G nz (i:=k) (by omega)
    have within := evaluation_row_mono c G T nz kl K (j:=1) le_rfl jr le_rfl
    exact (H (by omega)).trans (between.le.trans within)

theorem evaluation_strict_lex (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {i j k l : ℕ}
    (I : 1 ≤ i) (J : 1 ≤ j) (J' : j ≤ (rowAt c.rows i).length)
    (K : k ≤ c.rows.length) (L : 1 ≤ l) (L' : l ≤ (rowAt c.rows k).length)
    (earlier : i < k ∨ (i=k ∧ j < l)) :
    valueAt fixedOps c.rows i j < valueAt fixedOps c.rows k l := by
  rcases earlier with small | ⟨rfl,inside⟩
  · have before := evaluation_row_mono c G T nz I (by omega) J J' le_rfl
    have cross := evaluation_row_handoff c G nz (i:=i) (by omega)
    by_cases adj : i+1=k
    · rw [adj] at cross
      exact (before.trans_lt cross).trans_le (evaluation_row_mono c G T nz (by omega) K le_rfl L L')
    · have w1 : 1 ≤ (rowAt c.rows (i+1)).length :=
        List.length_pos_iff.2 (c.nonemptyRow _ (List.mem_of_getElem?
          (row_lookup (by omega : 1 ≤ i+1) (by omega : i+1 ≤ c.rows.length))))
      have e := evaluation_row_mono c G T nz (by omega : 1 ≤ i+1) (by omega : i+1 ≤ c.rows.length) le_rfl w1 le_rfl
      have X : i+1 ≤ k-1 := by omega
      have M := row_end_mono c G T nz X (by omega : k-1 ≤ c.rows.length)
      have N := evaluation_row_handoff c G nz (i:=k-1) (by omega)
      have Eq : k-1+1=k := by omega
      rw [Eq] at N
      exact (before.trans_lt cross).trans_le (e.trans (M.trans
        (N.le.trans (evaluation_row_mono c G T nz (by omega) K le_rfl L L'))))
  · have strict := evaluation_column_handoff c G T nz I K J (J'.lt_of_ne (by omega))
    exact strict.trans_le (evaluation_row_mono c G T nz I K (by omega) (by omega) L')

theorem proper_prefix_value_strict (c d : IndexChain) (G : GuardedRegular d) (T : Tracking d)
    (nz : d.rows≠[[0]]) (H : ProperPrefix c.rows d.rows) :
    value fixedOps c.rows < value fixedOps d.rows := by
  obtain ⟨⟨i,j⟩,P,C,N⟩ := H
  obtain ⟨r,R,J⟩ := dom_iff_row.1 P
  obtain ⟨I,RI⟩ := List.getElem?_eq_some_iff.1 R
  have row : rowAt d.rows (i+1)=r := by simp [rowAt,R]
  have L : 1 ≤ (rowAt d.rows d.rows.length).length :=
    List.length_pos_iff.2 (d.nonemptyRow _ (List.mem_of_getElem? (row_lookup
      (List.length_pos_iff.2 d.nonempty) le_rfl)))
  have earlier : i+1 < d.rows.length ∨
      (i+1=d.rows.length ∧ j+1 < (rowAt d.rows d.rows.length).length) := by
    by_cases h : i+1 < d.rows.length
    · exact .inl h
    · have eq : i+1=d.rows.length := by omega
      refine .inr ⟨eq,?_⟩
      rw [← eq,row]
      refine (Nat.succ_le_of_lt J).lt_of_ne ?_
      intro E
      have W : d.rows=d.rows.take i++[r] := by
        conv_lhs => rw [← (List.take_length : d.rows.take d.rows.length=d.rows),← eq,List.take_succ_eq_append_getElem I,RI]
      apply N
      rw [C]
      change d.rows.take i++[(d.rows[i]?.getD []).take (j+1)]=d.rows
      change j+1=r.length at E
      rw [R,Option.getD_some,E,List.take_length,← W]
  change value fixedOps c.rows < valueAt fixedOps d.rows d.rows.length (rowAt d.rows d.rows.length).length
  rw [C,value_at_prefix fixedOps P]
  exact evaluation_strict_lex d G T nz (by omega) (by omega) (row.symm ▸ Nat.succ_le_of_lt J)
    le_rfl L le_rfl earlier

#print axioms evaluation_row_handoff
#print axioms evaluation_column_handoff
#print axioms evaluation_strict_lex
#print axioms proper_prefix_value_strict
end
end LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
