import LogicUnity.CrossRepo.Wilken2021W160MaximalExtensionDifference

namespace LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
noncomputable section

theorem nth_append {g : Grid} (h : Grid) {i : ℕ} (P : 1 ≤ i) (I : i ≤ g.length) (j : ℕ) :
    nth (g++h) i j=nth g i j := by
  unfold nth entryAt
  rw [List.getElem?_append_left (by omega)]

theorem valueAt_append_rows (ops : Operators) {g : Grid} (N : g ≠ []) (h : Grid)
    {i : ℕ} (I : i≤g.length) (j : ℕ) :
    valueAt ops (g++h) i j=valueAt ops g i j := by
  induction i generalizing j with
  | zero => simp [valueAt]
  | succ i ih =>
    have previous (j : ℕ) := ih (i.le_succ.trans I) j
    have raw (j : ℕ) := nth_append h (by omega : 1 ≤ i+1) I j
    have refs (j : ℕ) := ers_append_rows N h I j
    have index (j : ℕ) : indexValue ops (g++h) (i+1) j=indexValue ops g (i+1) j := by
      simp only [indexValue,evalArgument,raw,refs]
    have tail (j : ℕ) : tailValue ops (g++h) (i+1) j=tailValue ops g (i+1) j := by
      simp only [tailValue,evalArgument,endpoint,raw,refs]
    induction j with
    | zero => simp [valueAt]
    | succ j ihj =>
      cases j with
      | zero =>
        have row : rowAt (g++h) i=rowAt g i := by
          by_cases Z : i=0
          · subst i; unfold rowAt
            have pos := List.length_pos_iff.2 N
            rw [List.getElem?_append_left (by omega)]
          · exact rowAt_append h (by omega) (by omega)
        rw [valueAt,valueAt,row,previous,index]
      | succ j =>
        rw [valueAt,valueAt,ihj,index,tail]

private theorem rs_base_append (g : Grid) {i : ℕ} (I : 1 ≤ i) (j : ℕ) :
    rs g i j=rs g i 0++rowRefs g i j := by
  by_cases E : (unit g i).address.2=0
  · rw [rs_virtual _ I j E,rs_virtual _ I 0 E]
    simp [rowRefs]
  · rw [rs_named _ I j E,rs_named _ I 0 E]
    simp [rowRefs]

theorem same_head_cut_eval (ops : Operators) (p : Grid) (r : List O) {j : ℕ}
    (J : 1 ≤ j) (Lj : j≤r.length) :
    valueAt ops (p++[r.take j]) (p.length+1) j=valueAt ops (p++[r]) (p.length+1) j := by
  let w := r.take j
  have N : r ≠ [] := List.ne_nil_of_length_pos (J.trans Lj)
  have W : w ≠ [] := List.ne_nil_of_length_pos (by simp [w,List.length_take,min_eq_left Lj]; omega)
  have head : headVal r=headVal w := by
    cases r with
    | nil => contradiction
    | cons b r =>
      cases j with
      | zero => omega
      | succ j => rfl
  have base := same_head_refs p N W head
  have past : valueAt ops (p++[w]) p.length (rowAt (p++[w]) p.length).length =
      valueAt ops (p++[r]) p.length (rowAt (p++[r]) p.length).length := by
    by_cases pn : p=[]
    · simp [pn,valueAt]
    · have pos := List.length_pos_iff.2 pn
      rw [rowAt_append [w] pos le_rfl,rowAt_append [r] pos le_rfl,
        valueAt_append_rows ops pn [w] le_rfl,valueAt_append_rows ops pn [r] le_rfl]
  have raw (k : ℕ) (kp : 1 ≤ k) (kl : k ≤ j) :
      nth (p++[w]) (p.length+1) k=nth (p++[r]) (p.length+1) k := by
    unfold nth entryAt
    simp [w,show k-1<j by omega]
  have refs (k : ℕ) (kp : 1 ≤ k) (kl : k ≤ j) :
      ers (p++[w]) (p.length+1) k=ers (p++[r]) (p.length+1) k := by
    by_cases K : k=1
    · subst k
      by_cases z : p=[]
      · simp [z,ers,ref]
      · rw [appended_head_ers z,appended_head_ers z]
    · have e : k=(k-1)+1 := by omega
      rw [e,ers_row_entry _ (by omega) (by omega),ers_row_entry _ (by omega) (by omega),
        rs_base_append (p++[w]) (i := p.length+1) (by omega) (k-1),rs_base_append (p++[r]) (i := p.length+1) (by omega) (k-1),← base]
      simp [rowRefs,rowAt,w,List.take_take,min_eq_left (by omega : k-1≤j)]
  have ix (k : ℕ) (kp : 1 ≤ k) (kl : k≤j) :
      indexValue ops (p++[w]) (p.length+1) k=indexValue ops (p++[r]) (p.length+1) k := by
    simp only [indexValue,evalArgument,raw k kp kl,refs k kp kl]
  have tail (k : ℕ) (kp : 1 ≤ k) (kl : k≤j) :
      tailValue ops (p++[w]) (p.length+1) k=tailValue ops (p++[r]) (p.length+1) k := by
    simp only [tailValue,evalArgument,endpoint,raw k kp kl,refs k kp kl]
  have V (k : ℕ) (kl : k≤j) :
      valueAt ops (p++[w]) (p.length+1) k=valueAt ops (p++[r]) (p.length+1) k := by
    induction k with
    | zero => simp [valueAt]
    | succ k ih =>
      cases k with
      | zero => rw [valueAt,valueAt,past,ix 1 le_rfl J]
      | succ k => rw [valueAt,valueAt,ih (by omega),ix _ (by omega) kl,tail _ (by omega) (by omega)]
  exact V j le_rfl

theorem value_at_prefix (ops : Operators) {g : Grid} {i j : ℕ} (P : (i,j)∈dom g) :
    value ops (indexPrefix g i j)=valueAt ops g (i+1) (j+1) := by
  obtain ⟨r,R,J⟩ := dom_iff_row.1 P
  obtain ⟨I,E⟩ := List.getElem?_eq_some_iff.1 R
  have L : (g.take i).length=i := by simp [min_eq_left I.le]
  have body : indexPrefix g i j=(g.take i)++[r.take (j+1)] := by simp [indexPrefix,R]
  have trunc : g=(g.take i++[r])++g.drop (i+1) := by
    conv_lhs => rw [← List.take_append_drop (i+1) g,List.take_succ_eq_append_getElem I,E]
  obtain ⟨A,B,_⟩ := prefix_last R J
  unfold value
  rw [A,B,List.length_take,min_eq_left (by omega : j+1≤r.length),body]
  have H := same_head_cut_eval ops (g.take i) r (by omega : 1≤j+1) (by omega)
  rw [L] at H
  rw [H]
  conv_rhs => rw [trunc]
  exact (valueAt_append_rows ops (by simp) _ (by simp [L]) _).symm

#print axioms value_at_prefix
end
end LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation
