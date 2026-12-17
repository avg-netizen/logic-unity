import LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap

namespace LogicUnity.CrossRepo.Wilken2021W78AllUnitGlobalCaps
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
noncomputable section

private theorem end_zero : tEnd (0:O)=0 := by
  have no : ¬∃ a b, IsLastSplit a b (0:O) := by
    rintro ⟨a,b,h⟩
    have hb : b ≤ a+b := le_add_self
    rw [← h.1] at hb
    exact h.2.2.1 (le_antisymm hb zero_le)
  simp [tEnd,lastSplit,no]

private theorem endpoint_le (r : Grid) (i j : ℕ) : endpoint r i j ≤ nth r i j := by
  unfold endpoint
  by_cases h : nth r i j=0
  · simp [h,end_zero]
  · exact tEnd_le h

private theorem head_map_end (row : List O) : headVal (row.map tEnd)=tEnd (headVal row) := by
  cases row <;> simp [headVal,end_zero]

private theorem endpoint_row (r : Grid) (i : ℕ) : endpoint r i 1=tEnd (headVal (rowAt r i)) := by
  unfold endpoint nth entryAt headVal rowAt
  cases h : r[i-1]? with
  | none => rfl
  | some row => cases row <;> rfl

private theorem first_raw (r : Grid) : nth r 1 1=firstVal r := by
  unfold nth entryAt firstVal firstRow headVal
  cases r with
  | nil => rfl
  | cons row r => cases row <;> rfl

private theorem associ_tail_lookup (r : Grid) {i : ℕ} (h : 2 ≤ i) :
    (headSegments (assoc r).tail)[i-2]?= (r[i-1]?).map (fun row => upsilonSeg (tEnd (headVal row))) := by
  cases r with
  | nil => simp [headSegments,assoc]
  | cons row rest =>
    have k : i-1=(i-2)+1 := by omega
    rw [k]
    simp [headSegments,assoc,List.map_map,head_map_end,Function.comp_def]

private theorem associ_tail_get {r : Grid} {i : ℕ} (lo : 2 ≤ i) (hi : i ≤ r.length) :
    ∃ h : i-2 < (headSegments (assoc r).tail).length,
      (headSegments (assoc r).tail)[i-2]=upsilonSeg (endpoint r i 1) := by
  apply List.getElem?_eq_some_iff.1
  rw [associ_tail_lookup r lo,List.getElem?_eq_getElem (by omega : i-1 < r.length),endpoint_row]
  simp [rowAt,List.getElem?_eq_getElem (by omega : i-1 < r.length)]

private theorem segment_bound {a l : O} {t : ℕ} (L : l=0 ∨ IsSuccLimit l)
    (h : segLE (upsilonSeg a) (l,t)) : a < upsilon (l+(t:O)+1) := by
  have p := (upsilonSeg_spec a).2.2
  apply p.trans_le
  apply upsilon_strictMono.monotone
  apply add_le_add_left
  have H := Prod.Lex.toLex_le_toLex.1 h
  rcases H with e | ⟨e,n⟩
  · have lim := L.resolve_left (fun e0 => by rw [e0] at e; exact not_lt_zero e)
    have aux : ∀ n : ℕ, (upsilonSeg a).1 + (n:O) < l := by
      intro n
      induction n with
      | zero => simpa using e
      | succ n ih => rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one]; exact lim.succ_lt ih
    exact (aux _).le.trans le_self_add
  · change (upsilonSeg a).1=l at e
    change (upsilonSeg a).2 ≤ t at n
    rw [e]
    exact add_le_add_right (Nat.cast_le.2 n) l

private theorem root_lambda {l : O} {t : ℕ} (L : l=0 ∨ IsSuccLimit l) (p : 1 < 1+upsilon (l+(t:O))) :
    globalLambda (1+upsilon (l+(t:O)))=upsilon (l+(t:O)+1) := by
  have ne : l+(t:O)≠0 := by intro h; rw [h,upsilon_zero,add_zero] at p; exact (lt_irrefl _ p)
  have E := upsilon_eps _ ne
  have A : 1+upsilon (l+(t:O))=upsilon (l+(t:O)) := by
    have h : (1:O)<ω^upsilon (l+(t:O)) := E.symm ▸ one_lt_of_eps E
    exact E ▸ add_omega0_opow h
  rw [A]
  cases t with
  | zero =>
    have L' := L.resolve_left (by simpa using ne)
    simpa using globalLambda_limit L'
  | succ k =>
    rw [Nat.cast_succ,← add_assoc]
    exact globalLambda_successor _

private theorem singleton_run {r : Grid} (nu : NuRegularRows r) (κ : KappaRegularRows r)
    {start last : ℕ} (lo : 1 ≤ start) (le : start ≤ last) (hi : last ≤ r.length)
    (w : ∀ k, start ≤ k → k < last → (rowAt r k).length ≤ 1) :
    endpoint r last 1 ≤ endpoint r start 1 := by
  have aux : ∀ k, start ≤ k → k ≤ last → endpoint r k 1 ≤ endpoint r start 1 := by
    intro k sk
    induction k, sk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k sk ih =>
      intro kl
      exact (singleton_endpoint_nonincrease nu κ (by omega) (by omega) (w k sk (by omega))).trans
        (ih (by omega))
  exact aux last le le_rfl

private theorem virtual_before_first {c : IndexChain} (κ : KappaNuUpsilon c)
    {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ c.rows.length) (no : ¬ (candidates c.rows i).Nonempty)
    :
    endpoint c.rows i 1 ≤ endpoint c.rows 1 1 := by
  let r := c.rows
  by_cases e : i=1
  · subst i; exact le_rfl
  have il : 1 < i := by omega
  by_cases W : ∃ k, 1 ≤ k ∧ k < i ∧ 1 < (rowAt r k).length
  · let k := Nat.find W
    have ⟨kl,ki,kw⟩ := Nat.find_spec W
    have E : endpoint r i 1 < endpoint r k 1 := by
      apply lt_of_not_ge
      intro ge
      have q : k-1 < r.length := by dsimp [r]; omega
      have h : r[k-1]?=some (rowAt r k) := by simp [rowAt,List.getElem?_eq_getElem q]
      have K : k-1+1=k := by omega
      exact no ⟨_,candidate_exact.2 (show Eligible r i (k-1,0) from
        ⟨_,h,by change k-1+1 < i; rw [K]; exact ki,kw,by change endpoint r (k-1+1) 1 ≤ endpoint r i 1; rw [K]; exact ge⟩)⟩
    have s : ∀ j, 1 ≤ j → j < k → (rowAt r j).length ≤ 1 := by
      intro j jl jk
      exact le_of_not_gt fun jw => jk.not_ge (Nat.find_min' W ⟨jl,jk.trans ki,jw⟩)
    have H := singleton_run κ.1 κ.2.2 (start := 1) le_rfl kl (ki.le.trans hi) s
    exact E.le.trans H
  · have s : ∀ j, 1 ≤ j → j < i → (rowAt r j).length ≤ 1 :=
      fun j jl ji => le_of_not_gt fun jw => W ⟨j,jl,ji,jw⟩
    exact singleton_run κ.1 κ.2.2 (start := 1) le_rfl lo hi s

private theorem last_mem {α : Type*} {xs : List α} {x : α} (h : xs.getLast?=some x) : x∈xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    cases xs with
    | nil => simpa using h.symm
    | cons b xs => exact List.mem_cons_of_mem _ (ih (by simpa using h))

theorem virtual_unit_cap {c : IndexChain} (κ : KappaNuUpsilon c)
    {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ c.rows.length) (no : ¬ (candidates c.rows i).Nonempty)
    (pos : 1 < (unit c.rows i).value) :
    endpoint c.rows i 1 ≤ globalLambda (unit c.rows i).value := by
  let r := c.rows
  rw [unit_virtual no,fallback] at pos ⊢
  split
  · rename_i m hm
    rw [hm] at pos
    have H := List.mem_filter.1 (last_mem hm)
    have mi : m.1 ≤ i := of_decide_eq_true H.2
    obtain ⟨row,hr,hs⟩ := signature_actual_endpoint r H.1
    have ml := (signature_in_domain r H.1).1
    have es : m.2=upsilonSeg (endpoint r m.1 1) := by
      rw [endpoint_row]
      simp [rowAt,hr,head_map_end] at hs ⊢
      exact hs
    have hseg : segLE (upsilonSeg (endpoint r i 1)) m.2 := by
      rcases mi.eq_or_lt with e | lt
      · rw [es,e]; exact le_rfl
      · by_cases M : m.1=1
        · rw [es,M]
          exact upsilonSeg_mono (virtual_before_first κ lo hi no)
        · obtain ⟨g,eg⟩ := associ_tail_get (r := r) (by omega : 2 ≤ m.1) (mi.trans hi)
          obtain ⟨h,eh⟩ := associ_tail_get (r := r) (by omega : 2 ≤ i) hi
          have PW := (List.pairwise_cons.1 κ.2.1.2.2.2.2.2).2
          have C := List.pairwise_iff_getElem.1 PW (m.1-2) (i-2) g h (by omega)
          rw [eg,eh,← es] at C
          exact C
    have L : m.2.1=0 ∨ IsSuccLimit m.2.1 := by rw [es]; exact (upsilonSeg_spec _).1
    change endpoint r i 1 ≤ globalLambda (1+upsilon (m.2.1+(m.2.2:O)))
    rw [root_lambda L pos]
    exact (segment_bound L hseg).le
  · rename_i hm
    rw [hm] at pos
    let l := (initialSegment r).1
    have L : IsSuccLimit l := by
      rcases (upsilonSeg_spec (firstVal r)).1 with e | w
      · change l=0 at e
        change 1 < 1+upsilon l at pos
        rw [e,upsilon_zero,add_zero] at pos
        exact (lt_irrefl _ pos).elim
      · exact w
    change endpoint r i 1 ≤ globalLambda (1+upsilon l)
    rw [show (1+upsilon l)=1+upsilon (l+(0:ℕ)) by simp,root_lambda (.inr L) (by simpa using pos)]
    simp only [Nat.cast_zero,add_zero]
    exact (virtual_before_first κ lo hi no).trans
      ((endpoint_le r 1 1).trans ((first_raw r).symm ▸ κ.2.1.2.1))

theorem all_unit_caps {c : IndexChain} (κ : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ c.rows.length) (pos : 1 < (unit c.rows i).value) :
    endpoint c.rows i 1 ≤ globalLambda (unit c.rows i).value := by
  by_cases h : (candidates c.rows i).Nonempty
  · exact named_unit_cap κ md hi h
  · exact virtual_unit_cap κ lo hi h pos

end
end LogicUnity.CrossRepo.Wilken2021W78AllUnitGlobalCaps
open LogicUnity.CrossRepo.Wilken2021W78AllUnitGlobalCaps
#print axioms virtual_unit_cap
#print axioms all_unit_caps
