import LogicUnity.CrossRepo.Wilken2021W80VirtualReferenceSeed

namespace LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W80VirtualReferenceSeed
noncomputable section

/- Imported elementary list calculations appear here in a private interface. -/
private theorem end_le (x : O) : tEnd x ≤ x := by
  by_cases z : x=0
  · subst x
    have no : ¬∃ a b, IsLastSplit a b (0:O) := by
      rintro ⟨a,b,h⟩
      have hb : b ≤ a+b := le_add_self
      rw [← h.1] at hb
      exact h.2.2.1 (le_antisymm hb zero_le)
    simp [tEnd,lastSplit,no]
  · exact tEnd_le z

private theorem get_of_rowAt {r : Grid} {i j : ℕ} (_hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : j ≤ (rowAt r i).length) : nth r i j=(rowAt r i)[j-1]'(by omega) := by
  have G (Q : Option (List O)) (hq : j ≤ (Q.getD []).length) :
      (Q.bind fun row => row[j-1]?).getD 0 = (Q.getD [])[j-1]'(by omega) := by
    cases Q with
    | none => simp at hq; omega
    | some row =>
      simp only [Option.getD_some,Option.bind_some] at hq ⊢
      simp [List.getElem?_eq_getElem (by omega : j-1 < row.length)]
  exact G r[i-1]? h

private theorem rowAt_mem {r : Grid} {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ r.length) :
    rowAt r i ∈ r := by
  unfold rowAt
  rw [List.getElem?_eq_getElem (by omega : i-1 < r.length)]
  exact List.getElem_mem _

private theorem edge_at {r : Grid} (nu : NuRegularRows r) {i j : ℕ}
    (lo : 1 ≤ i) (hi : i ≤ r.length) (hj : 1 ≤ j) (hlt : j < (rowAt r i).length) :
    IsEps (endpoint r i j) ∧ nth r i (j+1) ≤ segmentMu (endpoint r i j) := by
  have E := (List.isChain_iff_getElem.1 (nu _ (rowAt_mem lo hi)).2) (j-1) (by omega)
  obtain ⟨ne,nb⟩ := E
  rw [endpoint,get_of_rowAt lo hj hlt.le]
  rw [get_of_rowAt lo (by omega) (by omega)]
  refine ⟨ne,?_⟩
  convert nb using 2; omega

private theorem grow_at {r : Grid} (nu : NuRegularRows r) {i j : ℕ}
    (lo : 1 ≤ i) (hi : i ≤ r.length) (hj : 1 ≤ j) (hlt : j+1 < (rowAt r i).length) :
    endpoint r i j < endpoint r i (j+1) := by
  have h := (List.pairwise_iff_getElem.1 (nu _ (rowAt_mem lo hi)).1) (j-1) (j+1-1)
    (by rw [List.length_dropLast]; omega) (by rw [List.length_dropLast]; omega) (by omega)
  rw [List.getElem_dropLast,List.getElem_dropLast] at h
  rw [endpoint,endpoint,get_of_rowAt lo hj (by omega),get_of_rowAt lo (by omega) (by omega)]
  exact h



theorem rs_append {r : Grid} {i j : ℕ} (lo : 1 ≤ i) (jl : 1 ≤ j)
    (hi : j ≤ (rowAt r i).length) : rs r i j=rs r i (j-1)++[endpoint r i j] := by
  have ht : rowRefs r i j=rowRefs r i (j-1)++[endpoint r i j] := by
    unfold rowRefs endpoint
    rw [get_of_rowAt lo jl hi]
    conv_lhs => rw [show j=j-1+1 by omega, List.take_succ_eq_append_getElem (by omega)]
    simp only [List.map_append,List.map_cons,List.map_nil]
  by_cases vz : (unit r i).address.2=0
  · rw [rs_virtual r lo j vz,rs_virtual r lo (j-1) vz,ht,List.append_assoc]
  · rw [rs_named r lo j vz,rs_named r lo (j-1) vz,ht,List.append_assoc]

def LegalAnchor (r : List O) (a : O) : Prop :=
  ∃ l, (l=0 ∨ IsSuccLimit l) ∧ Anchored l r a

theorem refs_admissibility (c : IndexChain) (κ : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c.rows.length) :
    (LegalAnchor (rs c.rows i 0) (unit c.rows i).value ∧
      endpoint c.rows i 1 ≤ ceiling (unit c.rows i).value) ∧
    ∀ j, 1 ≤ j → j < (rowAt c.rows i).length →
      LegalAnchor (rs c.rows i j) (endpoint c.rows i j) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let r := c.rows
    have base : LegalAnchor (rs r i 0) (unit r i).value ∧ endpoint r i 1 ≤ ceiling (unit r i).value := by
      by_cases named : (candidates r i).Nonempty
      · obtain ⟨b,⟨row,hr,bi,bj,be⟩,_,ha,hv⟩ := unit_max named
        have J : b.2+1 < (rowAt r (b.1+1)).length := by simp [rowAt,r,hr,bj]
        have vz : (unit r i).address.2≠0 := by simp [ha]
        have B := (ih (b.1+1) bi (by omega) (bi.le.trans hi)).2 (b.2+1) (by omega) J
        rw [rs_named r lo 0 vz,ha,hv]
        simp only [rowRefs,List.take_zero,List.map_nil,List.append_nil]
        refine ⟨B,?_⟩
        have ae := (edge_at κ.1 (i := b.1+1) (j := b.2+1) (by omega) (bi.le.trans hi) (by omega) J).1
        have cap := named_unit_cap κ md hi named
        rw [hv] at cap
        rwa [ceiling,if_neg (one_lt_of_eps ae).ne']
      · obtain ⟨l,L,A,cap⟩ := virtual_seed κ lo hi named
        have vz : (unit r i).address.2=0 := by rw [unit_virtual named]; exact fallback_zero_column r i
        rw [rs_virtual r lo 0 vz]
        simp only [rowRefs,List.take_zero,List.map_nil,List.append_nil]
        exact ⟨⟨l,L,A⟩,cap⟩
    refine ⟨base,?_⟩
    intro j
    induction j with
    | zero => omega
    | succ n jh =>
      intro npos nonlast
      rw [rs_append lo npos nonlast.le]
      simp only [Nat.add_sub_cancel]
      obtain ⟨ae,_⟩ := edge_at κ.1 lo hi npos nonlast
      cases n with
      | zero =>
        obtain ⟨⟨l,L,A⟩,cap⟩ := base
        have lt : (unit r i).value < endpoint r i 1 := κ.2.2.1 i lo hi (by simpa using nonlast)
        exact ⟨l,L,anchored_extend L A lt ae cap⟩
      | succ n =>
        have nlt : n+1 < (rowAt r i).length := by change n+1 < (rowAt c.rows i).length; omega
        obtain ⟨l,L,A⟩ := jh (by omega) nlt
        have ab := grow_at κ.1 lo hi (by omega : 1 ≤ n+1) nonlast
        have ⟨ep,bd⟩ := edge_at κ.1 lo hi (by omega : 1 ≤ n+1) nlt
        have q := (end_le _).trans bd
        exact ⟨l,L,anchored_extend_mu L A ep ae ab q (md i (n+1) lo hi (by omega) nlt)⟩

theorem rs_nonfinal_admissible {c : IndexChain} (κ : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    {i j : ℕ} (lo : 1 ≤ i) (hi : i ≤ c.rows.length) (hj : j < (rowAt c.rows i).length) :
    IsExtRS (rs c.rows i j) := by
  cases j with
  | zero =>
    obtain ⟨l,L,A⟩ := (refs_admissibility c κ md i lo hi).1.1
    exact ⟨l,anchored_rs L A⟩
  | succ j =>
    obtain ⟨l,L,A⟩ := (refs_admissibility c κ md i lo hi).2 (j+1) (by omega) hj
    exact ⟨l,anchored_rs L A⟩

theorem nu_selected_domain {c : IndexChain} (κ : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    {i j : ℕ} (lo : 1 ≤ i) (hi : i ≤ c.rows.length) (jl : 1 ≤ j) (jh : j < (rowAt c.rows i).length) :
    IsExtRS (rs c.rows i j) ∧ rs c.rows i j ≠ [] ∧
      endpoint c.rows i (j+1) ≤ segmentMu (endpoint c.rows i j) ∧
      ¬ IsLimitUpsilonRoot (endpoint c.rows i j) := by
  refine ⟨rs_nonfinal_admissible κ md lo hi jh,?_,?_,md i j lo hi jl jh⟩
  · rw [rs_append lo jl jh.le]
    simp
  · exact (end_le _).trans (edge_at κ.1 lo hi jl jh).2

theorem kappa_selected_domain {c : IndexChain} (κ : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ c.rows.length) :
    IsExtRS (rs c.rows i 0) ∧ endpoint c.rows i 1 ≤ ceiling (unit c.rows i).value := by
  obtain ⟨⟨l,L,A⟩,cap⟩ := (refs_admissibility c κ md i lo hi).1
  exact ⟨⟨l,anchored_rs L A⟩,cap⟩

private theorem ref_in_range (c : IndexChain) {i j : ℕ} (lo : 1 ≤ i)
    (hi : i ≤ c.rows.length) (jl : 1 ≤ j) (jh : j ≤ (rowAt c.rows i).length) :
    ref c.rows i j=(1,0) ∨
      1 ≤ (ref c.rows i j).1 ∧ (ref c.rows i j).1 ≤ c.rows.length ∧
      1 ≤ (ref c.rows i j).2 ∧ (ref c.rows i j).2 < (rowAt c.rows (ref c.rows i j).1).length := by
  induction i generalizing j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [ref]
      by_cases j1 : j=1
      · simp [j1]
      · change j ≤ (rowAt c.rows 1).length at jh
        exact .inr ⟨le_rfl,hi,by omega,by change j-1 < (rowAt c.rows 1).length; omega⟩
    | succ k =>
      rw [ref]
      split
      · apply ih (by omega) (by omega) _ le_rfl
        have ne := c.nonemptyRow _ (rowAt_mem (i := k+1) (by omega) (by omega))
        exact Nat.one_le_iff_ne_zero.2 (fun n => ne (List.length_eq_zero_iff.1 n))
      · rename_i w
        exact .inr ⟨lo,hi,by omega,by change j-1 < (rowAt c.rows (k+1+1)).length; omega⟩

theorem ers_admissible {c : IndexChain} (κ : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    {i j : ℕ} (lo : 1 ≤ i) (hi : i ≤ c.rows.length)
    (jl : 1 ≤ j) (jh : j ≤ (rowAt c.rows i).length) : IsExtRS (ers c.rows i j) := by
  rcases ref_in_range c lo hi jl jh with H | ⟨a,b,d,e⟩
  · rw [ers,H,if_pos rfl]
    exact ⟨0,.inl rfl,0,[],rfl,.inl rfl⟩
  · have ne : ref c.rows i j≠(1,0) := fun h => by rw [h] at d; omega
    rw [ers,if_neg ne]
    exact rs_nonfinal_admissible κ md a b e

end
end LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility

open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
#print axioms rs_append
#print axioms refs_admissibility
#print axioms rs_nonfinal_admissible
#print axioms kappa_selected_domain
#print axioms nu_selected_domain
#print axioms ers_admissible
