import LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap

namespace LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
noncomputable section

def MuDefinedOnRows (r : Grid) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ r.length → 1 ≤ j → j < (rowAt r i).length →
    ¬ IsLimitUpsilonRoot (endpoint r i j)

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
  convert nb using 2 <;> omega

private theorem grow_at {r : Grid} (nu : NuRegularRows r) {i j : ℕ}
    (lo : 1 ≤ i) (hi : i ≤ r.length) (hj : 1 ≤ j) (hlt : j+1 < (rowAt r i).length) :
    endpoint r i j < endpoint r i (j+1) := by
  have h := (List.pairwise_iff_getElem.1 (nu _ (rowAt_mem lo hi)).1) (j-1) (j+1-1)
    (by rw [List.length_dropLast]; omega) (by rw [List.length_dropLast]; omega) (by omega)
  rw [List.getElem_dropLast,List.getElem_dropLast] at h
  rw [endpoint,endpoint,get_of_rowAt lo hj (by omega),get_of_rowAt lo (by omega) (by omega)]
  exact h

private theorem named_eps {r : Grid} (nu : NuRegularRows r) {i : ℕ} (hi : i ≤ r.length)
    (h : (candidates r i).Nonempty) : IsEps (unit r i).value := by
  obtain ⟨b,⟨row,hr,bi,bj,_⟩,_,_,hv⟩ := unit_max h
  have er : rowAt r (b.1+1)=row := by simp [rowAt,hr]
  rw [hv]
  exact (edge_at nu (by omega) (by omega) (by omega) (by rw [er]; exact bj)).1

private theorem unit_pos {r : Grid} (nu : NuRegularRows r) {i : ℕ} (hi : i ≤ r.length) :
    1 ≤ (unit r i).value := by
  by_cases h : (candidates r i).Nonempty
  · exact (one_lt_of_eps (named_eps nu hi h)).le
  · rw [unit_virtual h]
    unfold fallback
    split <;> exact le_self_add

theorem singleton_endpoint_nonincrease {r : Grid} (nu : NuRegularRows r) (κ : KappaRegularRows r)
    {i : ℕ} (lo : 1 ≤ i) (hi : i < r.length) (w : (rowAt r i).length ≤ 1) :
    endpoint r (i+1) 1 ≤ endpoint r i 1 :=
  (end_le _).trans (critical_singleton_bound w (unit_pos nu hi.le) (κ.2 i lo hi).1)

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

theorem named_unit_cap {c : IndexChain} (R : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    {i : ℕ} (hi : i ≤ c.rows.length) (named : (candidates c.rows i).Nonempty) :
    endpoint c.rows i 1 ≤ globalLambda (unit c.rows i).value := by
  let r := c.rows
  obtain ⟨b,⟨row,hr,bi,bj,be⟩,maximal,_,hv⟩ := unit_max named
  let u := b.1+1
  let j := b.2+1
  have ui : u < i := bi
  have ul : 1 ≤ u := by dsimp [u]; omega
  have jl : 1 ≤ j := by dsimp [j]; omega
  have urow : rowAt r u=row := by simp [rowAt,r,u,hr]
  have J : j < (rowAt r u).length := by rw [urow]; exact bj
  have cap : ∀ k col, u < k → k < i → 1 ≤ col → col < (rowAt r k).length →
      endpoint r i 1 < endpoint r k col := by
    intro k col uk ki cp cw
    apply lt_of_not_ge
    intro cE
    have E : Eligible r i (k-1,col-1) := by
      refine ⟨rowAt r k,?_,?_,?_,?_⟩
      · have q : k-1 < r.length := by dsimp [r]; omega
        simp [rowAt,List.getElem?_eq_getElem q]
      · change k-1+1 < i; omega
      · change col-1+1 < (rowAt r k).length; omega
      · change endpoint r (k-1+1) (col-1+1) ≤ endpoint r i 1
        convert cE using 2 <;> omega
    have M := Prod.Lex.toLex_le_toLex.1 (maximal _ E)
    change k-1 < b.1 ∨ k-1=b.1 ∧ col-1 ≤ b.2 at M
    dsimp [u] at uk
    omega
  have uhi : u < r.length := ui.trans_le hi
  have aE := (edge_at R.1 ul uhi.le jl J).1
  have AN := md u j ul uhi.le jl J
  rw [hv]
  by_cases mid : j+1 < (rowAt r u).length
  · have Jp : j+1 < row.length := urow ▸ mid
    have E : endpoint r i 1 < endpoint r u (j+1) := by
      apply lt_of_not_ge
      intro h
      have Q : Eligible r i (b.1,b.2+1) := ⟨row,hr,bi,Jp,h⟩
      have M := Prod.Lex.toLex_le_toLex.1 (maximal _ Q)
      change b.1 < b.1 ∨ b.1=b.1 ∧ b.2+1 ≤ b.2 at M
      omega
    have nE := (edge_at R.1 ul uhi.le (by omega) mid).1
    have eq := grow_at R.1 ul uhi.le jl mid
    have M := (end_le _).trans (edge_at R.1 ul uhi.le jl J).2
    exact E.le.trans (epsilon_below_globalLambda aE nE eq M AN)
  · have eq : (maxBase r u).value=endpoint r u j := by
      unfold maxBase
      change (baseAt r u (rowAt r u).length).value=_
      have w : 1 < (rowAt r u).length := by omega
      rw [base_previous_column r u _ w]
      change endpoint r u ((rowAt r u).length-1)=_
      congr 1
      omega
    have wd : 1 < (rowAt r u).length := by omega
    have N := next_row_global_cap R.2.2 ul uhi wd
      (eq.symm ▸ aE) (eq.symm ▸ AN)
    rw [eq] at N
    have NN : endpoint r (u+1) 1 ≤ globalLambda (endpoint r u j) := (end_le _).trans N
    by_cases wide : ∃ k, u+1 ≤ k ∧ k < i ∧ 1 < (rowAt r k).length
    · let k := Nat.find wide
      have ⟨ks,ki,kw⟩ := Nat.find_spec wide
      have w : ∀ n, u+1 ≤ n → n < k → (rowAt r n).length ≤ 1 := by
        intro n ns nk
        by_contra! l
        exact nk.not_ge (Nat.find_min' wide ⟨ns,nk.trans ki,l⟩)
      exact (cap k 1 (by omega) ki le_rfl kw).le.trans
        ((singleton_run R.1 R.2.2 (by omega) ks (ki.le.trans hi) w).trans NN)
    · have w : ∀ n, u+1 ≤ n → n < i → (rowAt r n).length ≤ 1 := by
        intro n ns ni
        exact le_of_not_gt fun z => wide ⟨n,ns,ni,z⟩
      exact (singleton_run R.1 R.2.2 (by omega) (by omega) hi w).trans NN

end
end LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
#print axioms singleton_endpoint_nonincrease
#print axioms named_unit_cap
