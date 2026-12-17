import LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators

namespace LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation (evalArgument indexValue tailValue value)
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth (Stack)
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu)
noncomputable section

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



def CountableGrid (r : Grid) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ r.length → 1 ≤ j → j ≤ (rowAt r i).length → nth r i j < ω₁

private theorem row_positive (c : IndexChain) {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ c.rows.length) :
    1 ≤ (rowAt c.rows i).length := by
  apply Nat.one_le_iff_ne_zero.2
  intro e
  exact c.nonemptyRow _ (rowAt_mem lo hi) (List.length_eq_zero_iff.1 e)

theorem head_ref_shape (c : IndexChain) {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ c.rows.length) :
    ref c.rows i 1=(1,0) ∨
      ∃ k, 1 ≤ k ∧ k < i ∧ 1 < (rowAt c.rows k).length ∧
        ref c.rows i 1=(k,(rowAt c.rows k).length-1) ∧
        ∀ j, k < j → j < i → (rowAt c.rows j).length ≤ 1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => exact .inl rfl
    | succ k =>
      have kp : 1 ≤ (rowAt c.rows (k+1)).length := row_positive c (by omega) (by omega)
      rcases kp.eq_or_lt with width | width
      · have E := ref_skips_singleton c.rows width.symm
        rw [E]
        rcases ih (by omega) (by omega) with e | ⟨s,sl,si,w,rs,carry⟩
        · exact .inl e
        · refine .inr ⟨s,sl,by omega,w,rs,?_⟩
          intro j sj ji
          by_cases h : j=k+1
          · simp [h,width.symm]
          · exact carry j sj (by omega)
      · refine .inr ⟨k+1,by omega,by omega,width,?_,?_⟩
        · rw [ref,if_pos le_rfl]
          cases k with
          | zero => rfl
          | succ k => rw [ref,if_neg width.not_ge]
        · intro j lo hi
          omega

private theorem singleton_unit_one_le {r : Grid} (nu : NuRegularRows r) {i : ℕ} (hi : i ≤ r.length) :
    1 ≤ (unit r i).value := by
  by_cases h : (candidates r i).Nonempty
  · obtain ⟨b,⟨row,hr,bi,bj,_⟩,_,_,hv⟩ := unit_max h
    have er : rowAt r (b.1+1)=row := by simp [rowAt,hr]
    rw [hv]
    exact (one_lt_of_eps (edge_at nu (by omega) (by omega) (by omega) (by rw [er]; exact bj)).1).le
  · rw [unit_virtual h]
    unfold fallback
    split <;> exact le_self_add

private theorem raw_propagation {r : Grid} (nu : NuRegularRows r) (κ : KappaRegularRows r)
    {k i : ℕ} (lo : 1 ≤ k) (ki : k < i) (hi : i ≤ r.length)
    (one : ∀ j, k < j → j < i → (rowAt r j).length ≤ 1) :
    nth r i 1 ≤ nth r (k+1) 1 := by
  have aux : ∀ j, k+1 ≤ j → j ≤ i → nth r j 1 ≤ nth r (k+1) 1 := by
    intro j h
    induction j,h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro ji
      have bd := critical_singleton_bound (one j (by omega) (by omega))
        (singleton_unit_one_le nu (by omega : j ≤ r.length))
        (κ.2 j (by omega) (by omega)).1
      exact bd.trans ((end_le _).trans (ih (by omega)))
  exact aux i (by omega) le_rfl

def ValidKappa (r : List O) (x : O) : Prop :=
  (r=[] ∧ x < ω₁) ∨
  ∃ S : Scope r, r≠[] ∧
    ((x ≤ S.stack.cap ∧ x < infOp S.stack.base) ∨ (x=infOp S.stack.base ∧ S.stack=.unit))

def ValidNu (r : List O) (x : O) : Prop :=
  ∃ S : Scope r, r≠[] ∧ x ≤ S.stack.μ

theorem valid_head {c : IndexChain} (κ : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    (ct : CountableGrid c.rows) {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ c.rows.length)
    {x : O} (lx : x ≤ nth c.rows i 1) : ValidKappa (ers c.rows i 1) x := by
  let r := c.rows
  rcases head_ref_shape c lo hi with e | ⟨k,kl,ki,w,rf,one⟩
  · rw [ers,e,if_pos rfl]
    exact .inl ⟨rfl,lx.trans_lt (ct i 1 lo hi le_rfl (row_positive c lo hi))⟩
  · let j := (rowAt c.rows k).length-1
    have jl : 1 ≤ j := by dsimp [j]; omega
    have jh : j < (rowAt c.rows k).length := by dsimp [j]; omega
    have nz : (k,j)≠((1,0):Pos) := by
      intro e
      have z := congrArg Prod.snd e
      simp at z
      omega
    have kr := ki.le.trans hi
    have aE := (edge_at κ.1 kl kr jl jh).1
    have lim := md k j kl kr jl jh
    have em : (maxBase r k).value=endpoint r k j := by
      unfold maxBase
      change (baseAt r k (rowAt r k).length).value=_
      rw [base_previous_column _ _ _ w]
    have c1 := next_row_global_cap κ.2.2 kl (ki.trans_le hi) w (em.symm ▸ aE) (em.symm ▸ lim)
    rw [em] at c1
    have cap := (raw_propagation κ.1 κ.2.2 kl ki hi one).trans c1
    obtain ⟨l,L,A⟩ := (refs_admissibility c κ md k kl kr).2 j jl jh
    obtain ⟨S,B,C⟩ := Scope.ofAnchor L A ((end_le _).trans_lt (ct k j kl kr jl jh.le))
    have e1 : nth r i 1 ≤ S.stack.cap := by
      rw [C,ceiling,if_neg (one_lt_of_eps aE).ne']
      exact cap
    have nR : rs r k j≠[] := by rw [rs_append kl jl jh.le]; simp
    rw [ers,rf,if_neg nz]
    refine .inr ⟨S,nR,?_⟩
    by_cases rt : S.stack=.unit
    · have l : x ≤ infOp S.stack.base := lx.trans (e1.trans_eq (by rw [rt]; rfl))
      rcases l.eq_or_lt with e|e
      · exact .inr ⟨e,rt⟩
      · exact .inl ⟨lx.trans e1,e⟩
    · exact .inl ⟨lx.trans e1,(lx.trans e1).trans_lt (S.stack.cap_lt S.legal rt)⟩

theorem valid_tail_nu {c : IndexChain} (κ : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    (ct : CountableGrid c.rows) {i j : ℕ} (lo : 1 ≤ i) (hi : i ≤ c.rows.length)
    (jl : 1 ≤ j) (jh : j < (rowAt c.rows i).length) {x : O} (lx : x ≤ nth c.rows i (j+1)) :
    ValidNu (ers c.rows i (j+1)) x := by
  let r := c.rows
  have e : rs r i j≠[] := by rw [rs_append lo jl jh.le]; simp
  obtain ⟨l,L,A⟩ := (refs_admissibility c κ md i lo hi).2 j jl jh
  obtain ⟨S,B,C⟩ := Scope.ofAnchor L A ((end_le _).trans_lt (ct i j lo hi jl jh.le))
  rw [ers_row_entry r lo jl]
  refine ⟨S,e,?_⟩
  rw [stack_mu S.legal (S.refs.symm ▸ e),B]
  exact lx.trans (edge_at κ.1 lo hi jl jh).2

theorem kappa_argument_receipt {r : List O} {x : O} (H : ValidKappa r x) :
    (∃ h : x < ω₁, r=[] ∧ (countableOps.kappa r x)=(countableGlobal x h).1) ∨
    (∃ S : Scope r, r≠[] ∧
      ((∃ s : LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth.State S.block,
          s.stack=S.stack ∧ s.x=x ∧ countableOps.kappa r x=(countableLocal s).1) ∨
        (x=infOp S.stack.base ∧ S.stack=.unit ∧ countableOps.kappa r x=x))) := by
  rcases H with ⟨rfl,h⟩ | ⟨S,n,h⟩
  · exact .inl ⟨h,rfl,congrArg Prod.fst (countablePair_global x h)⟩
  · refine .inr ⟨S,n,?_⟩
    change _ ∨ (_ ∧ _ ∧ (countablePair r x).1=x)
    have R := countablePair_local n S x
    rcases h with ⟨c,z⟩ | ⟨eq,rt⟩
    · let s : LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth.State S.block :=
        ⟨S.stack,x,S.legal,c,z⟩
      exact .inl ⟨s,rfl,rfl,congrArg Prod.fst (R.trans (scopePair_interior S s rfl))⟩
    · refine .inr ⟨eq,rt,?_⟩
      rw [R,eq,scopePair_closed S rt]

theorem nu_argument_receipt {r : List O} {x : O} (H : ValidNu r x) :
    ∃ S : Scope r, r≠[] ∧ x ≤ S.stack.μ ∧
      countableOps.nu r x=fullNu r S.stack.base (fun y => (scopePair S y).1) (fun y => (scopePair S y).2) x := by
  obtain ⟨S,ne,bd⟩ := H
  exact ⟨S,ne,bd,countableNu_local ne S bd⟩

theorem all_operands {c : IndexChain} (κ : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    (ct : CountableGrid c.rows) {i j : ℕ} (lo : 1 ≤ i) (hi : i ≤ c.rows.length)
    (jl : 1 ≤ j) (jh : j ≤ (rowAt c.rows i).length) :
    if j=1 then
      ValidKappa (ers c.rows i j) (nth c.rows i j) ∧ ValidKappa (ers c.rows i j) (endpoint c.rows i j)
    else ValidNu (ers c.rows i j) (nth c.rows i j) ∧ ValidNu (ers c.rows i j) (endpoint c.rows i j) := by
  split
  · rename_i e
    subst j
    exact ⟨valid_head κ md ct lo hi le_rfl,valid_head κ md ct lo hi (end_le _)⟩
  · rename_i e
    have e' : j-1+1=j := by omega
    have jl' : 1 ≤ j-1 := by omega
    have jh' : j-1 < (rowAt c.rows i).length := by omega
    rw [← e']
    exact ⟨valid_tail_nu κ md ct lo hi jl' jh' le_rfl,valid_tail_nu κ md ct lo hi jl' jh' (end_le _)⟩

end
end LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
#print axioms head_ref_shape
#print axioms valid_head
#print axioms valid_tail_nu
#print axioms kappa_argument_receipt
#print axioms nu_argument_receipt
#print axioms all_operands
