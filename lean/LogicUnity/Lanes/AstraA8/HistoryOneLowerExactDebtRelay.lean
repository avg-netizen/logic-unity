import LogicUnity.Lanes.AstraA8.HistoryStageExternalInputPalette

/-! When the upper-paid target stage regains arity
two, both surviving old roles must be used in order.
Within width six this forces the exact step-two
relay, rather than an arbitrary new moving row. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {P K V : Pat} {q : R} {g : ℕ→ℕ} {a upper p : ℕ}

def ExactUpperRelay (low mid upper : ℕ) (r : R) : Prop :=
  inputs r=[low,mid] ∧ src r=upper ∧
    ((r.1.length=6 ∧ r.2=2) ∨ (r.1.length=8 ∧ r.2=4))

private theorem sorted_two_roles {r : R} {i a b : ℕ} (row : RowAt i r)
    (size : arity r=2) (ab : a < b) (only : ∀ x∈inputs r,x=a ∨ x=b) :
    inputs r=[a,b] := by
  have len : (inputs r).length=2 := (lengths row).1.trans size
  obtain ⟨x,y,shape⟩ := List.length_eq_two.mp len
  have order := row.increasing.sublist (List.take_sublist (arity r) r.1)
  change (inputs r).Pairwise (·<·) at order
  rw [shape] at order
  have lt := (List.pairwise_cons.mp order).1 y (by simp)
  obtain hx|hx := only x (by simp [shape]) <;> obtain hy|hy := only y (by simp [shape])
  all_goals first | omega | rw [shape,hx,hy]

/-- The same marked witness from the exact upper-paid
rank debt, strengthened with both literal input roles.
The eight-wide alternative is retained in the unbounded
form rather than silently assuming the width-six cap. -/
theorem one_live_lower_second_stage_exact_relay
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3) (head : hd q∈Γ)
    (recv : History.receiving q∈Γ) (one : OneLiveLowerSave Γ P q a)
    (support : OnRows (available P q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    (pin : K.length+1=g (P.length+1)) (start : g (P.length+1)≤p) :
    let W := K++V.map (mapRow (g∘act q))
    let Δ := upper::Γ.map g
    Unbounded.Real Δ W → Unbounded.Tape W → (∀ x∈Δ,x < p) →
    Clear Δ p (W.drop (p-1)) →
    Unbounded.OriginRankDebt Δ W p (fun t=>arity t≤2 ∧ (1<arity t → src t=upper)) →
    Unbounded.OriginRankDebt Δ W p
      (fun t=>arity t≤1 ∨ ExactUpperRelay (g a) (g (History.receiving q)) upper t) := by
  intro W Δ u w older clear debt
  obtain ⟨f,L,C,t,h,s,m,ren,link,ctx,path,desc,rank,paid,bad,hz,origin,arity2,hiSrc⟩ := debt
  refine ⟨f,L,C,t,h,s,m,ren,link,ctx,path,desc,rank,paid,bad,hz,origin,?_⟩
  by_cases small : arity t≤1
  · exact .inl small
  right
  have source : src t=upper := hiSrc (by omega)
  have two : arity t=2 := by omega
  have native := Unbounded.tape_of_refl_calls path w
  have tag := rowAt_last native.1
  have tBig := (u.bound h).1
  obtain ⟨r,mr,rs,rh,stampEq⟩ := origin
  obtain ⟨i,rTag⟩ := row_mem w.1 (List.mem_of_mem_drop mr)
  have rBig : 3≤hd r := rh.symm ▸ tBig
  have oldLabel (x : ℕ) (mx : x∈inputs t) : x=g a ∨ x=g (History.receiving q) := by
    have same := Unbounded.same_stamp_same_inputs rTag tag rBig tBig stampEq
    have rInput := same.symm ▸ mx
    have rSrc : src r∈Δ := rs.symm ▸ m
    obtain ⟨px,lt⟩ := Unbounded.external_inputs_are_saved rTag rBig
      (older _ rSrc) rSrc mr clear x rInput
    rw [rs,source] at lt
    have prior : x∈Γ.map g := (List.mem_cons.mp px).resolve_left lt.ne
    have old : x < g (P.length+1) := by
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp prior
      exact move.lt (.inr (.inl mz)) (.inr (.inr (.inl le_rfl))) (by have := (world.bound mz).2;omega)
    have actual : r∈V.map (mapRow (g∘act q)) := by
      change r∈(K++V.map (mapRow (g∘act q))).drop (p-1) at mr
      rw [List.drop_append,List.drop_of_length_le (by omega : K.length≤p-1),List.nil_append] at mr
      exact List.mem_of_mem_drop mr
    exact one_live_lower_mapped_old_alphabet world row width step head one support move
      actual (List.mem_of_mem_take rInput) (rBig.trans (inputs_between rTag rInput).1) old
  have order : g a < g (History.receiving q) := by
    apply move.lt (.inr (.inl one.1)) (.inr (.inl recv))
    apply one.2.1.trans
    unfold hd History.receiving
    rw [head_getD,List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
    exact (List.pairwise_iff_getElem.mp row.increasing) 0 3 (by omega) (by omega) (by decide)
  refine ⟨sorted_two_roles tag two order oldLabel,source,?_⟩
  have nice : Nice t := native.2 t (by simp) (by
    have before := src_lt tag
    rw [source] at before
    have := (u.bound m).1
    rw [source] at this
    omega)
  have even : t.1.length%2=0 := by
    rcases nice with ⟨i,j,e⟩|⟨a,i,j,_,e⟩|h
    · rw [e] at tBig
      contradiction
    · rw [e] at tBig
      contradiction
    have long : 3<t.1.length := by unfold arity at two;omega
    have n : t.1.length%2≠1 := by simpa [suitable,long] using h.2
    omega
  have legal := tag.step
  unfold StepAllowed arity at *
  omega

theorem one_lower_second_stage_exact_relay
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (recv : History.receiving q∈Γ) (one : OneLowerSave Γ a (hd q))
    (support : OnRows (available P q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    (pin : K.length+1=g (P.length+1)) (start : g (P.length+1)≤p) :
    let W := K++V.map (mapRow (g∘act q))
    let Δ := upper::Γ.map g
    Unbounded.Real Δ W → Unbounded.Tape W → (∀ x∈Δ,x < p) →
    Clear Δ p (W.drop (p-1)) →
    Unbounded.OriginRankDebt Δ W p (fun t=>arity t≤2 ∧ (1<arity t → src t=upper)) →
    Unbounded.OriginRankDebt Δ W p
      (fun t=>arity t≤1 ∨ ExactUpperRelay (g a) (g (History.receiving q)) upper t) :=
  one_live_lower_second_stage_exact_relay world row width step head recv
    (one.to_live world head cut (head_strict_of_step_three row width step)) support move pin start

#print axioms one_live_lower_second_stage_exact_relay
#print axioms one_lower_second_stage_exact_relay
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
