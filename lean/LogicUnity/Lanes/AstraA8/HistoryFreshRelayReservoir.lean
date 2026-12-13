import LogicUnity.Lanes.AstraA8.HistoryFreshRelayNativeRight

/-! Some actual arbitrary receiving worlds have
unboundedly many moving six-wide rows while their
saved family stays fixed. Construct them using a
uniform one-input rank certificate, not finite tests. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {K : Pat} {r : R} {i : ℕ}

private theorem min_head_step_three_old_refs
    (u : Unbounded.Real Γ K) (v : Valid K) (next : Valid (K++[r]))
    (width : r.1.length=6) (step : r.2=3)
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (minimum : ∀ y∈Γ,hd r≤y)
    (fit : Fits r (spanRows K r)) :
    (∀ t∈spanRows K r,∀ x∈t.1,x<cutLo r → x≤2 ∨ x=hd r) ∧
      Simple (cutLo r-1) (spanRows K r) := by
  have row := rowAt_last next
  have ar : arity r=1 := by unfold arity;omega
  have before := (named row (j:=0) (by omega : 0<arity r)).2.1
  rw [←head_getD] at before
  have base (t : R) (mt : t∈spanRows K r) (x : ℕ) (mx : x∈t.1)
      (old : x<cutLo r) : x≤2 ∨ x=hd r := by
    have bound := (step_three_old_read row width step old (fit.dom _ mt _ mx)).1
    rcases bound.eq_or_lt with eq|lt
    · exact .inr eq
    exact (u.exposed cut head before (List.mem_of_mem_take mt) mx lt).imp_right
      (fun m=>(lt.not_ge (minimum _ m)).elim)
  refine ⟨base,?_⟩
  intro t mt low
  obtain ⟨_,tag⟩ := row_mem v (sub_span mt)
  have ht := hd_le tag (src_mem tag)
  have this := base t mt (src t) (src_mem tag) (by omega)
  rcases this with sm|eq
  · exact .inl (by omega)
  by_cases h : hd t<3
  · exact .inl h
  have bb := base t mt (hd t) (head_mem tag) (by omega)
  exact .inr ((bb.resolve_left (by omega)).trans eq.symm)

/-- Minimum-head, one-input width-six calls are
uniformly ranked once their one target is already
paid. Their donor may have unboundedly many moving
rows, but every external high source is stationary. -/
theorem min_head_step_three_paid_rank
    (u : Unbounded.Real Γ K) (tape : Unbounded.Tape K) (next : Valid (K++[r]))
    (high : 3≤hd r) (width : r.1.length=6) (step : r.2=3)
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (recv : History.receiving r∈Γ)
    (minimum : ∀ y∈Γ,hd r≤y) (fit : Fits r (spanRows K r)) :
    Ranked (K++[r]) := by
  have all := min_head_step_three_old_refs u tape.1 next width step head cut minimum fit
  have row := rowAt_last next
  apply (Unbounded.wide u tape next high fit all.2 ?_).1
  intro t mt x mx hi old
  have e := (all.1 t mt x mx old).resolve_left (by omega)
  have img := (step_three_old_read row width step old (fit.dom _ mt _ mx)).2
  rwa [img,replaceHead,if_pos e]

/-- A reusable Block, not just a closed rank result.
It works in every compatible sparse receiving
archive with the same named paid family. -/
theorem min_head_step_three_paid_block
    (native : RowAt i r) (high : 3≤hd r) (width : r.1.length=6) (step : r.2=3)
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (recv : History.receiving r∈Γ)
    (minimum : ∀ y∈Γ,hd r≤y) (clear : Clear Γ i [r]) :
    Block Unbounded.Tape Γ i [r] := by
  refine ⟨clear,?_⟩
  intro B sub g move K pin u s
  by_cases nil : B=[]
  · rw [nil,List.map_nil,List.append_nil]
    exact u.base.2
  have eq := sub.eq_of_length_le (List.length_pos_of_ne_nil nil)
  subst B
  rw [List.map_singleton] at s ⊢
  have pre : K<+:K++[mapRow g r] := List.prefix_append ..
  have baseK := List.prefix_of_prefix_length_le s.1.starts pre u.base.1
  have w : Unbounded.Tape K := Unbounded.policy.pre s pre baseK
  by_contra no
  let t := mapRow g r
  have f : Unbounded.Failure K t := ⟨w.1,s,u.base.2,no⟩
  have rn := move.ren
  have h : hd t=g (hd r) := rn.head r
  have c : cutLo t=g (cutLo r) := Five.map_cut native g
  have a : History.receiving t=g (History.receiving r) := by
    change (r.1.map g).getD 3 0=g (r.1.getD 3 0)
    exact rn.get _ _
  have hh : 3≤hd t := h ▸ rn.big (.inr (.inl head)) high
  have fit := bad_fit f.tape.1 f.pre f.start f.fail hh
  have sw : t.1.length=6 := by simpa only [t,mapRow,List.length_map] using width
  have least : ∀ x∈Γ.map g,hd t≤x := by
    intro x mx
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
    rw [h]
    rcases (minimum y my).eq_or_lt with e|e
    · rw [e]
    exact (move.lt (.inr (.inl head)) (.inr (.inl my)) e).le
  have rank := min_head_step_three_paid_rank u w f.tape.1 hh sw step
    (h ▸ List.mem_map_of_mem head) (c ▸ List.mem_map_of_mem cut)
    (a ▸ List.mem_map_of_mem recv) least fit
  exact f.fail ((ranked_iff_acc f.tape.1).mp rank)

#print axioms min_head_step_three_paid_rank
#print axioms min_head_step_three_paid_block

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
