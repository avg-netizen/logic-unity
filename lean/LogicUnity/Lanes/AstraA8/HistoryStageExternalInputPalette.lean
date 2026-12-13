import LogicUnity.Lanes.AstraA8.HistoryOneLowerBudgetedStages

/-! Arbitrary-width generated semantic tests keep an
exact input list from a literal stage row. Its old
portion comes only from lower carried receipts or
named caller targets. New receipts can contribute
only when they are strictly before the debt source. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {W : Pat} {p : ℕ} {r t : R}

theorem inputs_from_stamp {i : ℕ} (row : RowAt i r) (high : 3≤hd r) :
    inputs r=((stamp r).2.2).take (arity r) := by
  let pick := fun x=>decide (x≤src r)
  have all : ∀ x∈inputs r,pick x=true := by
    intro x mx
    have e : src r=cutLo r := if_neg (by omega)
    exact decide_eq_true_eq.mpr (e ▸ (inputs_between row mx).2.le)
  have filt : (inputs r).filter pick=inputs r := List.filter_eq_self.mpr all
  have pre : inputs r<+:r.1.filter pick := by
    refine ⟨(r.1.drop (arity r)).filter pick,?_⟩
    symm
    calc
      r.1.filter pick=((inputs r)++r.1.drop (arity r)).filter pick :=
        congrArg (List.filter pick) (List.take_append_drop ..).symm
      _=inputs r++(r.1.drop (arity r)).filter pick := by rw [List.filter_append,filt]
  have length := (lengths row).1
  change inputs r=(r.1.filter pick).take (arity r)
  simpa only [length] using (List.prefix_iff_eq_take.mp pre)

theorem same_stamp_same_inputs {i j : ℕ} (rr : RowAt i r) (tr : RowAt j t)
    (hr : 3≤hd r) (ht : 3≤hd t) (stampEq : stamp r=stamp t) :
    inputs r=inputs t := by
  have len : r.1.length=t.1.length := congrArg Prod.fst stampEq
  have step : r.2=t.2 := congrArg (fun z : Stamp=>z.2.1) stampEq
  have ar : arity r=arity t := by unfold arity;rw [len,step]
  rw [inputs_from_stamp rr hr,inputs_from_stamp tr ht,stampEq,ar]

theorem tape_of_refl_calls {U W : Pat} (path : ReflTransGen (StepR rawStep) U W)
    (w : Tape W) : Tape U := by
  induction path with
  | refl => exact w
  | tail _ edge ih => exact ih (closed.step w edge)

theorem clear_failed_payment_input_palette {J : ℕ→Finset ℕ}
    (world : Real Γ W) (tape : Tape W) (lo : 3≤p) (top : p≤W.length)
    (earlier : ∀ x∈Γ,x < p) (clear : Clear Γ p (W.drop (p-1)))
    (budget : ∀ r∈W.drop (p-1),hd r∈Γ → hd r<src r → src r∈Γ →
      ∀ x∈inputs r,x∈J (src r))
    (fail : ¬Block Γ p (W.drop (p-1))) :
    OriginRankDebt Γ W p (fun t=>∀ x∈inputs t,x∈J (src t)) := by
  obtain ⟨g,K,C,t,hh,lt,ss,move,pin,ctx,path,before,rank,paid,bad,hz,origin,_⟩ :=
    clear_failed_payment_literal_origin world tape lo top earlier clear fail
  obtain ⟨r,mr,s,h,shape⟩ := origin
  obtain ⟨i,tag⟩ := row_mem tape.1 (List.mem_of_mem_drop mr)
  have native := rowAt_last (tape_of_refl_calls path tape).1
  have ht := (world.bound hh).1
  have hr : 3≤hd r := by rwa [h]
  have eq := same_stamp_same_inputs tag native hr ht shape
  refine ⟨g,K,C,t,hh,lt,ss,move,pin,ctx,path,before,rank,paid,bad,hz,⟨r,mr,s,h,shape⟩,?_⟩
  intro x mx
  rw [←eq] at mx
  exact s ▸ budget r mr (by rwa [h]) (by rwa [h,s]) (by rwa [s]) x mx

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Extra : List ℕ} {P K V : Pat} {q : R} {g : ℕ→ℕ} {p : ℕ}

def oldCallerPalette (Γ : List ℕ) (q : R) (g : ℕ→ℕ) : Finset ℕ :=
  ((Γ.toFinset.filter (· < hd q)).image g) ∪ ((targets q).toFinset.image g)

def olderInputPalette (Γ : List ℕ) (q : R) (g : ℕ→ℕ) (b source : ℕ) : Finset ℕ :=
  (oldCallerPalette Γ q g).filter (fun x=>x < b ∧ x < source)

def newerInputPalette (Extra : List ℕ) (b source : ℕ) : Finset ℕ :=
  Extra.toFinset.filter (fun x=>b≤x ∧ x < source)

def generatedInputPalette (Γ Extra : List ℕ) (q : R) (g : ℕ→ℕ) (b source : ℕ) : Finset ℕ :=
  olderInputPalette Γ q g b source ∪ newerInputPalette Extra b source

theorem generatedInputPalette_card (Γ Extra : List ℕ) (q : R) (g : ℕ→ℕ) (b source : ℕ) :
    (generatedInputPalette Γ Extra q g b source).card=
      (olderInputPalette Γ q g b source).card+(newerInputPalette Extra b source).card := by
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro x xold xnew
  have old := (Finset.mem_filter.mp xold).2.1
  have new := (Finset.mem_filter.mp xnew).2.1
  omega

/-- An old paid mapped name belongs to the fixed
earlier receipts or to the explicit target alphabet.
This needs only ordering on used names, not an
ambient injection of the original address set. -/
theorem mapped_paid_old_name_palette
    (row : RowAt (P.length+1) q) (support : OnRows (Dom q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    {r : R} (mr : r∈V.map (mapRow (g∘act q))) {x : ℕ} (mx : x∈r.1)
    (paid : x∈Γ.map g) (old : x < g (P.length+1)) :
    x∈oldCallerPalette Γ q g := by
  obtain ⟨r,mr0,rfl⟩ := List.mem_map.mp mr
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
  have d := support r mr0 y my
  change g (act q y) < g (P.length+1) at old
  have below : y < cutLo q := by
    by_contra! aff
    have bound : P.length+1≤act q y := by
      have := cuts row
      rw [act,if_neg (by omega),row.own]
      omega
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le bound
    rw [e,move.tail] at old
    omega
  obtain ⟨v,hit⟩ := d below
  have fact0 := ((dispatch row).mp hit).1.2
  rcases fact0 with fixed|inside|late
  · have eq := Loose.fix row fixed
    obtain ⟨z,mz,same⟩ := List.mem_map.mp paid
    have used : Names Γ (P.length+1) (V.map (mapRow (act q))) (act q y) :=
      .inr (.inr (.inr ⟨_,List.mem_map_of_mem mr0,List.mem_map_of_mem my⟩))
    have known : Names Γ (P.length+1) (V.map (mapRow (act q))) z := .inr (.inl mz)
    have ident : z=y := by
      change g z=g (act q y) at same
      rw [eq] at same used
      rcases lt_trichotomy z y with lo|eq|hi
      · exact ((move.lt known used lo).ne same).elim
      · exact eq
      exact ((move.lt used known hi).ne' same).elim
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨y,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (ident ▸ mz),fixed⟩,congrArg g eq.symm⟩)
  · obtain ⟨j,jr,e⟩ := List.getElem_of_mem inside
    have jA : j<arity q := by rwa [(lengths row).1] at jr
    have endHi : j<(targets q).length := by rwa [(lengths row).2.1]
    have inputEq : q.1.getD j 0=y := by
      unfold inputs at e
      rw [List.getElem_take] at e
      rwa [List.getD_eq_getElem _ _ (by unfold arity at jA;omega)]
    have namedEq := (named row jA).2.2.2.2.2.2
    rw [inputEq,hit,Option.some.injEq] at namedEq
    have value : (targets q)[j]=act q y := by
      change ((q.1.drop q.2).take (arity q))[j]=act q y
      rw [List.getElem_take,List.getElem_drop,act_eq row hit,namedEq,
        List.getD_eq_getElem _ _ (by unfold arity at jA;omega)]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨_,List.mem_toFinset.mpr (List.getElem_mem endHi),congrArg g value⟩)
  exact (below.not_ge late).elim

/-- The whole input list of the actual native
obstruction, not just its cardinality, is budgeted
at every outer width and with any number of stages. -/
theorem generated_stage_external_input_palette
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (support : OnRows (Dom q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    (pin : K.length+1=g (P.length+1)) (start : g (P.length+1)≤p)
    (extras : ∀ x∈Extra,g (P.length+1)≤x) :
    let W := K++V.map (mapRow (g∘act q))
    let Δ := Extra++Γ.map g
    Unbounded.Real Δ W → Unbounded.Tape W → p≤W.length → (∀ x∈Δ,x < p) →
    Clear Δ p (W.drop (p-1)) → ¬Block Unbounded.Tape Δ p (W.drop (p-1)) →
    Unbounded.OriginRankDebt Δ W p (fun t=>∀ x∈inputs t,x∈generatedInputPalette Γ Extra q g (g (P.length+1)) (src t)) := by
  intro W Δ real tape top older clear fail
  have lo : 3≤p := by
    have := move.nonshrinking
    have := world.base.1
    omega
  apply Unbounded.clear_failed_payment_input_palette real tape lo top older clear _ fail
  intro r mr hdPaid _ srcPaid x mx
  obtain ⟨i,tag⟩ := row_mem tape.1 (List.mem_of_mem_drop mr)
  obtain ⟨paid,before⟩ := Unbounded.external_inputs_are_saved tag (real.bound hdPaid).1
    (older _ srcPaid) srcPaid mr clear x mx
  rcases List.mem_append.mp paid with new|old
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr new,extras _ new,before⟩)
  have oldCut : x < g (P.length+1) := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp old
    exact move.lt (.inr (.inl mz)) (.inr (.inr (.inl le_rfl))) (by have := (world.bound mz).2;omega)
  have inTile : r∈V.map (mapRow (g∘act q)) := by
    change r∈(K++V.map (mapRow (g∘act q))).drop (p-1) at mr
    rw [List.drop_append,List.drop_of_length_le (by omega : K.length≤p-1),List.nil_append] at mr
    exact List.mem_of_mem_drop mr
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨mapped_paid_old_name_palette row support move inTile (List.mem_of_mem_take mx) old oldCut,oldCut,before⟩)

theorem generated_stage_external_input_count
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (support : OnRows (Dom q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    (pin : K.length+1=g (P.length+1)) (start : g (P.length+1)≤p)
    (extras : ∀ x∈Extra,g (P.length+1)≤x) :
    let W := K++V.map (mapRow (g∘act q))
    let Δ := Extra++Γ.map g
    let b := g (P.length+1)
    Unbounded.Real Δ W → Unbounded.Tape W → p≤W.length → (∀ x∈Δ,x < p) →
    Clear Δ p (W.drop (p-1)) → ¬Block Unbounded.Tape Δ p (W.drop (p-1)) →
    Unbounded.OriginRankDebt Δ W p (fun t=>
      arity t≤(olderInputPalette Γ q g b (src t)).card+(newerInputPalette Extra b (src t)).card ∧
      (src t < b → arity t≤(olderInputPalette Γ q g b (src t)).card)) := by
  intro W Δ b u w top older clear fail
  obtain ⟨f,L,C,t,h,s,m,shift,link,ctx,path,desc,rank,saved,bad,hz,origin,palette⟩ :=
    generated_stage_external_input_palette world row support move pin start extras
      u w top older clear fail
  have sub : (inputs t).toFinset⊆generatedInputPalette Γ Extra q g b (src t) :=
    fun x mx=>palette _ (List.mem_toFinset.mp mx)
  have native := rowAt_last (Unbounded.tape_of_refl_calls path w).1
  have nd : (inputs t).Nodup :=
    (native.increasing.sublist (List.take_sublist _ _)).imp (fun v=>v.ne)
  have card := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd,(lengths native).1,generatedInputPalette_card] at card
  refine ⟨f,L,C,t,h,s,m,shift,link,ctx,path,desc,rank,saved,bad,hz,origin,card,?_⟩
  intro old
  have emp : newerInputPalette Extra b (src t)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x mx
    obtain ⟨_,above,before⟩ := Finset.mem_filter.mp mx
    omega
  change arity t≤(olderInputPalette Γ q g b (src t)).card
  simpa only [emp,Finset.card_empty,add_zero] using card

#print axioms Unbounded.clear_failed_payment_input_palette
#print axioms generated_stage_external_input_palette
#print axioms generated_stage_external_input_count
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
