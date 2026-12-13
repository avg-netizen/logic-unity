import LogicUnity.Lanes.AstraA8.HistoryFailedPayment
import LogicUnity.Lanes.AstraA8.HistorySparseProfiles

/-! Minimized semantic payment failures retain a
literal external-call stamp from their own stage.
Counting the paid input roles in that source row
therefore bounds the actual reminted obstruction. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {W H D : Pat} {p : ℕ}

def ExternalOrigin (D : Pat) (q : R) : Prop :=
  ∃ r∈D,src r=src q ∧ hd r=hd q ∧ stamp r=stamp q

def OriginRankDebt (Γ : List ℕ) (W : Pat) (p : ℕ) (E : R→Prop) : Prop :=
  ∃ (g : ℕ→ℕ) (K C : Pat) (t : R), hd t∈Γ ∧ hd t<src t ∧ src t∈Γ ∧
    SparseMove Γ p (C++[t]) g ∧ K.length+1=g p ∧ Real (Γ.map g) K ∧
    ReflTransGen (StepR rawStep) (W.take (p-1)++C++[t]) W ∧
    TransGen (StepR rawStep) (W.take (p-1)++C) W ∧ A (W.take (p-1)++C) ∧
    Block Γ p C ∧ Obstruction (Γ.map g) (K++C.map (mapRow g)) (mapRow g t) ∧
    Horizon (Γ.map g) (mapRow g t) ∧ ExternalOrigin (W.drop (p-1)) t ∧ E t

theorem OriginRankDebt.to_rank_payment_debt {E : R→Prop} (d : OriginRankDebt Γ W p E) :
    RankPaymentDebt Γ W p := by
  obtain ⟨g,K,C,t,h,s,m,move,link,ctx,route,strict,rank,paid,bad,hz,_,_⟩ := d
  exact ⟨g,K,C,t,h,s,m,move,link,ctx,route,strict,rank,paid,bad,hz⟩

theorem clear_failed_payment_literal_origin
    (world : Real Γ W) (tape : Tape W) (lo : 3≤p) (top : p≤W.length)
    (earlier : ∀ x∈Γ,x < p) (clear : Clear Γ p (W.drop (p-1)))
    (fail : ¬Block Γ p (W.drop (p-1))) : OriginRankDebt Γ W p (fun _=>True) := by
  let H := W.take (p-1)
  let D := W.drop (p-1)
  have form : H++D=W := List.take_append_drop ..
  have link : H.length+1=p := by unfold H;rw [List.length_take,Nat.min_eq_left (by omega)];omega
  let E := fun s b stamp0=>∃ r∈D,src r=s ∧ hd r=b ∧ stamp r=stamp0
  obtain ⟨g,K,C,t,move,pin,ctx,head,lt,src,_,path,strict,rank,paid,bad,hz,origin⟩ :=
    failed_clear_payment_marked (E:=E) link lo (form.symm ▸ tape.1)
      (form.symm ▸ tape.2) (form.symm ▸ world.base.2) earlier clear
      (fun t mt _=>⟨t,mt,rfl,rfl,rfl⟩) fail
  have path' : ReflTransGen (StepR rawStep) (H++C++[t]) W :=
    Eq.mp (congrArg (ReflTransGen (StepR rawStep) (H++C++[t])) form) path
  have strict' : TransGen (StepR rawStep) (H++C) W :=
    Eq.mp (congrArg (TransGen (StepR rawStep) (H++C)) form) strict
  exact ⟨g,K,C,t,head,lt,src,move,pin,ctx,path',strict',rank,paid,bad,hz,origin,trivial⟩

/-- Below an external saved source, the Clear
condition cannot leave any input unsaved, even if
there are arbitrarily many passive old names above
the last receipt. -/
theorem external_inputs_are_saved {r : R} {i : ℕ}
    (row : RowAt i r) (high : 3≤hd r) (old : src r < p) (paid : src r∈Γ)
    (mr : r∈D) (clear : Clear Γ p D) :
    ∀ x∈inputs r, x∈Γ ∧ x<src r := by
  intro x mx
  obtain ⟨l,h⟩ := inputs_between row mx
  have s : src r=cutLo r := if_neg (by omega)
  have xs : x<src r := s.symm ▸ h
  refine ⟨?_,xs⟩
  rcases clear _ mr _ (List.mem_of_mem_take mx) with small|okay|new|free
  · omega
  · exact okay
  · omega
  exact ((free.1 _ paid).not_gt xs).elim

/-- No other input arity or earlier paid-role set can
be synthesized by a semantic failure at this cut. The
set bound may depend on the literal origin's source. -/
theorem clear_failed_payment_origin_budget {J : ℕ→Finset ℕ}
    (world : Real Γ W) (tape : Tape W) (lo : 3≤p) (top : p≤W.length)
    (earlier : ∀ x∈Γ,x < p) (clear : Clear Γ p (W.drop (p-1)))
    (budget : ∀ r∈W.drop (p-1),hd r∈Γ → hd r<src r → src r∈Γ →
      ∀ x∈inputs r,x∈J (src r))
    (fail : ¬Block Γ p (W.drop (p-1))) :
    OriginRankDebt Γ W p (fun t=>arity t≤(J (src t)).card) := by
  obtain ⟨g,K,C,t,hh,lt,ss,move,pin,ctx,path,before,rank,paid,bad,hz,origin,_⟩ :=
    clear_failed_payment_literal_origin world tape lo top earlier clear fail
  obtain ⟨r,mr,s,h,shape⟩ := origin
  have ht : r∈W := List.mem_of_mem_drop mr
  obtain ⟨i,tag⟩ := row_mem tape.1 ht
  have card : (inputs r).toFinset⊆J (src r) :=
    fun x mx=>budget r mr (h.symm ▸ hh) (h.symm ▸ s.symm ▸ lt) (s.symm ▸ ss) x (List.mem_toFinset.mp mx)
  have nd : (inputs r).Nodup :=
    (tag.increasing.sublist (List.take_sublist _ _)).imp (fun a=>a.ne)
  have c := Finset.card_le_card card
  rw [List.toFinset_card_of_nodup nd,(lengths tag).1,s] at c
  have len := congrArg (fun z : Stamp=>z.1) shape
  have step := congrArg (fun z : Stamp=>z.2.1) shape
  change r.1.length=t.1.length at len
  change r.2=t.2 at step
  have ar : arity r=arity t := by unfold arity; rw [len,step]
  refine ⟨g,K,C,t,hh,lt,ss,move,pin,ctx,path,before,rank,paid,bad,hz,⟨r,mr,s,h,shape⟩,?_⟩
  change arity t≤(J (src t)).card
  rwa [←ar]

#print axioms clear_failed_payment_literal_origin
#print axioms clear_failed_payment_origin_budget
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
