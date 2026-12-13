import LogicUnity.Lanes.AstraA8.HistoryUnboundedSimpleClearReceiver

/-! Localize a bad paid one-lower relay to an actual
receiver block failure in the generated part of a
sparse tested world. This is a semantic Block
obligation, not failure of a chosen sufficient guard. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {P K V : Pat} {q t : R} {g : ℕ→ℕ} {a : ℕ}

def GeneratedReceiverDebt (Γ : List ℕ) (K : Pat) (r : R) : Prop :=
  (cutHi r∈Γ ∧ ¬Block Unbounded.Tape Γ (History.receiving r) (K.drop (History.receiving r-1))) ∨
  (cutHi r∉Γ ∧ ¬Block Unbounded.Tape Γ (cutHi r) (K.drop (cutHi r-1))) ∨
  (cutHi r∉Γ ∧ Block Unbounded.Tape Γ (cutHi r) (K.drop (cutHi r-1)) ∧
    ¬Block Unbounded.Tape (cutHi r::Γ) (History.receiving r) (K.drop (History.receiving r-1)))

/-- The failure of this specific six-wide exit
requires a true Fresh target and one exact missing
stage. The first new cut is used if absent; the last
arm records that it was successfully certified. -/
theorem one_lower_bad_six_exit_has_receiver_debt
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3)
    (head : hd q∈Γ) (cut : cutLo q∈Γ) (recv : History.receiving q∈Γ)
    (one : OneLowerSave Γ a (hd q)) (sup : OnRows (available P q) (V++[t]))
    (move : SparseMove Γ (P.length+1) ((V++[t]).map (mapRow (act q))) g)
    (u : Unbounded.Real (Γ.map g) K) (bad : Unbounded.Failure K (mapRow (g∘act q) t))
    (high : 3≤hd (mapRow (g∘act q) t))
    (moving : hd (mapRow (g∘act q) t)<src (mapRow (g∘act q) t))
    (old : src t<cutLo q) (six : (mapRow (g∘act q) t).1.length=6) :
    let r := mapRow (g∘act q) t
    g (P.length+1)≤cutHi r ∧ History.needsTarget (Γ.map g) K r ∧
      GeneratedReceiverDebt (Γ.map g) K r := by
  intro r
  have tag := rowAt_last bad.tape.1
  have fit := bad_fit bad.tape.1 bad.pre bad.start bad.fail high
  have w : Unbounded.Tape K :=
    ⟨bad.pre,clean_pre bad.tape.2 (List.prefix_append ..)⟩
  obtain ⟨s,_,_,h,c,min,gen,_,_,_,hz⟩ := one_lower_six_exit_has_generated_cuts
    world row width step head cut recv one sup move tag high moving old six
  refine ⟨gen,?_⟩
  have fresh : History.needsTarget (Γ.map g) K r := by
    by_contra no
    have stepRank := one_lower_six_exit_rank_with_generated_guards
      world row width step head cut recv one sup move u w bad.tape.1 high moving old six
      fit (fun need=>(no need).elim)
    exact bad.fail ((ranked_iff_acc bad.tape.1).mp stepRank)
  refine ⟨fresh,?_⟩
  by_contra no
  have test₁ : cutHi r∈Γ.map g →
      Block Unbounded.Tape (Γ.map g) (History.receiving r) (K.drop (History.receiving r-1)) :=
    fun known=>Classical.byContradiction (fun missing=>no (.inl ⟨known,missing⟩))
  have test₂ : cutHi r∉Γ.map g →
      Block Unbounded.Tape (Γ.map g) (cutHi r) (K.drop (cutHi r-1)) ∧
      Block Unbounded.Tape (cutHi r::Γ.map g) (History.receiving r) (K.drop (History.receiving r-1)) := by
    intro absent
    have upper : Block Unbounded.Tape (Γ.map g) (cutHi r) (K.drop (cutHi r-1)) :=
      Classical.byContradiction (fun missing=>no (.inr (.inl ⟨absent,missing⟩)))
    exact ⟨upper,Classical.byContradiction (fun missing=>no (.inr (.inr ⟨absent,upper,missing⟩)))⟩
  have rank := minimum_head_fresh_with_receiver_stages u w bad.tape.1 high six s h c min hz fit fresh
    ⟨fun known=>.inr (.inr (test₁ known)),
      fun absent=>⟨.inr (.inr (test₂ absent).1),.inr (.inr (test₂ absent).2)⟩⟩
  exact bad.fail ((ranked_iff_acc bad.tape.1).mp rank)

private theorem high_moving_one_arity_is_four_or_six {r : R} {W : Pat}
    (fail : Unbounded.Failure W r) (high : 3≤hd r) (moves : hd r<src r)
    (arityOne : arity r≤1) :
    r.1.length=4 ∨ r.1.length=6 := by
  have row := rowAt_last fail.tape.1
  have len := row.nontrivial
  have valid := row.step
  have positive : 0<arity r := by
    by_contra! z
    have zero : arity r=0 := by omega
    have eq : src r=cutLo r := if_neg (by omega)
    rw [eq] at moves
    change hd r<r.1.getD (arity r) 0 at moves
    rw [zero,←head_getD] at moves
    exact moves.false
  have notOdd : suitable r.1=false := by
    rcases fail.nice with ⟨_,_,e⟩|⟨_,_,_,_,e⟩|h
    · rw [e] at high
      contradiction
    · rw [e] at high
      contradiction
    exact h.2
  have noFive : r.1.length≠5 := by
    intro e
    simp [suitable,e] at notOdd
  unfold StepAllowed arity at *
  omega

/-- A residual demanded by the one-lower old copy.
Its native continuation and carried receipts are
exposed for a subsequent proof, rather than replacing
them by an unrelated receiving archive. -/
def OneLowerTileDebt (Γ : List ℕ) (P : Pat) (q : R) : Prop :=
  ∃ (g : ℕ→ℕ) (K V : Pat) (t : R),
    let r := mapRow (g∘act q) t
    SparseMove Γ (P.length+1) ((V++[t]).map (mapRow (act q))) g ∧
    K.length+1=g (P.length+1) ∧
    OnRows (available P q) (V++[t]) ∧
    TransGen (StepR rawStep) (P.take (cutLo q-1)++V)
      (P.take (cutLo q-1)++spanRows P q) ∧
    Unbounded.Real (Γ.map g) (K++V.map (mapRow (g∘act q))) ∧
    Unbounded.Failure (K++V.map (mapRow (g∘act q))) r ∧
    r.1.length=6 ∧ g (P.length+1)≤cutHi r ∧
    History.needsTarget (Γ.map g) (K++V.map (mapRow (g∘act q))) r ∧
    GeneratedReceiverDebt (Γ.map g) (K++V.map (mapRow (g∘act q))) r

/-- Full marked-action split for a paid one-lower
step-three read. If it fails, either an actual narrow
old origin is reached (the separate pre-existing
lane), or there is a genuine new generated receiver
Block debt in a strictly descended native test. -/
theorem paid_one_lower_rank_or_generated_debt
    (u : Unbounded.Real Γ P) (w : Unbounded.Tape P) (tape : Unbounded.Tape (P++[q]))
    (high : 3≤hd q) (width : q.1.length=6) (step : q.2=3)
    (fit : Fits q (spanRows P q)) (save : Saved Γ q) (hz : Horizon Γ q)
    (recv : History.receiving q∈Γ) (one : OneLowerSave Γ a (hd q)) :
    Ranked (P++[q]) ∨
      (∃ t∈spanRows P q,t.1.length=4 ∧ hd t=a ∧ src t=hd q) ∨ OneLowerTileDebt Γ P q := by
  by_contra none
  obtain ⟨noRank,more⟩ := not_or.mp none
  obtain ⟨noNarrow,noTile⟩ := not_or.mp more
  apply noRank
  have row := rowAt_last tape.1
  have srcEq : src q=cutLo q := if_neg (by omega)
  have strict := (named row (j:=0) (by unfold arity;omega : 0<arity q)).2.1
  rw [←head_getD] at strict
  change hd q<cutLo q at strict
  have head := save _ (head_mem row) high (by rw [srcEq];omega)
  have cut := save _ (src_mem row) (by rw [srcEq];omega) le_rfl
  rw [srcEq] at cut
  have oldPaid : ∀ t∈spanRows P q,src t<cutLo q →
      act q (src t)≤2 ∨ act q (src t)∈Γ := by
    intro t mt old
    obtain ⟨_,tag⟩ := row_mem w.1 (sub_span mt)
    have tm := src_mem tag
    exact step_three_old_images_paid u row width step head cut recv
      ⟨fit.dom _ mt _ tm,.inr (.inl ⟨t,mt,tm⟩)⟩ old
  apply (Unbounded.fresh_earlier_or_relay_transfer u w tape high width fit strict save hz oldPaid ?_).1
  intro g K V t move pin real fail path _ _ sup _ old mark se he _
  let r := mapRow (g∘act q) t
  have srcHigh : 3≤src r := by
    by_contra! e
    have small : src (mapRow (g∘act q) t)≤2 := by change src r≤2;omega
    exact no_base_exit small fail.bad
  have srcPaid : src r∈Γ.map g := by
    rcases mark.1 with sm|m
    · rw [se,move.fix _ sm] at srcHigh
      omega
    exact se.symm ▸ List.mem_map_of_mem m
  obtain ⟨hi,moving,_⟩ := Unbounded.moving real srcPaid fail
  have before : src t<cutLo q := by
    simp only [List.length_take] at old
    omega
  have tag := rowAt_last fail.tape.1
  obtain ⟨hh,ss,_,_,ar⟩ := one_lower_sparse_exit_shape u row width step head cut one
    sup move tag hi moving before
  rcases high_moving_one_arity_is_four_or_six fail hi moving ar with narrow|six
  · obtain ⟨t₀,m₀,src₀,head₀,same⟩ := mark.2.1
    have width₀ : t₀.1.length=4 := (congrArg Prod.fst same).trans
      (by simpa only [stamp,mapRow,List.length_map] using narrow)
    exact noNarrow ⟨t₀,m₀,width₀,head₀.trans hh,src₀.trans ss⟩
  obtain ⟨inTile,fresh,debt⟩ := one_lower_bad_six_exit_has_receiver_debt
    u row width step head cut recv one sup move real fail hi moving before six
  exact noTile ⟨g,K,V,t,move,pin,sup,path,real,fail,six,inTile,fresh,debt⟩

#print axioms one_lower_bad_six_exit_has_receiver_debt
#print axioms paid_one_lower_rank_or_generated_debt

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
