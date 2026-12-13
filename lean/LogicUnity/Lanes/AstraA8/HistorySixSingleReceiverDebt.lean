import LogicUnity.Lanes.AstraA8.HistorySixOneInputSingleSave

/-! A genuinely failed single target certificate is
not an opaque failed plan. In the original Six
class it has a first native marked debt or an actual
Clear conflict. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded (PaymentNames SavedExit payment_ren clear_payment_mark payment_horizon minimal_trans
  marked_payment_clear payment_shift_inherit)
variable {Γ : List ℕ} {H D W : Pat} {p : ℕ} {q : R}

def SixPaymentTest (Γ : List ℕ) (p : ℕ) (D : Pat) : Prop :=
  ∃ (B : Pat) (g : ℕ→ℕ) (K : Pat), B<+:D ∧ SparseMove Γ p B g ∧ K.length+1=g p ∧
    Real (Γ.map g) K ∧ Six (K++B.map (mapRow g)) ∧ ¬A (K++B.map (mapRow g))

theorem six_block_failure_cases :
    ¬Block Γ p D ↔ ¬Clear Γ p D ∨ SixPaymentTest Γ p D := by
  constructor
  · intro bad
    by_cases clear : Clear Γ p D
    · right
      by_contra none
      apply bad
      refine ⟨clear,?_⟩
      intro B pre g moved K len real syn
      by_contra no
      exact none ⟨B,g,K,pre,moved,len,real,syn,no⟩
    exact .inl clear
  rintro (unclear|⟨B,g,K,pre,moved,len,real,syn,fail⟩) block
  · exact unclear block.1
  exact fail (block.2 B pre g moved K len real syn)

theorem six_of_native_path {P Q : Pat} (start : Six P)
    (path : ReflTransGen (StepR rawStep) Q P) : Six Q := by
  rcases reflTransGen_iff_eq_or_transGen.mp path with rfl|walk
  · exact start
  induction walk with
  | single step => exact six_closed.step start step
  | tail steps edge ih => exact ih (six_closed.step start edge) steps.to_reflTransGen

theorem failed_clear_six_payment_marked {E : ℕ→ℕ→Stamp→Prop} (pLinked : H.length+1=p) (lo : 3≤p)
    (six : Six (H++D)) (rank : A (H++D))
    (older : ∀ x∈Γ,x<p) (clear : Clear Γ p D)
    (origins : ∀ t∈D,src t≤H.length → E (src t) (hd t) (stamp t)) (fail : ¬Block Γ p D) :
    ∃ (g : ℕ→ℕ) (K C : Pat) (t : R),
      SparseMove Γ p (C++[t]) g ∧ K.length+1=g p ∧ Real (Γ.map g) K ∧
      hd t∈Γ ∧ hd t<src t ∧ src t∈Γ ∧ src t≤H.length ∧
      ReflTransGen (StepR rawStep) (H++C++[t]) (H++D) ∧
      TransGen (StepR rawStep) (H++C) (H++D) ∧ A (H++C) ∧ Block Γ p C ∧
      Obstruction (Γ.map g) (K++C.map (mapRow g)) (mapRow g t) ∧
      Horizon (Γ.map g) (mapRow g t) ∧ E (src t) (hd t) (stamp t) := by
  have v := six.1
  have clean := six.2.1
  have baseH : base<+:H := List.prefix_of_prefix_length_le v.starts (List.prefix_append ..)
    (by change 2≤H.length;omega)
  let S := PaymentNames Γ p D
  let Fml := fun p a s=>SavedExit Γ p a s ∧ E p a s
  let Bad (X : Pat) :=
    ∃ V,X=H++V ∧ Valid X ∧ Clean X ∧ Mark H.length S Fml V ∧ ¬Block Γ p V
  have rawMark := clear_payment_mark pLinked v clear
  have init : Bad (H++D) := ⟨D,rfl,v,clean,
    ⟨rawMark.1,fun t mt past=>⟨rawMark.2 t mt past,origins t mt past⟩⟩,fail⟩
  obtain ⟨X,path,ax,⟨V,form,vX,cX,marked,noBlock⟩,minimal⟩ :=
    minimal_trans (R:=TransGen (StepR rawStep)) (fun a b=>a.trans b)
      (acc_transGen_iff.mpr rank) init
  have route : ReflTransGen (StepR rawStep) X (H++D) := by
    rcases path with e|below
    · exact e.symm ▸ .refl
    exact below.to_reflTransGen
  subst X
  have ra := acc_transGen_iff.mp ax
  have smallerPaid (T : Pat) (below : TransGen (StepR rawStep) (H++T) (H++V))
      (vT : Valid (H++T)) (cT : Clean (H++T)) (m : Mark H.length S Fml T) :
      Block Γ p T := by
    by_contra bad
    exact minimal _ below ⟨T,rfl,vT,cT,m,bad⟩
  have clearV := marked_payment_clear pLinked
    ⟨marked.1,fun t mt past=>(marked.2 t mt past).1⟩
  obtain ⟨I,g,K,sub,shift,pin,U,tape,unranked⟩ := ((six_block_failure_cases).mp noBlock).resolve_left
    (fun no=>no clearV)
  have full : I=V := by
    by_contra proper
    have pre : H++I<+:H++V := (List.prefix_append_right_inj _).mpr sub
    have s : I.length<V.length := by
      rcases sub.length_le.eq_or_lt with eq|lt
      · exact (proper (sub.eq_of_length_le eq.ge)).elim
      exact lt
    have pref := baseH.trans (List.prefix_append H I)
    have below := earlier vX cX ra pref pre (by simp [s])
    exact unranked ((smallerPaid I below (vX.prefix pref pre) (clean_pre cX pre)
      (marked.sub sub.subset)).2 I List.prefix_rfl g shift K pin U tape)
  subst I
  have baseK : base<+:K := List.prefix_of_prefix_length_le tape.1.starts (List.prefix_append ..)
    (by exact U.base.1)
  let Capped := fun x=>S x ∧ PaymentNames Γ p V x
  have F0 := payment_ren pLinked lo shift pin
  have F : Ren H.length K.length Capped g :=
    ⟨F0.baseLen,F0.le,fun x hx=>⟨⟨.inl hx,.inl hx⟩,F0.small x hx⟩,
      F0.fix,fun x hx=>⟨⟨.inr (.inr (.inl (by omega))),.inr (.inr (.inl (by omega)))⟩,
        F0.high x hx⟩,F0.shift,fun x y=>F0.lt x.2 y.2⟩
  have paired : Mark H.length Capped Fml V :=
    ⟨fun t mt x mx=>⟨marked.1 _ mt _ mx,(clear_payment_mark pLinked vX clearV).1 _ mt _ mx⟩,marked.2⟩
  have ih (T : Pat) (below : TransGen (StepR rawStep) (H++T) (H++V))
      (vT : Valid (H++T)) (cT : Clean (H++T)) (keep : Mark H.length Capped Fml T)
      (testT : Six (K++T.map (mapRow g))) : A (K++T.map (mapRow g)) := by
    have paid := smallerPaid T below vT cT ⟨fun _ mr _ mx=>(keep.1 _ mr _ mx).1,keep.2⟩
    have go := payment_shift_inherit shift (fun _ mr _ mx=>(keep.1 _ mr _ mx).2.1)
    exact paid.2 T List.prefix_rfl g go K pin U testT
  obtain ⟨C,t,rfl,exit,rp⟩ := terminal_for six_closed (fun h=>⟨h.1,h.2.1⟩) F baseH baseK U.base.2
    vX cX ra paired tape unranked ih
  rw [←List.append_assoc] at vX cX ra route
  rw [List.map_append,List.map_singleton,←List.append_assoc] at tape unranked
  have tv := rowAt_last vX
  have mp := paired.1 t (by simp)
  have source := F.src t (mp _ (head_mem tv))
  have targetC := six_closed.pre tape (List.prefix_append ..) (baseK.trans (List.prefix_append ..))
  have tt : Failure (K++C.map (mapRow g)) (mapRow g t) := ⟨targetC.1,tape,rp,unranked⟩
  have horizon := payment_horizon shift older (fun u mu x mx=>(paired.1 u mu x mx).2)
    (by simp : t∈C++[t])
  have sourceOld : src t∈Γ := by
    rcases (paired.2 t (by simp) exit).1 with small|saved
    · have low : src (mapRow g t)≤2 := by rw [source,shift.fix _ small];exact small
      exact (no_base_exit low tt.bad).elim
    exact saved
  have save : Saved (Γ.map g) (mapRow g t) := by
    intro x mx big below
    by_contra unpaid
    exact below.not_gt (horizon x mx big unpaid _ (source.symm ▸ List.mem_map_of_mem sourceOld))
  have preC : H++C<+:H++C++[t] := List.prefix_append ..
  have baseC := baseH.trans (List.prefix_append H C)
  have strict0 := earlier vX cX ra baseC preC (by simp)
  have nativeC : A (H++C) := acc_transGen_iff.mp (ax.inv (by simpa only [List.append_assoc] using strict0))
  have paid := smallerPaid C (by simpa only [List.append_assoc] using strict0)
    (vX.prefix baseC preC) (clean_pre cX preC) (marked.sub (List.subset_append_left ..))
  have go : SparseMove Γ p C g := shift.pre (List.prefix_append ..)
  have realC := U.extend (by rw [pin];exact paid.map go) targetC
  have before : TransGen (StepR rawStep) (H++C) (H++D) := by
    rcases reflTransGen_iff_eq_or_transGen.mp route with same|below
    · rwa [same]
    exact strict0.trans below
  have obstruction : Obstruction (Γ.map g) (K++C.map (mapRow g)) (mapRow g t) :=
    ⟨realC,save,tt⟩
  obtain ⟨big,moving,_⟩ := obstruction.moving
  have mt := mp _ (head_mem tv)
  have ms := mp _ (src_mem tv)
  rw [F.head,source] at moving
  rw [F.head] at big
  have nativeBig : 3≤hd t := by
    by_contra! small
    rw [shift.fix _ (by omega)] at big
    omega
  have nativeMove := (F.cmp mt ms).mp moving
  have headOld : hd t∈Γ := by
    rcases mt.2.2 with small|saved|inside|free
    · omega
    · exact saved
    · omega
    exact (nativeMove.not_ge (free _ sourceOld).le).elim
  exact ⟨g,K,C,t,shift,pin,U,headOld,nativeMove,sourceOld,exit,route,before,nativeC,paid,obstruction,horizon,(paired.2 t (by simp) exit).2⟩

/-- A clean target slice with no genuinely moving
external native row can be certified uniformly in
every receiving Six world, even if it contains
arbitrarily many moving internal rows. -/
theorem six_block_of_simple_external_of_rank (pLinked : H.length+1=p) (lo : 3≤p)
    (v : Six (H++D)) (rank : A (H++D)) (high : ∀ x∈Γ,3≤x) (older : ∀ x∈Γ,x<p)
    (clear : Clear Γ p D)
    (simple : ∀ t∈D,src t≤H.length → hd t≤2 ∨ hd t=src t) :
    Block Γ p D := by
  by_contra fail
  obtain ⟨g,K,C,t,_,_,_,head,moving,_,_,_,_,_,_,_,_,just⟩ :=
    failed_clear_six_payment_marked (E:=fun p h _=>h≤2 ∨ h=p) pLinked lo v rank older clear simple fail
  exact just.elim (fun low=>by have := high _ head;omega) (fun same=>moving.ne same)

theorem six_block_of_simple_external (pLinked : H.length+1=p) (lo : 3≤p)
    (v : Six (H++D)) (u : Real Γ (H++D)) (older : ∀ x∈Γ,x<p)
    (clear : Clear Γ p D)
    (simple : ∀ t∈D,src t≤H.length → hd t≤2 ∨ hd t=src t) :
    Block Γ p D :=
  six_block_of_simple_external_of_rank pLinked lo v u.base.2 (fun _ m=>(u.bound m).1) older clear simple

/-- This closes a quiet one-input Fresh case using
only a clear single receiving suffix with simple
external native rows. Internal moving calls are
allowed, and no intermediate save is needed. -/
theorem one_input_fresh_rank_of_simple_external_receiver
    (u : Real Γ W) (w : Six W) (tape : Six (W++[q]))
    (high : 3≤hd q) (width : q.1.length=6) (fit : Fits q (spanRows W q))
    (saved : Saved Γ q) (strict : hd q < cutLo q)
    (fresh : History.needsTarget Γ W q)
    (cap : arity q≤1) (quiet : Unbounded.liveLowerReceipts Γ W q=∅)
    (clear : Clear Γ (History.receiving q) (W.drop (History.receiving q-1)))
    (simple : ∀ t∈W.drop (History.receiving q-1),
      src t < History.receiving q → hd t≤2 ∨ hd t=src t) :
    Ranked (W++[q]) := by
  have row := rowAt_last tape.1
  obtain ⟨t,mt,old,late,above⟩ := fresh
  obtain ⟨_,tr⟩ := row_mem w.1 (sub_span mt)
  have dom := fit.dom _ mt _ (src_mem tr)
  have img : act q (src t)=History.receiving q := (History.fresh_image row width dom old late).1
  have lo : 3≤History.receiving q := by rw [←img];omega
  have le : History.receiving q≤W.length := by
    rw [←img]
    exact (act_ren row high).low dom (by omega)
  let p := History.receiving q
  let H := W.take (p-1)
  let D := W.drop (p-1)
  have linked : H.length+1=p := by unfold H;rw [List.length_take,Nat.min_eq_left (by omega)];omega
  have eq : H++D=W := List.take_append_drop ..
  have block := six_block_of_simple_external linked lo (eq.symm ▸ w) (eq.symm ▸ u)
    (by change ∀ x∈Γ,x < History.receiving q; rwa [←img]) clear (fun r mr ext=>simple r mr (by omega))
  exact one_input_fresh_rank_single_receiver u w tape high width fit saved strict
    ⟨t,mt,old,late,above⟩ cap quiet block

#print axioms failed_clear_six_payment_marked
#print axioms six_block_of_simple_external
#print axioms one_input_fresh_rank_of_simple_external_receiver
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
