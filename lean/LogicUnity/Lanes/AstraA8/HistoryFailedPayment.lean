import LogicUnity.Lanes.AstraA8.HistoryUnboundedPayment

/-! A failed canonical save is not just missing bookkeeping. When
Clear holds it has an actual changed-world rank test, and that
test can be minimized in the literal native call order. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Worlds (Plan)
variable {Γ : List ℕ} {H K B D W : Pat} {p : ℕ} {g : ℕ→ℕ}

/-- Either a suffix is not clear at the proposed cut, or the
universal block test really fails in some admissible reindexed world. -/
def PaymentTest (Γ : List ℕ) (p : ℕ) (D : Pat) : Prop :=
  ∃ (B : Pat) (g : ℕ→ℕ) (K : Pat), B<+:D ∧ SparseMove Γ p B g ∧ K.length+1=g p ∧
    Real (Γ.map g) K ∧ Tape (K++B.map (mapRow g)) ∧ ¬A (K++B.map (mapRow g))

theorem block_failure_cases :
    ¬Block Γ p D ↔ ¬Clear Γ p D ∨ PaymentTest Γ p D := by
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

def PaymentNames (Γ : List ℕ) (p : ℕ) (B : Pat) (x : ℕ) :=
  Names Γ p B x ∧ (x≤2 ∨ x∈Γ ∨ p≤x ∨ ∀ k∈Γ,k<x)

def SavedExit (Γ : List ℕ) (x _ : ℕ) (_ : Stamp) := x≤2 ∨ x∈Γ

theorem payment_ren (pLinked : H.length+1=p) (lo : 3≤p)
    (test : SparseMove Γ p B g) (pin : K.length+1=g p) :
    Ren H.length K.length (PaymentNames Γ p B) g := by
  have nonshrinking := test.nonshrinking
  refine ⟨by omega,by omega,?_,test.fix,?_,?_,fun x y=>test.lt x.1 y.1⟩
  · intro x hx
    exact ⟨.inl hx,.inl hx⟩
  · intro x hx
    exact ⟨.inr (.inr (.inl (by omega))),.inr (.inr (.inl (by omega)))⟩
  intro x hx
  have e : x=p+(x-p) := by omega
  conv_lhs => rw [e]
  rw [test.tail,←pin]
  omega

theorem clear_payment_mark (pLinked : H.length+1=p) (v : Valid (H++B)) (clear : Clear Γ p B) :
    Mark H.length (PaymentNames Γ p B) (SavedExit Γ) B := by
  constructor
  · intro t mt x mx
    refine ⟨.inr (.inr (.inr ⟨t,mt,mx⟩)),?_⟩
    rcases clear _ mt _ mx with low|saved|high|free
    · exact .inl low
    · exact .inr (.inl saved)
    · exact .inr (.inr (.inl high))
    exact .inr (.inr (.inr free.1))
  intro t mt outside
  obtain ⟨i,h⟩ := row_mem v (List.mem_append_right H mt)
  rcases clear _ mt _ (src_mem h) with low|saved|high|free
  · exact .inl low
  · exact .inr saved
  · omega
  exact (free.2 rfl).elim

theorem payment_horizon {V : Pat} {t : R} (test : SparseMove Γ p B g)
    (old : ∀ x∈Γ,x<p) (mark : OnRows (PaymentNames Γ p B) V) (tV : t∈V) :
    Horizon (Γ.map g) (mapRow g t) := by
  intro y my high absent z mz
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp mz
  have supp := mark _ tV _ mx
  rcases supp.2 with low|paid|inside|free
  · rw [test.fix _ low] at high
    omega
  · exact (absent (List.mem_map_of_mem paid)).elim
  · exact test.lt (.inr (.inl mk)) supp.1 ((old _ mk).trans_le inside)
  exact test.lt (.inr (.inl mk)) supp.1 (free _ mk)

theorem minimal_trans {α : Type} {R : α→α→Prop} {bad : α→Prop} {x : α}
    (trans : ∀ {a b c}, R a b → R b c → R a c) (acc : Acc R x) (fail : bad x) :
    ∃ y, (y=x ∨ R y x) ∧ Acc R y ∧ bad y ∧ ∀ z,R z y → ¬bad z := by
  induction acc with
  | intro x cuts ih =>
    by_cases done : ∀ z,R z x → ¬bad z
    · exact ⟨x,.inl rfl,.intro _ cuts,fail,done⟩
    push Not at done
    obtain ⟨z,edge,badZ⟩ := done
    obtain ⟨y,below,a,h,cert⟩ := ih _ edge badZ
    rcases below with rfl|r
    · exact ⟨y,.inr edge,a,h,cert⟩
    exact ⟨y,.inr (trans r edge),a,h,cert⟩

theorem marked_payment_clear (pLinked : H.length+1=p)
    (marked : Mark H.length (PaymentNames Γ p D) (SavedExit Γ) B) : Clear Γ p B := by
  intro t mt x mx
  rcases (marked.1 _ mt _ mx).2 with low|saved|inside|free
  · exact .inl low
  · exact .inr (.inl saved)
  · exact .inr (.inr (.inl inside))
  by_cases eq : x=src t
  · subst x
    by_cases active : src t≤H.length
    · rcases marked.2 t mt active with low|s
      · exact .inl low
      exact .inr (.inl s)
    exact .inr (.inr (.inl (by omega)))
  exact .inr (.inr (.inr ⟨free,eq⟩))

theorem payment_shift_inherit {C : Pat} (shift : SparseMove Γ p B g)
    (on : OnRows (fun x=>Names Γ p B x) C) : SparseMove Γ p C g := by
  have incl : ∀ x,Names Γ p C x → Names Γ p B x := by
    intro x hx
    rcases hx with fixed|saved|inside|⟨r,mr,mx⟩
    · exact .inl fixed
    · exact .inr (.inl saved)
    · exact .inr (.inr (.inl inside))
    exact on _ mr _ mx
  exact ⟨shift.positive,shift.nonshrinking,shift.fix,shift.tail,
    fun hx hy lt=>shift.lt (incl _ hx) (incl _ hy) lt⟩

/-- Minimize failure of the whole certified block, not failure in a
single receiving context. Its strict native prefixes then carry
block certificates, which reestablish all old saves in the actual
receiving prefix of the first remaining failed call. -/
theorem failed_clear_payment_marked {E : ℕ→ℕ→Stamp→Prop} (pLinked : H.length+1=p) (lo : 3≤p)
    (v : Valid (H++D)) (clean : Clean (H++D)) (rank : A (H++D))
    (older : ∀ x∈Γ,x<p) (clear : Clear Γ p D)
    (origins : ∀ t∈D,src t≤H.length → E (src t) (hd t) (stamp t)) (fail : ¬Block Γ p D) :
    ∃ (g : ℕ→ℕ) (K C : Pat) (t : R),
      SparseMove Γ p (C++[t]) g ∧ K.length+1=g p ∧ Real (Γ.map g) K ∧
      hd t∈Γ ∧ hd t<src t ∧ src t∈Γ ∧ src t≤H.length ∧
      ReflTransGen (StepR rawStep) (H++C++[t]) (H++D) ∧
      TransGen (StepR rawStep) (H++C) (H++D) ∧ A (H++C) ∧ Block Γ p C ∧
      Obstruction (Γ.map g) (K++C.map (mapRow g)) (mapRow g t) ∧
      Horizon (Γ.map g) (mapRow g t) ∧ E (src t) (hd t) (stamp t) := by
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
  obtain ⟨I,g,K,sub,shift,pin,U,tape,unranked⟩ := ((block_failure_cases).mp noBlock).resolve_left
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
      (testT : Tape (K++T.map (mapRow g))) : A (K++T.map (mapRow g)) := by
    have paid := smallerPaid T below vT cT ⟨fun _ mr _ mx=>(keep.1 _ mr _ mx).1,keep.2⟩
    have go := payment_shift_inherit shift (fun _ mr _ mx=>(keep.1 _ mr _ mx).2.1)
    exact paid.2 T List.prefix_rfl g go K pin U testT
  obtain ⟨C,t,rfl,exit,rp⟩ := terminal_for closed (fun h=>h) F baseH baseK U.base.2
    vX cX ra paired tape unranked ih
  rw [←List.append_assoc] at vX cX ra route
  rw [List.map_append,List.map_singleton,←List.append_assoc] at tape unranked
  have tv := rowAt_last vX
  have mp := paired.1 t (by simp)
  have source := F.src t (mp _ (head_mem tv))
  have targetC := closed.pre tape (List.prefix_append ..) (baseK.trans (List.prefix_append ..))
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
  have realC := U.extend policy (by rw [pin];exact paid.map go) targetC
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

theorem failed_clear_payment (pLinked : H.length+1=p) (lo : 3≤p)
    (v : Valid (H++D)) (clean : Clean (H++D)) (rank : A (H++D))
    (older : ∀ x∈Γ,x<p) (clear : Clear Γ p D) (fail : ¬Block Γ p D) :
    ∃ (g : ℕ→ℕ) (K C : Pat) (t : R),
      SparseMove Γ p (C++[t]) g ∧ K.length+1=g p ∧ Real (Γ.map g) K ∧
      hd t∈Γ ∧ hd t<src t ∧ src t∈Γ ∧ src t≤H.length ∧
      ReflTransGen (StepR rawStep) (H++C++[t]) (H++D) ∧
      TransGen (StepR rawStep) (H++C) (H++D) ∧ A (H++C) ∧ Block Γ p C ∧
      Obstruction (Γ.map g) (K++C.map (mapRow g)) (mapRow g t) ∧
      Horizon (Γ.map g) (mapRow g t) := by
  obtain ⟨g,K,C,t,shift,pin,U,head,move,source,out,route,before,native,paid,bad,hz,_⟩ :=
    failed_clear_payment_marked pLinked lo v clean rank older clear (E:=fun _ _ _=>True)
      (fun _ _ _=>trivial) fail
  exact ⟨g,K,C,t,shift,pin,U,head,move,source,out,route,before,native,paid,bad,hz⟩

/-- A failed clean payment cannot occur with only one distinct
saved address. This is a block theorem, including actual moving
calls and arbitrary later valid testing contexts. -/
theorem clear_block_of_one_save (pLinked : H.length+1=p) (lo : 3≤p)
    (v : Valid (H++D)) (clean : Clean (H++D)) (rank : A (H++D))
    (older : ∀ x∈Γ,x<p) (clear : Clear Γ p D)
    (one : ∀ x∈Γ,∀ y∈Γ,x=y) : Block Γ p D := by
  by_contra fail
  obtain ⟨g,K,C,t,_,_,_,head,lt,source,_⟩ := failed_clear_payment pLinked lo v clean rank older clear fail
  exact lt.ne (one _ head _ source)

theorem plan_first_failed {T : List ℕ} (bad : ¬Plan Tape W Γ T) :
    ∃ P p Q,T=P++p::Q ∧ Plan Tape W Γ P ∧
      ¬Block (P.reverse++Γ) p (Suffix W p) := by
  induction T generalizing Γ with
  | nil => exact (bad trivial).elim
  | cons i T ih =>
    by_cases paid : Block Γ i (Suffix W i)
    · have failed : ¬Plan Tape W (i::Γ) T := fun succeed=>bad ⟨paid,succeed⟩
      obtain ⟨P,p,Q,eq,okay,no⟩ := ih failed
      refine ⟨i::P,p,Q,?_,⟨paid,okay⟩,?_⟩
      · rw [eq,List.cons_append]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using no
    exact ⟨[],i,T,rfl,trivial,paid⟩

/-- If the proposed sequence cannot be installed, the first failed
install has all earlier cuts already certified in the original tape. -/
theorem first_failed_receiving_cut {T : List ℕ}
    (world : Real Γ W) (syn : Tape W) (order : T.Pairwise (·<·))
    (bounds : ∀ i∈T,3 ≤ i ∧ i ≤ W.length ∧ ∀ j∈Γ,j < i)
    (bad : ¬Real (T.reverse++Γ) W) :
    ∃ P p Q,T=P++p::Q ∧ Real (P.reverse++Γ) W ∧
      ¬Block (P.reverse++Γ) p (Suffix W p) := by
  have stable := clean_stable syn.1 syn.2
  have no : ¬Plan Tape W Γ T := fun yes=>bad ((world.plan_iff syn.1 stable order bounds).mp yes)
  obtain ⟨P,p,Q,eq,paid,failed⟩ := plan_first_failed no
  have sub : P<+:T := eq.symm ▸ List.prefix_append ..
  have sorted := order.sublist sub.sublist
  have prior (i : ℕ) (mi : i∈P) := bounds i (sub.subset mi)
  exact ⟨P,p,Q,eq,(world.plan_iff syn.1 stable sorted prior).mp paid,failed⟩

theorem pay_dense_first_layer (w : Real Γ W) (syn : Tape W) (lo : 3≤p) (high : p≤W.length)
    (older : ∀ x∈Γ,x<p) (dense : ∀ x,3≤x → x<p → x∈Γ)
    (one : ∀ x∈Γ,∀ y∈Γ,x=y) : Real (p::Γ) W := by
  let H := W.take (p-1)
  let D := W.drop (p-1)
  have form : H++D=W := List.take_append_drop ..
  have hp : H.length+1=p := by unfold H;rw [List.length_take,Nat.min_eq_left (by omega)];omega
  have clear : Clear Γ p D := by
    intro t mt x mx
    by_cases small : x≤2
    · exact .inl small
    by_cases past : p≤x
    · exact .inr (.inr (.inl past))
    exact .inr (.inl (dense x (by omega) (by omega)))
  have block := clear_block_of_one_save hp lo (form.symm ▸ syn.1) (form.symm ▸ syn.2)
    (form.symm ▸ w.base.2) older clear one
  exact (w.saveAbove syn.1 (clean_stable syn.1 syn.2) lo high older).mpr block

/-- A ranked clean tape has its first two possible dense saves,
with no restriction on the width of its genuinely moving rows. -/
theorem first_two_dense_saves (syn : Tape W) (rank : A W) :
    (3≤W.length → Real [3] W) ∧ (4≤W.length → Real [4,3] W) := by
  have baseW : Real [] W := ⟨syn.1.base_len,rank⟩
  have three (h : 3≤W.length) : Real [3] W :=
    pay_dense_first_layer baseW syn (by decide) h (by simp)
      (fun _ a b=>(by omega : False).elim) (by simp)
  refine ⟨three,?_⟩
  intro four
  exact pay_dense_first_layer (three (by omega)) syn (by decide) four (by simp)
    (by intro x a b;simp;omega) (by simp)

def RankPaymentDebt (Γ : List ℕ) (W : Pat) (p : ℕ) : Prop :=
  ∃ (g : ℕ→ℕ) (K C : Pat) (t : R), hd t∈Γ ∧ hd t<src t ∧ src t∈Γ ∧
    SparseMove Γ p (C++[t]) g ∧ K.length+1=g p ∧ Real (Γ.map g) K ∧
    ReflTransGen (StepR rawStep) (W.take (p-1)++C++[t]) W ∧
    TransGen (StepR rawStep) (W.take (p-1)++C) W ∧ A (W.take (p-1)++C) ∧
    Block Γ p C ∧ Obstruction (Γ.map g) (K++C.map (mapRow g)) (mapRow g t) ∧
    Horizon (Γ.map g) (mapRow g t)

theorem failed_payment_debt (world : Real Γ W) (syn : Tape W)
    (lo : 3≤p) (high : p≤W.length) (older : ∀ x∈Γ,x<p)
    (bad : ¬Block Γ p (Suffix W p)) :
    ¬Clear Γ p (Suffix W p) ∨ RankPaymentDebt Γ W p := by
  by_cases clear : Clear Γ p (Suffix W p)
  · right
    let H := W.take (p-1)
    let D := W.drop (p-1)
    have form : H++D=W := List.take_append_drop ..
    have hp : H.length+1=p := by unfold H;rw [List.length_take,Nat.min_eq_left (by omega)];omega
    obtain ⟨g,K,C,t,shift,cut,real,hd,lt,src,_,path,strict,rank,paid,o,z⟩ :=
      failed_clear_payment hp lo (form.symm ▸ syn.1) (form.symm ▸ syn.2) (form.symm ▸ world.base.2)
        older clear bad
    have pathW : ReflTransGen (StepR rawStep) (H++C++[t]) W := form ▸ path
    have strictW : TransGen (StepR rawStep) (H++C) W := form ▸ strict
    exact ⟨g,K,C,t,hd,lt,src,shift,cut,real,pathW,strictW,rank,paid,o,z⟩
  exact .inl clear

/-- Refine failure of the actual canonical plan from A-R816.
There is a first unpaid cutoff with every earlier cutoff already
paid, and an exact support or changed-world rank obstruction. -/
theorem canonical_plan_debt {q : R} {top : ℕ}
    (world : Real Γ W) (syn : Tape W) (row : RowAt p q) (horizon : Horizon Γ q)
    (bound : top≤W.length) (fail : ¬Real (Paid Γ q top) W) :
    ∃ (P : List ℕ) (x : ℕ) (Q : List ℕ), Due Γ q top=P++x::Q ∧ 3≤x ∧ x≤W.length ∧
      Real (P.reverse++Γ) W ∧
      (¬Clear (P.reverse++Γ) x (Suffix W x) ∨ RankPaymentDebt (P.reverse++Γ) W x) := by
  have sorted : (Due Γ q top).Pairwise (·<·) := row.increasing.filter _
  have bounds (i : ℕ) (m : i∈Due Γ q top) : 3 ≤ i ∧ i ≤ W.length ∧ ∀ j∈Γ,j < i := by
    obtain ⟨mq,lo,hi,absent⟩ := due_mem.mp m
    exact ⟨lo,hi.trans bound,horizon i mq lo absent⟩
  obtain ⟨P,x,Q,e,paid,failed⟩ := first_failed_receiving_cut world syn sorted bounds fail
  have mx : x∈Due Γ q top := e.symm ▸ List.mem_append_right P (List.mem_cons_self ..)
  obtain ⟨lo,hi,older⟩ := bounds x mx
  have incl : ∀ y∈P.reverse++Γ,y<x := by
    intro y my
    rcases List.mem_append.mp my with left|right
    · have pair := List.pairwise_append.mp (e ▸ sorted)
      exact pair.2.2 _ (List.mem_reverse.mp left) _ (List.mem_cons_self ..)
    exact older _ right
  exact ⟨P,x,Q,e,lo,hi,paid,failed_payment_debt paid syn lo hi incl failed⟩

#print axioms canonical_plan_debt
#print axioms failed_payment_debt
#print axioms first_two_dense_saves
#print axioms clear_block_of_one_save
#print axioms first_failed_receiving_cut
#print axioms failed_clear_payment
#print axioms block_failure_cases
#print axioms payment_ren
#print axioms clear_payment_mark
#print axioms payment_horizon
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
