import LogicUnity.Lanes.AstraA8.HistoryStageExternalInputPalette

/-! Apply the arbitrary-width relay alternative to
the actual semantic transfer. An earlier head spends
an invariant receipt count, not the physical address;
the other alternative strictly loses named-input arity. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {W : Pat} {q : R} {g : ℕ→ℕ} {a b : ℕ}

def lowerReceipts (Γ : List ℕ) (x : ℕ) : Finset ℕ := Γ.toFinset.filter (· < x)

theorem lowerReceipts_strict (aMem : a∈Γ) (old : a < b) :
    (lowerReceipts Γ a).card < (lowerReceipts Γ b).card := by
  have sub : lowerReceipts Γ a⊆lowerReceipts Γ b := by
    intro z m
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨mem,lt.trans old⟩
  have us : a∈lowerReceipts Γ b := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr aMem,old⟩
  have no : a∉lowerReceipts Γ a := fun m=>(lt_irrefl _) (Finset.mem_filter.mp m).2
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq=>no (eq.symm ▸ us)⟩)

theorem lowerReceipts_map (order : Carries Γ g) (name : a∈Γ) :
    lowerReceipts (Γ.map g) (g a)=(lowerReceipts Γ a).image g := by
  ext y
  simp only [lowerReceipts,Finset.mem_filter,List.mem_toFinset,Finset.mem_image]
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    have earlier : x < a := by
      rcases lt_trichotomy x a with l|e|r
      · exact l
      · subst x;omega
      exact ((order _ name _ mx r).not_gt h).elim
    exact ⟨x,⟨mx,earlier⟩,rfl⟩
  rintro ⟨x,⟨mx,h⟩,rfl⟩
  exact ⟨List.mem_map_of_mem mx,order _ mx _ name h⟩

theorem lowerReceipts_card_map (order : Carries Γ g) (name : a∈Γ) :
    (lowerReceipts (Γ.map g) (g a)).card=(lowerReceipts Γ a).card := by
  rw [lowerReceipts_map order name]
  apply Finset.card_image_of_injOn
  intro x mx y my eq
  have xOld := List.mem_toFinset.mp (Finset.mem_filter.mp mx).1
  have yOld := List.mem_toFinset.mp (Finset.mem_filter.mp my).1
  rcases lt_trichotomy x y with l|e|r
  · exact ((order _ xOld _ yOld l).ne eq).elim
  · exact e
  exact ((order _ yOld _ xOld r).ne' eq).elim

def ChargedWideExit (Γ : List ℕ) (W : Pat) (q : R) : Prop :=
  ∃ (g : ℕ→ℕ) (K C : Pat) (t : R),
    let T := mapRow (g∘act q) t
    let Y := K++C.map (mapRow (g∘act q))
    SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g ∧
    K.length+1=g (W.length+1) ∧
    TransGen (StepR rawStep) (W.take (cutLo q-1)++C)
      (W.take (cutLo q-1)++spanRows W q) ∧
    ActualDonorOrigin W q (src t) (hd t) (stamp t) ∧
    OnRows (available W q) (C++[t]) ∧
    Obstruction (Γ.map g) Y T ∧ Horizon (Γ.map g) T ∧
    ((lowerReceipts (Γ.map g) (hd T)).card < (lowerReceipts Γ (hd q)).card ∨ arity T < arity q)

def NativeChargedWideExit (Γ : List ℕ) (W : Pat) (q : R) : Prop :=
  ∃ (g : ℕ→ℕ) (K C : Pat) (t : R),
    let T := mapRow (g∘act q) t
    let Y := K++C.map (mapRow (g∘act q))
    SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g ∧
    K.length+1=g (W.length+1) ∧
    TransGen (StepR rawStep) (W.take (cutLo q-1)++C)
      (W.take (cutLo q-1)++spanRows W q) ∧
    ActualDonorOrigin W q (src t) (hd t) (stamp t) ∧
    OnRows (available W q) (C++[t]) ∧
    Obstruction (Γ.map g) Y T ∧ Horizon (Γ.map g) T ∧
    ((lowerReceipts (Γ.map g) (hd T)).card < (lowerReceipts Γ (hd q)).card ∨ arity T < arity q) ∧
    src t < cutLo q

theorem NativeChargedWideExit.to_charged (h : NativeChargedWideExit Γ W q) :
    ChargedWideExit Γ W q := by
  obtain ⟨g,K,C,t,m,p,d,o,u,b,hz,c,_⟩ := h
  exact ⟨g,K,C,t,m,p,d,o,u,b,hz,c⟩

/-- If all old source images of a moving arbitrary-
width read are paid, the parent ranks and supplies
a reusable block unless an actual semantic exit pays
one of the two invariant charges. -/
theorem wide_paid_rank_or_native_charged_exit
    (u : Real Γ W) (w : Tape W) (tape : Tape (W++[q]))
    (big : 3≤hd q) (fit : Fits q (spanRows W q))
    (strict : hd q < cutLo q) (saved : Saved Γ q) (horizon : Horizon Γ q)
    (paid : ∀ t∈spanRows W q,src t < cutLo q → act q (src t)≤2 ∨ act q (src t)∈Γ) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    (Ranked (W++[q]) ∧ Real Γ Y) ∨ NativeChargedWideExit Γ W q := by
  intro Y
  by_cases debt : NativeChargedWideExit Γ W q
  · exact .inr debt
  left
  have row := rowAt_last tape.1
  have c : 3≤cutLo q := big.trans strict.le
  have mainSrc : src q=cutLo q := if_neg (by omega)
  have hc : hd q∈Γ := saved _ (head_mem row) big (by rw [mainSrc];exact strict.le)
  have cc : cutLo q∈Γ := by
    have e := saved _ (src_mem row) (by rw [mainSrc];exact c) le_rfl
    rwa [mainSrc] at e
  have off := offer u cc row big hc strict horizon
  let H := W.take (cutLo q-1)
  let D := spanRows W q
  have hlen : H.length=cutLo q-1 := by
    unfold H
    rw [List.length_take,Nat.min_eq_left (by have := (u.bound cc).2;omega)]
  have ro : Ren H.length W.length (Dom q) (act q) := by rw [hlen];exact act_ren row big
  have F : Ren H.length W.length (available W q) (act q) :=
    ⟨ro.baseLen,ro.le,fun x z=>⟨ro.small x z,.inl z⟩,ro.fix,
      fun x z=>⟨ro.high x z,.inr (.inr (by omega))⟩,ro.shift,fun a b e=>ro.lt a.1 b.1 e⟩
  let E := fun p b shape =>(act q p≤2 ∨ act q p∈Γ) ∧ ActualDonorOrigin W q p b shape
  have mark : Mark H.length (available W q) E D := by
    refine ⟨fun t mt x mx=>⟨fit.dom _ mt _ mx,.inr (.inl ⟨t,mt,mx⟩)⟩,?_⟩
    intro t mt small
    exact ⟨paid _ mt (by rw [hlen] at small;omega),⟨t,mt,rfl,rfl,rfl⟩⟩
  have test : Exits E Γ W.length H D (available W q) (act q) := by
    intro g K C t move len ctx bad path _ _ on _ ext orig se _ used
    let r := mapRow (g∘act q) t
    have bound (x : ℕ) (m : x∈Γ) : g x < g (W.length+1) :=
      move.lt (.inr (.inl m)) (.inr (.inr (.inl le_rfl))) (by have := (u.bound m).2;omega)
    have hz : Horizon (Γ.map g) r := by
      intro y my ly absent x mx
      obtain ⟨b,m,rfl⟩ := List.mem_map.mp mx
      by_contra! ge
      obtain ⟨y,d,byy,rfl⟩ := used y my (ge.trans_lt (bound _ m))
      rcases off y d.1 byy with low|v|high
      · rw [move.fix _ low] at ly;omega
      · exact absent (List.mem_map_of_mem v)
      exact ge.not_gt (move.lt (.inr (.inl m)) d.2 (high _ m))
    have ps : src r∈Γ.map g := by
      rcases orig.1 with sm|m
      · have low : src r≤2 := by rw [se,move.fix _ sm];exact sm
        exact (no_base_exit low bad.bad).elim
      exact se.symm ▸ List.mem_map_of_mem m
    have keep : Saved (Γ.map g) r := by
      intro y my ly le
      by_contra no
      exact le.not_gt (hz y my ly no _ ps)
    obtain ⟨high,moving,_⟩ := Unbounded.moving ctx ps bad
    have rRow := rowAt_last bad.tape.1
    have hMem := keep _ (head_mem rRow) high moving.le
    have onto : OnRows (Dom q) (C++[t]) := fun r mr x mx=>(on r mr x mx).1
    have charged := Worlds.sparse_external_exit_earlier_or_arity row big hc onto move
      rRow moving (by rw [hlen] at ext;omega)
    have cost : (lowerReceipts (Γ.map g) (hd r)).card < (lowerReceipts Γ (hd q)).card ∨ arity r < arity q := by
      rcases charged with older|less
      · left
        have order : Carries Γ g := fun _ a _ b=>move.lt (.inr (.inl a)) (.inr (.inl b))
        have cut := lowerReceipts_strict hMem older
        rwa [lowerReceipts_card_map order hc] at cut
      exact .inr less
    exact debt ⟨g,K,C,t,move,len,path,orig.2,on,⟨ctx,keep,bad⟩,hz,cost,
      by rw [hlen] at ext;omega⟩
  have pre : H++D<+:W := by
    unfold H D spanRows
    rw [←List.take_add]
    exact List.take_prefix ..
  have bh : base<+:H := List.prefix_of_prefix_length_le w.1.starts (List.take_prefix ..)
    (by change 2≤H.length;omega)
  have start := bh.trans (List.prefix_append H D)
  have cert := action F bh (w.1.prefix start pre) (clean_pre w.2 pre)
    (acc_pre w.1 w.2 u.base.2 start pre) mark off
    (fun _ _ _ e _ _=>e.1) test
  have run := m_run tape.1 w.2 big fit
  have vY : Tape Y := ⟨M_valid tape.1 run,clean_copied tape.1 w.2 big fit⟩
  have rank := u.extend Unbounded.policy cert vY
  refine ⟨(ranked_iff_acc tape.1).mpr (.intro _ ?_),rank⟩
  rintro Z ⟨i,e⟩
  rw [step_M (high_case tape.1 big fit) run e]
  exact rank.base.2

theorem wide_paid_rank_or_charged_exit
    (u : Real Γ W) (w : Tape W) (tape : Tape (W++[q]))
    (big : 3≤hd q) (fit : Fits q (spanRows W q))
    (strict : hd q < cutLo q) (saved : Saved Γ q) (horizon : Horizon Γ q)
    (paid : ∀ t∈spanRows W q,src t < cutLo q → act q (src t)≤2 ∨ act q (src t)∈Γ) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    (Ranked (W++[q]) ∧ Real Γ Y) ∨ ChargedWideExit Γ W q :=
  (wide_paid_rank_or_native_charged_exit u w tape big fit strict saved horizon paid).imp_right
    NativeChargedWideExit.to_charged

/-- Full payment adds receipts only above the old
head. Counting earlier saved roles is insensitive to
paying arbitrarily many new names. -/
theorem lowerReceipts_after_payment {limit : ℕ} (h : Horizon Γ q) (head : hd q∈Γ) :
    lowerReceipts (Paid Γ q limit) (hd q)=lowerReceipts Γ (hd q) := by
  ext x
  simp only [lowerReceipts,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨m,l⟩
    rcases List.mem_append.mp m with fresh|old
    · obtain ⟨mr,hi,_,absent⟩ := due_mem.mp (List.mem_reverse.mp fresh)
      exact ((h _ mr hi absent _ head).not_gt l).elim
    exact ⟨old,l⟩
  exact fun ⟨old,l⟩=>⟨paid_contains old,l⟩

/-- Full old-frontier payment exposes the same
charged literal exit, with its sparse donor chart
still available for further argument. -/
theorem Obstruction.full_paid_native_actual_exit (o : Obstruction Γ W q) (h : Horizon Γ q)
    (w : Tape W) (plan : Worlds.Plan Tape W Γ (Due Γ q W.length)) :
    NativeChargedWideExit (Paid Γ q W.length) W q := by
  let Δ := Paid Γ q W.length
  obtain ⟨high,moving,_⟩ := o.moving
  have t := o.2.2.tape
  have row := rowAt_last t.1
  have fit := bad_fit t.1 o.2.2.pre o.2.2.start o.2.2.fail high
  have eq : src q=cutLo q := if_neg (by omega)
  have strict : hd q < cutLo q := eq ▸ moving
  have head := o.2.1 _ (head_mem row) high moving.le
  have ctx : Real Δ W := (plan_iff_paid o.1 w row h le_rfl).mp plan
  have paid (r : R) (mr : r∈spanRows W q) (old : src r < cutLo q) :
      act q (src r)≤2 ∨ act q (src r)∈Δ := by
    obtain ⟨_,v⟩ := row_mem w.1 (sub_span mr)
    have dom := fit.dom _ mr _ (src_mem v)
    by_cases early : src r < hd q
    · have cap : cutLo q∈Γ := by
        have b := o.2.1 _ (src_mem row) (by rw [eq];omega) le_rfl
        rwa [eq] at b
      rw [Loose.fix row early]
      exact (Worlds.saved_of_supported_strict_left o.1 head cap strict
        ⟨dom,.inr (.inl ⟨r,mr,src_mem v⟩)⟩ early).imp_right (fun v=>paid_contains v)
    by_cases small : act q (src r)≤2
    · exact .inl small
    have band := act_band row dom (by omega)
    have low := (act_ren row high).low dom (by omega : src r≤cutLo q-1)
    exact .inr (paid_past ((act_old row old (strict.le.trans band) (by omega)).2) (by omega) low)
  have big := wide_paid_rank_or_native_charged_exit ctx w t high fit strict
    (fun x m a b=>paid_contains (o.2.1 x m a b)) (paid_horizon h) paid
  exact big.resolve_left (fun h=>o.2.2.fail ((ranked_iff_acc t.1).mp h.1))

theorem Obstruction.full_paid_actual_exit (o : Obstruction Γ W q) (h : Horizon Γ q)
    (w : Tape W) (plan : Worlds.Plan Tape W Γ (Due Γ q W.length)) :
    ChargedWideExit (Paid Γ q W.length) W q :=
  (o.full_paid_native_actual_exit h w plan).to_charged

/-- Charged descent immediately after a genuine plan
for the whole old caller frontier. It yields the next
semantic obstruction, which need not yet be the next
Fresh demand. The receipt count is compared to the
original, pre-payment world. -/
theorem Obstruction.full_paid_charged_step (o : Obstruction Γ W q) (h : Horizon Γ q)
    (w : Tape W) (plan : Worlds.Plan Tape W Γ (Due Γ q W.length)) :
    ∃ g K C t,
      let T := mapRow (g∘act q) t
      let Y := K++C.map (mapRow (g∘act q))
      let Δ := Paid Γ q W.length
      Carries Δ g ∧
      TransGen (StepR rawStep) (W.take (cutLo q-1)++C)
        (W.take (cutLo q-1)++spanRows W q) ∧
      ActualDonorOrigin W q (src t) (hd t) (stamp t) ∧
      Obstruction (Δ.map g) Y T ∧ Horizon (Δ.map g) T ∧
      ((lowerReceipts (Δ.map g) (hd T)).card < (lowerReceipts Γ (hd q)).card ∨ arity T < arity q) := by
  have high := o.moving.1
  have moving := o.moving.2.1
  have row := rowAt_last o.2.2.tape.1
  have head := o.2.1 _ (head_mem row) high moving.le
  have he := lowerReceipts_after_payment (limit:=W.length) h head
  obtain ⟨f,K,C,r,shift,_,desc,origin,_,bad,hz,charge⟩ := o.full_paid_actual_exit h w plan
  refine ⟨f,K,C,r,(fun x mx y my=>shift.lt (.inr (.inl mx)) (.inr (.inl my))),
    desc,origin,bad,hz,?_⟩
  rw [he] at charge
  exact charge

/-- An infinite chain of charged outputs cannot live
on eventual arity preservation or loss. It would
have to regain arity arbitrarily late, always on
a step that strictly spends earlier receipts. -/
theorem charged_chain_needs_regrowth (arityAt headAt : ℕ→ℕ)
    (step : ∀ n,headAt (n+1) < headAt n ∨ arityAt (n+1) < arityAt n) :
    ∀ N,∃ n≥N,arityAt n < arityAt (n+1) ∧ headAt (n+1) < headAt n := by
  intro N
  by_contra! no
  have monotone (n : ℕ) (hn : N≤n) : arityAt (n+1)≤arityAt n := by
    by_contra! grow
    exact (no n hn grow).not_gt ((step n).resolve_right (by omega))
  let S := {a : ℕ | ∃ n≥N,arityAt n=a}
  obtain ⟨a,ha,least⟩ := wellFounded_lt.has_min S ⟨arityAt N,N,le_rfl,rfl⟩
  obtain ⟨k,kN,eq⟩ := ha
  have constant (n : ℕ) (nk : k≤n) : arityAt n=a := by
    have upper : arityAt n≤a := by
      induction n,nk using Nat.le_induction with
      | base => exact eq.le
      | succ m km ih => exact (monotone _ (kN.trans km)).trans ih
    exact upper.antisymm (le_of_not_gt (least _ ⟨n,kN.trans nk,rfl⟩))
  let H := {v : ℕ | ∃ n≥k,headAt n=v}
  obtain ⟨z,hz,minHead⟩ := wellFounded_lt.has_min H ⟨headAt k,k,le_rfl,rfl⟩
  obtain ⟨m,mk,me⟩ := hz
  have ar : arityAt m=arityAt (m+1) := (constant _ mk).trans (constant _ (by omega)).symm
  have smaller := (step m).resolve_right (by rw [ar];exact lt_irrefl _)
  exact minHead _ ⟨m+1,by omega,rfl⟩ (smaller.trans_le me.le)

#print axioms lowerReceipts_card_map
#print axioms wide_paid_rank_or_charged_exit
#print axioms Obstruction.full_paid_actual_exit
#print axioms Obstruction.full_paid_charged_step
#print axioms charged_chain_needs_regrowth
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
