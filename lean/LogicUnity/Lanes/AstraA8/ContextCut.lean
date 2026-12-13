import LogicUnity.Lanes.AstraA8.InheritedPiece

/-! Minimize the tested source across *all* supported renamings.  The
appended image in a linked exit is then safe in every later test.  The
old context is independent and must be charged separately. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P U T V W K B X Y : Pat} {r t q : R} {p d n c e : ℕ} {o a : Op}


/-- Every tested attachment from strictly below X succeeds. -/
def Settled (X : Pat) : Prop :=
  ∀ {o : Op} {V : Pat}, Test o V → TransGen (StepR rawStep) (o.H++V) X →
    Six (o.out V) → A (o.out V)

theorem Settled.pay (s : Settled X) (h : Piece X K.length V)
    (k : A K) (six : Six (K++V)) : A (K++V) := by
  obtain ⟨_,B,v,_,eq,lt,_⟩ := h.trial six k
  rw [←eq] at six ⊢
  exact s v lt six

theorem Failure.no_later (f : Failure W q) (h : src q<p) : ¬Earlier p :=
  fun early => early _ h _ f.bad

/-- Appending an image of a smaller source preserves flexibility at
any cut in the old context. -/
theorem Settled.extend (s : Settled X) (piece : Piece X K.length V)
    (lo : 3≤p) (le : p≤K.length) (fl : Flex p K) : Flex p (K++V) := by
  intro d Y i sy ay
  let J := Y.take (K.length+d)
  have len := i.len
  rw [List.length_append] at len
  have jl : J.length=K.length+d := by unfold J;rw [List.length_take];omega
  have b : base<+:J := List.prefix_of_prefix_length_le sy.1.starts (List.take_prefix ..)
    (by change 2≤J.length;omega)
  have tail := i.tailEq
  rw [List.drop_append_of_le_length (by omega),List.map_append] at tail
  have sub : Insert p K d J := by
    have pre := i.pre
    rw [List.take_append_of_le_length (by omega)] at pre
    refine ⟨List.prefix_of_prefix_length_le pre (List.take_prefix ..)
      (by rw [List.length_take];omega),jl,?_⟩
    unfold J
    rw [List.drop_take,tail,List.take_append_of_le_length
      (by simp only [List.length_map,List.length_drop];omega)]
    exact List.take_of_length_le (by simp only [List.length_map,List.length_drop];omega)
  have aj := fl _ _ sub (six_closed.pre sy (List.take_prefix ..) b)
    (by unfold J;rw [List.take_take,min_eq_left (by omega)];exact ay)
  have after := congrArg (List.drop (K.length-(p-1))) tail
  simp only [List.drop_drop] at after
  rw [show p+d-1+(K.length-(p-1))=K.length+d by omega,
    show K.length-(p-1)=((K.drop (p-1)).map (mapRow (sh p d))).length by simp,
    List.drop_left] at after
  have eq : J++V.map (mapRow (sh p d))=Y := by rw [←after];exact List.take_append_drop ..
  apply eq ▸ s.pay (K:=J) (by rw [jl];exact piece.shift lo (by omega) d) aj (by rwa [eq])

/-- Beyond the old context, the entire shifted suffix is a single
smaller piece. No clearance or head requirement. -/
theorem Settled.beyond (s : Settled (o.H++V)) (v : Test o V) (l : Link o V t W q)
    (lt : o.K.length<p) (le : p≤W.length) : Flex p W := by
  intro d Y i sy ay
  have piece := l.interval v lt le i
  have len := i.len
  have := v.ren.baseLen.trans v.ren.le
  have eq : (Y.take (p+d-1)).length=p+d-1 := by rw [List.length_take];omega
  have pay : Piece (o.H++V) (Y.take (p+d-1)).length (Y.drop (p+d-1)) := by rw [eq];exact piece
  simpa using s.pay pay ay (by simpa using sy)

theorem Settled.at_link (s : Settled (o.H++V)) (v : Test o V) (l : Link o V t W q)
    (lo : 3≤p) (le : p≤W.length) (old : p≤o.K.length → Flex p o.K) : Flex p W := by
  rcases le_or_gt p o.K.length with h|h
  · obtain ⟨_,rfl,pc⟩ := l.piece v
    exact s.extend pc lo h (old h)
  exact s.beyond v l h le

/-- Moving to a later cut after an insertion before it just crops
the original piece and translates it. -/
theorem Settled.inner_flex {L D : Pat} {z u : R} {j : ℕ}
    (s : Settled (o.H++B)) (v : Test o B) (l : Link o B t W q)
    (pos : 3≤c) (cut : c≤j) (cross : o.K.length<j) (bound : j≤W.length)
    (i : Insert c W e L)
    (pay : Settled (a.H++D)) (test : Test a D) (next : Link a D z Y u)
    (ctx : a.K=L) : Flex (j+e) Y := by
  have len := i.len
  have h := next.data.1.length_le
  rw [ctx] at h
  apply pay.at_link test next (by omega) (by omega)
  rw [ctx]
  intro _
  have pc := l.shifted_interval v pos cut cross bound i
  intro d R ins six ar
  have shifted := pc.reinsert (p:=j+e) (by omega) (by omega) ins
  have rl := ins.len
  have eq : (R.take (j+e+d-1)).length=j+e+d-1 := by rw [List.length_take];omega
  have payNew : Piece (o.H++B) (R.take (j+e+d-1)).length (R.drop (j+e+d-1)) := by rw [eq];exact shifted
  simpa using s.pay payNew ar (by simpa using six)

theorem Link.source_bound (v : Test o V) (l : Link o V t W q) :
    src q≤o.K.length := by
  rw [l.data.2.1]
  exact v.ren.low (v.supported _ l.1 _
    (src_mem (row_mem v.valid (List.mem_append_right _ l.1)).choose_spec)) l.2.1

/-- The actual failed high copy begins by failing on the context.
This includes copies ending inside that context. -/
theorem Settled.context (s : Settled (o.H++V)) (v : Test o V) (l : Link o V t W q)
    (f : Failure W q) (hi : 3≤hd q) :
    let E := spanRows o.K q
    Six (W++E.map (mapRow (act q))) ∧ ¬A (W++E.map (mapRow (act q))) := by
  have le := l.source_bound v
  rw [src,if_neg (by omega)] at le
  obtain ⟨D,eq,_⟩ := l.piece v
  intro E
  by_cases up : o.K.length<cutHi q
  · have same : E=o.K.drop (cutLo q-1) := List.take_of_length_le (by rw [List.length_drop];omega)
    rw [same]
    obtain ⟨six,bad|⟨_,_,_,trial,out,no⟩⟩ := fork_copy f hi v l le up
    · exact ⟨six,bad⟩
    apply False.elim
    apply no
    apply (trial_iff trial).mpr
    obtain ⟨_,test,_,rfl',down,_⟩ := trial
    rw [←rfl'] at out ⊢
    exact s test down out
  have same : spanRows W q=E := by
    rw [eq,spanRows,List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop];omega)]
    rfl
  obtain ⟨_,six,no⟩ := f.copy hi
  rw [same] at six no
  exact ⟨six,no⟩

/-- For a low head or a triple it is the *old context itself*
that must fail an insertion at this cut. -/
theorem Settled.simple (s : Settled (o.H++V)) (v : Test o V) (l : Link o V t W q)
    (f : Failure W q) (kind : hd q=src q ∨ hd q<3) : ¬Flex (src q) o.K := by
  have lo : 3≤src q := by
    by_contra! h
    exact no_base_exit (by omega : src q≤2) f.bad
  have le := (l.source_bound v).trans l.data.1.length_le
  exact fun fl => (s.at_link v l lo le (fun _=>fl)).simple lo rfl kind f

/-- The earlier source need not be minimal if its retained suffix is
already a piece that can be paid for independently. -/
theorem Settled.exclude (s : Settled (o.H++V)) (v : Test o V) (l : Link o V t W q)
    (f : Failure W q) (old : Settled X)
    (pc : Piece X (src q-1) (o.K.drop (src q-1))) : False := by
  have lo : 3≤src q := by
    by_contra! h
    exact no_base_exit (by omega : src q≤2) f.bad
  have le := l.source_bound v
  by_cases hi : 3≤hd q
  · have se : src q=cutLo q := if_neg (by omega)
    rw [se] at pc le lo
    obtain ⟨six,no⟩ := s.context v l f hi
    have sub : spanRows o.K q ⊆ spanRows W q := by
      obtain ⟨D,h⟩ := l.data.1
      rw [←h,spanRows,spanRows,List.drop_append_of_le_length (by omega)]
      apply List.IsPrefix.subset
      exact List.prefix_of_prefix_length_le ((List.take_prefix ..).trans (List.prefix_append ..))
        (List.take_prefix ..) (by simp only [List.length_take,List.length_append];omega)
    exact no (old.pay ((pc.take _).map (act_ren (rowAt_last f.six.1) hi)
      (fun _ m=>(bad_fit f.six.1 f.pre f.start f.fail hi).dom _ (sub m))) f.start six)
  apply s.simple v l f (.inr (by omega))
  intro d R i sr ar
  have shifted := pc.reinsert (p:=src q) (by omega) le i
  have rl := i.len
  have eq : (R.take (src q+d-1)).length=src q+d-1 := by rw [List.length_take];omega
  have pay : Piece X (R.take (src q+d-1)).length (R.drop (src q+d-1)) := by rw [eq];exact shifted
  simpa using old.pay pay ar (by simpa using sr)

/-- Either input can serve as the smaller-source bound, including for
low exits and for a span ending before the end of the context. -/
theorem Failure.two_bounds (f : Failure W q) (v : Test o V) (l : Link o V t W q)
    (pc : Piece X (src q-1) (o.K.drop (src q-1))) :
    ∃ a D, Test a D ∧ Six (a.out D) ∧ ¬A (a.out D) ∧
      (TransGen (StepR rawStep) (a.H++D) X ∨
       TransGen (StepR rawStep) (a.H++D) (o.H++V)) := by
  by_contra no
  have s : Settled (o.H++V) :=
    fun {_ _} test down six => Classical.byContradiction fun fail =>
      no ⟨_,_,test,six,fail,.inr down⟩
  have old : Settled X :=
    fun {_ _} test down six => Classical.byContradiction fun fail =>
      no ⟨_,_,test,six,fail,.inl down⟩
  exact s.exclude v l f old pc

/-- In the inner step the second bound is the actual relocated input,
itself a strict descendant of W. No next Earlier, high head or Flex. -/
theorem Failure.inner_descent (f : Failure W q) (hi : 3≤hd q)
    (size : q.1.length=6) (early : Earlier c) (head : hd q≤c)
    (low : c<cutLo q) (flex : Flex (cutLo q) W)
    (v : Test o B) (l : Link o B t W q) (up : o.K.length<cutHi q) :
    ∃ j e L D z Y u, cutHi q≤j ∧ j≤W.length ∧
      Insert (cutLo q) W e L ∧
      let a := relocate (copyOp W q) (cutLo q) e L
      Test a D ∧ Link a D z Y u ∧ src u=j+e ∧ Failure Y u ∧
      TransGen (StepR rawStep) (a.H++D) W ∧
      ∃ b C, Test b C ∧ Six (b.out C) ∧ ¬A (b.out C) ∧
        (TransGen (StepR rawStep) (b.H++C) (o.H++B) ∨
         TransGen (StepR rawStep) (b.H++C) (a.H++D)) := by
  obtain ⟨j,e,L,D,z,Y,u,_,bound,le,i,test,_,next,eq,_,_,_,_,_,_,bad,pc,lt,_⟩ :=
    f.inner_sources hi size early head low flex v l up
  rw [←eq] at pc
  exact ⟨j,e,L,D,z,Y,u,bound,le,i,test,next,eq,bad,lt,bad.two_bounds test next pc⟩

/-- Test just the context contribution at a direct external exit. The
input before the terminal is paid in every reattachment, by Settled.
There is no obligation for a deletion or for an internal exit. -/
def ContextTest : Prop :=
  ∀ (o : Op) (B : Pat) (t : R), Test o (B++[t]) → Settled (o.H++(B++[t])) →
    src t≤o.H.length → Six (o.out (B++[t])) → A (o.out B) →
    let q := mapRow o.f t
    (hd q<3 → Flex (src q) o.K) ∧
    (3≤hd q → Six (o.out B++(spanRows o.K q).map (mapRow (act q))) →
      A (o.out B++(spanRows o.K q).map (mapRow (act q))))

theorem ContextTest.pays (h : ContextTest) (v : Test o V) (six : Six (o.out V)) :
    A (o.out V) := by
  suffices ∀ X, Acc (TransGen (StepR rawStep)) X →
      ∀ {a : Op} {D : Pat}, a.H++D=X → Test a D → Six (a.out D) → A (a.out D) from
    this _ (acc_transGen_iff.mpr v.ranked) rfl v six
  intro X acc
  induction acc with
  | intro X _ ih =>
    intro a D eq test out
    subst X
    have s : Settled (a.H++D) := fun {_ _} v lt six => ih _ lt rfl v six
    by_contra no
    obtain ⟨B,t,rfl,l,f⟩ := direct test out no (E:=fun _ _ _=>True)
      ⟨test.supported,by intros;trivial⟩ (by
        intro U lt x g m u
        have rank := acc_transGen_iff.mp ((acc_transGen_iff.mpr test.ranked).inv lt)
        exact s (o:={a with accept:=fun _=>True}) (V:=U)
          ⟨test.ren,test.left,test.right,test.start,trivial,m.1,x,g,rank,u.1,u.2.1⟩ lt u)
    obtain ⟨low,high⟩ := h a B t test s l.2.1 out f.start
    rcases lt_or_ge (hd (mapRow a.f t)) 3 with sm|big
    · exact s.simple test l f (.inr sm) (low sm)
    obtain ⟨six',fail⟩ := s.context test l f big
    exact fail (high big six')

theorem context_iff : LateClosure Six ↔ ContextTest := by
  constructor
  · intro h o B t _ _ _ _ _ q
    have all (P : Pat) (s : Six P) : A P :=
      (ranked_iff_acc s.1).mp ((clean_iff_lateClosure six_closed).mpr h _ s.1 s.2.1 s)
    exact ⟨fun _ _ _ _ s _=>all _ s,fun _=>all _⟩
  intro h W q pre valid _ six hi _ _ rank
  apply (ranked_iff_acc valid).mpr
  by_contra no
  have f : Failure W q := ⟨pre,six,(ranked_iff_acc pre).mp rank,no⟩
  obtain ⟨v,s,n⟩ := f.copy hi
  exact n (h.pays v s)

#print axioms Settled.pay
#print axioms Failure.no_later
#print axioms Settled.extend
#print axioms Settled.beyond
#print axioms Settled.at_link
#print axioms Settled.inner_flex
#print axioms Link.source_bound
#print axioms Settled.context
#print axioms Settled.simple
#print axioms Settled.exclude
#print axioms Failure.two_bounds
#print axioms Failure.inner_descent
#print axioms ContextTest.pays
#print axioms context_iff
end LogicUnity.Lanes.AstraA8.Transform
