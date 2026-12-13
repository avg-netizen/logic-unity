import LogicUnity.Lanes.AstraA7.OrbitTwo

/-! A reflected history can start from a balanced
face rather than a literal pair. We substitute into
an arbitrary world projected from the marked one,
then sample that receiving world again. The proof
does not replace it by the original saved context. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c i j k : ℕ} {D S U V : Pat} {f : ℕ→ℕ}
variable {l o : Site} {w : World} {z : w.Ctx}

def AnchorHead (l : Site) (S : Pat) : Prop :=
  ∃ r T,S=r::T ∧ fromEnd r.1 3=l.b

structure AnchorSound (l : Site) (S : Pat) : Prop where
  anchor : AnchorHead l S
  safe : Clear l.h l.b S
  high : ∀ t∈S,suitable t.1=true → l.c ≤ gapHi t
  ready : Ready l S

def AnchorRich (l : Site) (S : Pat) : Prop :=
  ∀ o f,Across l o f → Tail l.c f → AnchorSound o (tr f S)

theorem AnchorRich.get (q : AnchorRich l S) : AnchorSound l S := by
  simpa using q l id (Across.fixed _ (fun _ _=>rfl)) ⟨le_rfl,by simp⟩

theorem AnchorRich.map (q : AnchorRich l S) (p : Across l o f) (t : Tail l.c f) :
    AnchorRich o (tr f S) := by
  intro m g v a
  rw [tr_comp]
  rw [←p.c] at a
  exact q _ _ (p.comp v) (t.comp a)

theorem Rich.anchor (q : Rich l S) : AnchorRich l S := by
  intro o f a t
  have d := q o f a t
  obtain ⟨T,eq⟩ := d.head
  exact ⟨⟨Stages.pair o.h o.b o.c,T,eq.symm,rfl⟩,d.safe,d.high,d.ready⟩

theorem AnchorRich.pos (q : AnchorRich l S) : 0<S.length := by
  obtain ⟨r,T,eq,_⟩ := q.get.anchor
  rw [eq]
  simp

theorem AnchorRich.stem {z : Deck} (q : AnchorRich (.up z) S) : Stem z.M.world z.x z.h z.b z.c S := by
  refine ⟨q.pos,fun y f a D eq d=>?_⟩
  let e : Deck := ⟨z.M,y,f z.h,f z.b,f z.c,a.pos,a.lt,a.bc⟩
  have r := q (.up e) f ⟨⟨y,a.rel,View.refl _ _⟩,rfl,rfl,rfl⟩ a.toTail
  refine ⟨?_,r.ready D eq d⟩
  intro t ht
  exact (List.mem_append.mp ht).elim ((d.get a.pos a.lt).1 t) (r.safe t)

def AnchorMark.real (x : Mark) (W : Pat) :=
  ∃ V S,x.site.real V ∧ V.length+1=x.site.c ∧ x.site.c+S.length=x.aim ∧
    AnchorRich x.site S ∧ V++S <+: W

def anchorMarked : World :=
  { marked with real := AnchorMark.real }

theorem anchorMarked_per : Persistent anchorMarked := by
  rintro x U V ⟨Y,S,r,a,b,q,p⟩ u
  exact ⟨Y,S,r,a,b,q,p.trans u⟩

theorem anchor_mark_view (x : Mark) : View arena x.site anchorMarked x := by
  refine ⟨fun l (y : Mark)=>l=y.site,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ y rfl
    change Mark at y
    exact y.lt.le
  · rintro _ _ _ rfl ⟨_,_,r,_,_,_,p⟩
    exact arena_per _ _ _ r ((List.prefix_append ..).trans p)
  rintro _ _ z _ rfl a
  change Mark at z
  exact ⟨z.site,a.1,rfl⟩

variable {x : Mark}

/-- The new receiver is sampled in the *projected
world*, not in the old anchor world. The sample can
therefore contain another already reflected face. -/
theorem anchor_reflected_replay (per : Persistent w) (view : View anchorMarked x w z)
    (q : AnchorRich x.site S) (hi : x.aim < i) (ij : i < j)
    (block : Block w z i j D) (cut : j+D.length=k) :
    Block w z i j (D++tr (substAt x.site i j k) S) := by
  have jk : j < k := by have := block.1;omega
  refine ⟨by simp;have := block.1;omega,fun z' f a=>?_⟩
  obtain ⟨y,move,newView⟩ := view.back a.rel
  change Mark at y
  have u : y.aim < f i := newView.size.trans_lt a.pos
  have v := a.lt
  have fk : f j < f k := (a.inner jk).lt
  let e : Deck := ⟨sample per z',[],f i,f j,f k,a.pos,v,fk⟩
  have r : Across x.site y.site f := move.1
  have m := save_map r (x.lt.trans hi) ij (y.lt.trans u) v a.toTail jk
  have proj : View arena y.site e.M.world e.x :=
    (anchor_mark_view y).trans (newView.trans (visit_view per z' []))
  have prev : Prior x.site (.up e) (f ∘ substAt x.site i j k) := by
    generalize x.site=l at r ⊢
    cases l with
    | start => trivial
    | up d =>
      obtain ⟨g,t,b⟩ := (prior_view d).back (y':=y.site) (f:=f) (show arena.mor (Site.up d) y.site f from r)
      have z : d.M.mor d.x d.x (substAt (.up d) i j k) :=
        d.M.fix fun _ h=>if_pos (h.trans_lt d.hh)
      exact ⟨g,d.M.comp z t,b.trans proj⟩
  have p : AnchorSound (.up e) (tr (f ∘ substAt x.site i j k) S) :=
    q _ _ ⟨prev,m.1.h,m.1.b,m.1.c⟩ m.2
  rw [tr_add,tr_comp]
  constructor
  · intro t ht
    exact (List.mem_append.mp ht).elim ((block.2 z' f a).1 t) (p.safe t)
  apply reflect_red per z'
  exact p.ready _ (show f j+(tr f D).length=f k by rw [tr_len,←a.add,cut])
    ((visit_view per z' []).block (block.map a))

/-- A balanced eight-entry face remains a stem in
every world it projects into, even when that world
has already saved other reflected faces. -/
theorem anchor_reflected_face (per : Persistent w) (view : View anchorMarked x w z) (i j k) :
    Stem w z i j k [faceRow x.site x.aim i j k] := by
  refine ⟨by simp,fun z' f a D eq block=>?_⟩
  obtain ⟨y,move,newView⟩ := view.back a.rel
  change Mark at y
  have r : Across x.site y.site f := move.1
  have h : f x.aim=y.aim := move.2
  have hi : y.aim < f i := newView.size.trans_lt a.pos
  have ij := a.lt
  have jk := a.bc
  have hc := y.lt
  obtain ⟨hb,bc,lo⟩ := y.site.ord
  rw [show tr f [faceRow x.site x.aim i j k]=[faceRow y.site y.aim (f i) (f j) (f k)] by
    simp [tr,faceRow,mapRow,r.h,r.b,r.c,h,a.add]]
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with u|u
    · exact (block.get a.pos ij).1 t u
    obtain rfl := List.mem_singleton.mp u
    simp [faceRow,suitable];omega
  apply Red.step
  intro U ctx sz v s
  obtain ⟨V,S,_,ad,len,q,p⟩ := newView.real ctx
  rw [←List.append_assoc] at v s
  let t := faceRow y.site y.aim (f i) (f j) (f k)
  have size : 2≤(U++D).length := by rw [List.length_append];omega
  by_cases cp : copied (U++D++[t])=none
  · have ca : Raw.case (U++D++[t])=.del := by
      rw [Raw.case,if_neg (by rw [List.length_append,List.length_singleton];omega),if_pos cp]
    have e : StepR rawStep (U++D) (U++D++[t]) := ⟨0,by rw [rawStep,ca];simp⟩
    apply single (fun _=>U++D) _ (fun _=>⟨_,rfl,block⟩)
    rw [←List.append_assoc]
    refine ⟨fun _=>.single e,?_⟩
    rw [forall_const]
    refine ⟨RawLiteralReach.Reaches.ranked (.single e),?_⟩
    rintro ⟨α,b⟩
    exact ⟨α,.del ca (by simpa using b)⟩
  have w := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) size)
    (List.prefix_append ..)
  have ca := can_move (rowAt_last v) lo w cp
  have a' : Double y.site y.aim (f i) (f j) (f k) t := .inr ⟨hi,rfl⟩
  -- The geometric Double call uses only the Clear/high information
  -- of the old prefix. The stronger semantic seed supplies those
  -- fields and then pays the shifted child in the projected world.
  have ma := a'.call_of_high hc ij jk q.get.high ad len (p.trans (List.prefix_append ..)) v s ca
  exact single _ ⟨fun _=>.single ⟨0,by erw [←List.append_assoc,rawStep,ca];exact ma⟩,
    by rw [←List.append_assoc,forall_const];exact transRank ca ma⟩ fun _=>⟨_,List.append_assoc ..,
      anchor_reflected_replay per newView q hi ij block eq⟩

/-- Use a balanced face as the leading row of a
new saved site. A second use of this theorem may
take place in a world whose own measured prefix
already started from such a face. -/
theorem anchor_rich_from_projected_face (per : Persistent w) (x : Mark)
    (prior : View anchorMarked x w z) (hi : w.top z < i) (ij : i < j) (jk : j < k) :
    let e : Deck := ⟨sample per z,[],i,j,k,hi,ij,jk⟩
    AnchorRich (.up e) [faceRow x.site x.aim i j k] := by
  intro e o f a t
  cases o with
  | start => exact False.elim a.prev
  | up d =>
    obtain ⟨p,prev,proj⟩ := a.prev
    have mv : w.mor z (visit w z p) f := prev
    obtain ⟨y,move,newView⟩ := prior.back mv
    have across : Across x.site y.site f := move.1
    have aim : f x.aim=y.aim := move.2
    have translated : tr f [faceRow x.site x.aim i j k]=
      [faceRow y.site y.aim d.h d.b d.c] := by
      have fh : f i=d.h := a.h
      have fb : f j=d.b := a.b
      have fc : f k=d.c := a.c
      have fn := (show Tail k f from t).add 1
      simp [tr,faceRow,mapRow,across.h,across.b,across.c,aim,fh,fb,fc,fn]
    have view : View anchorMarked y d.M.world d.x := newView.trans ((visit_view per z p).trans proj)
    rw [translated]
    refine ⟨⟨_,[],rfl,rfl⟩,?_,?_,?_⟩
    · intro t mt
      obtain rfl := List.mem_singleton.mp mt
      have top : y.aim < d.h := view.size.trans_lt d.hh
      have below : y.site.c < d.h := y.lt.trans top
      obtain ⟨hb,bc,_⟩ := y.site.ord
      have db := d.hb
      have dc := d.bc
      constructor
      · change ∀ x∈[y.site.h,y.site.b,y.site.c,y.aim,d.h,d.b,d.c,d.c+1],x≤d.h ∨ d.b≤x
        intro x mx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
        rcases mx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · simp [faceRow,suitable]
    · intro t mt su
      obtain rfl := List.mem_singleton.mp mt
      simp [faceRow,suitable] at su
    · intro D cut block
      have stem := anchor_reflected_face (w:=d.M.world) (z:=d.x) d.M.per view d.h d.b d.c
      exact ((stem.get block cut).get d.hh d.hb).2


theorem anchor_rich_from_mark_face (x : Mark) (hi : x.aim < i) (ij : i < j) (jk : j < k) :
    let e : Deck := ⟨sample anchorMarked_per x,[],i,j,k,hi,ij,jk⟩
    AnchorRich (.up e) [faceRow x.site x.aim i j k] :=
  anchor_rich_from_projected_face anchorMarked_per x (View.refl _ _) hi ij jk

open RawStableCopy
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 finish_last)
variable {a jb c' n : ℕ}

/-- The genuine root/pair completion consults only
the predecessor at the saved owner. It does not
require a literal W4 there. -/
theorem pair_complete_using_predecessor {P : Pat}
    (pred : predecessor P c'=jb) (bc : jb<c') (ci : c' < i) (lo : 2≤c') (e : P.length+1=i) :
    let U := P++[w5 a jb c' i]
    fullcomp (U++[w5 a jb i (i+1)]) (U.length+1) =
      AstraA9.frame P a jb c' i++[w7 a jb c' i] := by
  let U := P++[w5 a jb c' i]
  let V := U++[w5 a jb i (i+1)]
  have size : U.length=i := by simp [U,e]
  have atI : V.getD (i-1) ([],0)=w5 a jb c' i := by
    simp [V,U,List.getD_eq_getElem?_getD,show i-1=P.length by omega]
  have prev : predecessor V c'=jb := by
    unfold V U predecessor at *
    rw [List.getD_append _ _ _ _ (by simp;omega),List.getD_append _ _ _ _ (by omega),pred]
  have chain : chainXs V jb i i=[i,c',jb] := by
    rw [chain_head V (bc.trans ci)]
    have h : predecessor V i=c' := by unfold predecessor; rw [atI]; rfl
    rw [h,show i-1=i-2+1 by omega,chainXs,if_pos bc]
    change i::c'::chainXs V jb (i-2) (predecessor V c') = _
    rw [prev,chainXs_stop V (lt_irrefl jb)]
  have last : V[U.length]?=some (w5 a jb i (i+1)) := by simp [V]
  change fullcomp V (U.length+1)=_
  simp only [fullcomp,Nat.add_sub_cancel,last]
  change comp V (U.length+1) ((chainXs V jb i i).drop 1).dropLast=_
  rw [chain]
  change comp V (U.length+1) [c']=_
  simp only [comp,Nat.add_sub_cancel,last,List.insertionSort]
  have tk : V.take U.length=U := by simp [V]
  have dr : V.drop (U.length+1)=[] := by simp [V]
  rw [tk,dr,size]
  simp only [List.map_nil,List.append_nil]
  rfl

theorem AnchorHead.predecessor {V : Pat} (seed : AnchorHead l S) (pin : V.length+1=l.c) :
    predecessor (V++S) l.c=l.b := by
  obtain ⟨r,T,eq,head⟩ := seed
  rw [eq]
  unfold RawBLPWellFormed.predecessor
  rw [←pin,Nat.add_sub_cancel,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,List.getD_cons_zero]
  exact head

/-- The first operational use of a reflected
anchor: the literal root/pair rule completes
exactly as before at a face site with the right
predecessor, for an arbitrary realizing prefix. -/
theorem anchor_pair_M {V : Pat} (q : AnchorRich l S)
    (pin : V.length+1=l.c) (atRoot : (V++S).length+1=i) (late : l.c < i)
    (v : Valid ((V++S)++[w5 l.h l.b l.c i]++[w4 l.c i (i+1)]))
    (st : Stable ((V++S)++[w5 l.h l.b l.c i])) :
    M ((V++S)++[w5 l.h l.b l.c i]++[w4 l.c i (i+1)])=
      some (AstraA9.frame (V++S) l.h l.b l.c i++[w7 l.h l.b l.c i]) := by
  obtain ⟨hb,bc,lo⟩ := l.ord
  have cp := pair_copy hb bc late lo atRoot
  have done := pair_complete_using_predecessor (q.get.anchor.predecessor pin) bc late lo atRoot (a:=l.h)
  have run := finish_last st cp (by simp [suitable,w5])
    (B:=[w6 l.h l.b l.c i (i+1),w7 l.h l.b l.c i])
    (by erw [done,AstraA9.frame,List.append_assoc (_++[_])];rfl)
  unfold AstraA9.frame
  rw [List.append_assoc ((V++S)++[w5 l.h l.b l.c i]) [w6 l.h l.b l.c i (i+1)] [w7 l.h l.b l.c i]]
  exact run

theorem AnchorRich.replay (q : AnchorRich l S) (hi : l.c< i) (ij : i<j)
    (z : Block arena l i j D) (cut : j+D.length=k) :
    Block arena l i j (D++tr (substAt l i j k) S) := by
  have jk : j<k := by have := z.1;omega
  refine ⟨by simp;have := z.1;omega,fun o f a=>?_⟩
  change Site at o
  have u : o.c<f i := a.pos
  have v := a.lt
  have fk : f j<f k := (a.inner jk).lt
  let e := save o u v fk
  have m := save_map (show Across l o f from a.rel) hi ij u v a.toTail jk
  have p : AnchorSound (.up e) (tr (f ∘ substAt l i j k) S) := q _ _ m.1 m.2
  rw [tr_add,tr_comp]
  constructor
  · intro t ht
    exact (List.mem_append.mp ht).elim ((z.2 o f a).1 t) (p.safe t)
  apply reflect_red arena_per o
  exact p.ready _ (show f j+(tr f D).length=f k by rw [tr_len,←a.add,cut])
    ((visit_view arena_per o []).block (z.map a))

#print axioms anchor_reflected_replay
#print axioms anchor_reflected_face
#print axioms anchor_rich_from_mark_face
#print axioms anchor_rich_from_projected_face
#print axioms anchor_pair_M
#print axioms AnchorRich.replay
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
