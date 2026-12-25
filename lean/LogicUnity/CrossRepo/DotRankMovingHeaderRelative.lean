import LogicUnity.CrossRepo.DotRankMovingHeaderPair

/-! A relative interval can be replayed after every compatible outer
movable block.  It need not be independently movable at its own first
address.  This is an extension of the ordinary parent-test construction:
the interval's source is an internal mark, not the outer block's head. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.DotRankWidthFiveReplay

variable {w : World} {x y z : w.Ctx} {D S E : Pat} {b c h i : ℕ} {f g : ℕ→ℕ}

def DotRelative (w:World) (x:w.Ctx) (b c h:ℕ) (S:Pat) : Prop :=
  0<S.length ∧ ∀ y f,w.mor x y f→Tail h f→
    w.top y<f b→f b<f c→f c<f h→∀ D:Pat,
    Block w y (f b) (f c) D→f c+D.length=f h→
    Block w y (f b) (f c) (D++tr f S)

theorem DotRelative.map (q:DotRelative w x b c h S)
    (m:w.mor x y f) (t:Tail h f) :
    DotRelative w y (f b) (f c) (f h) (tr f S) := by
  refine ⟨by rw [tr_len];exact q.1,fun z g p u a e k D d pin=>?_⟩
  rw [tr_comp]
  exact q.2 z (g∘f) (w.comp m p) (t.comp u) a e k D d pin

theorem DotRelative.here (q:DotRelative w x b c h S)
    (hb:w.top x<b) (bc:b<c) (ch:c<h)
    (d:Block w x b c D) (pin:c+D.length=h) :
    Block w x b c (D++S) := by
  simpa using q.2 x id (w.fix (fun _ _=>rfl)) ⟨le_rfl,by simp⟩ hb bc ch D d pin

def DotRelativeTest (w:World) : Check w := fun x h i E =>
  ∀ b c S D,w.top x<b→b<c→c<h→h+S.length=i→c+D.length=h→
    DotRelative w x b c h S→Block w x b c D→
    Red w x b c (D++S++E)

/-- Attach an arbitrary movable child at an internal *relative* mark.
The child does not require the parent interval itself to be a Block
at that mark.  It only requires replayability relative to the outer
block. -/
theorem dot_relative_join (q:DotRelative w x b c h S)
    (r:Moves w (DotRelativeTest w) x h i E) (ad:h+S.length=i) :
    DotRelative w x b c h (S++E) := by
  have hp:=q.1
  refine ⟨by simp;omega,fun y f m t hb bc ch D d pin=>?_⟩
  have fi:f i=f h+S.length:=by rw [←ad,t.add]
  have hi:f h<f i:=by omega
  have rel:Map w x y h i f:=⟨t.after (by omega),m,by omega,hi⟩
  have q':DotRelative w y (f b) (f c) (f h) (tr f S):=q.map m t
  have mr:=r.map rel
  have outer:=q'.here hb bc ch d pin
  rw [tr_add,←List.append_assoc]
  refine ⟨by simp;have :=d.1;omega,fun z g a=>?_⟩
  have gh:f c≤f h:=ch.le
  have gi:f c≤f i:=by omega
  have t':Tail (f h) g:=a.toTail.after gh
  have h':g (f c)<g (f h):=by
    rw [a.up _ gh];have :=a.le;omega
  have i':g (f h)<g (f i):=by
    rw [a.up _ gh,a.up _ gi];omega
  have rel':Map w y z (f h) (f i) g:=⟨a.toTail.after gi,a.rel,by have :=a.pos;have :=a.lt;omega,i'⟩
  have qs:=q'.map a.rel t'
  have ed:g (f c)+(tr g D).length=g (f h):=by rw [tr_len,←pin,a.add]
  have es:g (f h)+(tr g (tr f S)).length=g (f i):=by rw [tr_len,tr_len,fi,t'.add]
  rw [tr_add,tr_add]
  refine ⟨(mr.map rel').avoid (by have :=a.pos;have :=a.lt;omega) i'
      (by simpa only [tr_add] using (outer.2 _ _ a).1) h'.le (free_above a.pos _),?_⟩
  exact (mr.2 _ _ rel').2 _ _ _ _ a.pos a.lt h' es ed qs (d.map a)

/-- Arbitrarily many translated copies of a child can be attached
at the same internal mark, not just one. -/
theorem dot_relative_joinMany (q:DotRelative w x b c h S)
    (r:Moves w (DotRelativeTest w) x h i E) (ad:h+S.length=i)
    (hh:w.top x<h) (n:ℕ) :
    DotRelative w x b c h (S++copies i E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact dot_relative_join ih (r.slide hh (by have :=q.1;omega) _)
      (by rw [List.length_append,copies_len];omega)

/-- Before entering a child, repeated calls to the relative interval
are already actual outer blocks. -/
theorem dot_relative_repeat (q:DotRelative w x b c h S)
    (hb:w.top x<b) (bc:b<c) (ch:c<h) (d:Block w x b c D)
    (pin:c+D.length=h) (n:ℕ) : Block w x b c (D++copies h S n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using d
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    have lo:∀ u,u≤w.top x→sh h (S.length*n) u=u:=fun u hu=>if_pos (by omega)
    have h0:sh h (S.length*n) b=b:=if_pos (by omega)
    have h1:sh h (S.length*n) c=c:=if_pos ch
    have h2:sh h (S.length*n) h=h+S.length*n:=if_neg (by omega)
    have step:=q.2 x (sh h (S.length*n)) (w.fix lo) (Tail.shift _ _)
    rw [h0,h1,h2] at step
    exact step hb bc (by omega) _ ih (by rw [List.length_append,copies_len];omega)

theorem dot_relative_rules (per:Persistent w) : Rules w (DotRelativeTest w) := by
  constructor
  · intro x h i b c S D hb bc ch ad pin q d
    apply Red.step
    intro U ctx l v s
    have hi':(U++D).length+1=h:=by rw [List.length_append];omega
    have br:=read (i:=i) (D:=S) (by have :=w.high x;omega) hi'
      (by simpa only [List.append_assoc] using v)
    apply single _ (by simpa only [List.append_assoc] using br)
    intro m
    refine ⟨D++copies h S (2^(m+1)),?_,dot_relative_repeat q hb bc ch d pin _⟩
    simp only [List.append_assoc]
  · intro x h i E e b c S D hb bc ch ad pin q d
    apply Red.step
    intro U ctx l v s
    have loc:(U++D++S).length+1=i:=by simp only [List.length_append];omega
    obtain ⟨P,br,a⟩:=e (U++D++S)
      (per _ _ _ ctx ((List.prefix_append U D).trans (List.prefix_append ..))) loc
      (by simpa only [List.append_assoc] using v) (by simpa only [List.append_assoc] using s)
    apply single _ (by simpa only [List.append_assoc] using br)
    intro m
    obtain ⟨F,n,out,mv⟩:=a m
    have ready:=dot_relative_joinMany q mv ad (by omega) (n+1)
    exact ⟨D++(S++copies i F (n+1)),by rw [out];simp only [List.append_assoc],
      ready.here hb bc ch d pin⟩

/-- Every actual block may be attached after a relatively replayable
interval with no assumption that the interval itself is a block at
the child source. -/
theorem dot_relative_child (per:Persistent w) (q:DotRelative w x b c h S)
    (r:Block w x h i E) (ad:h+S.length=i) :
    DotRelative w x b c h (S++E) :=
  dot_relative_join q ⟨r.1,fun _ _ a=>⟨(r.2 _ _ a).1,(r.2 _ _ a).2 _ (dot_relative_rules per)⟩⟩ ad

theorem dot_relative_pair (per:Persistent w) :
    DotRelative w x b c h [Stages.pair b c h] := by
  refine ⟨by simp,fun y f m t hb bc ch D d pin=>?_⟩
  rw [show tr f [Stages.pair b c h]=[Stages.pair (f b) (f c) (f h)] by
    simp [tr,mapRow,Stages.pair,t.add]]
  exact dot_block_pair per d pin

#print axioms dot_relative_join
#print axioms dot_relative_repeat
#print axioms dot_relative_rules
#print axioms dot_relative_child
#print axioms dot_relative_pair
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
