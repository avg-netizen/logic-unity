import LogicUnity.Lanes.AstraA7.ParamChild
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {w : World} {x y z : w.Ctx}

structure Over (w : World) (x y : w.Ctx) (h b c : ℕ) (f : ℕ → ℕ) : Prop extends Move c f where
  rel : w.mor x y f
  pos : w.top y<f h
  lt : f h<f b
  bc : f b<f c

theorem Over.comp (a : Over w x y h b c f) (r : Over w y z (f h) (f b) (f c) g) :
    Over w x z h b c (g ∘ f) :=
  ⟨a.toMove.comp r.toMove,w.comp a.rel r.rel,r.pos,r.lt,r.bc⟩

theorem Over.inner (a : Over w x y h b c f) (ci : c< i) : Map w x y c i f :=
  Map.inner (h:=b) ⟨a.toMove,a.rel,a.pos.trans a.lt,a.bc⟩ ci

theorem Map.over (a : Map w x y h b f) (bc : b<c) : Over w x y h b c f :=
  ⟨a.after bc.le,a.rel,a.pos,a.lt,(a.inner bc).lt⟩

def Stem (w : World) (x : w.Ctx) (h b c : ℕ) (S : Pat) :=
  0<S.length ∧ ∀ y f,Over w x y h b c f → ∀ D : Pat,
    f b+D.length=f c → Block w y (f h) (f b) D →
    Clear (f h) (f b) (D++tr f S) ∧ Red w y (f h) (f b) (D++tr f S)

theorem Stem.map (q : Stem w x h b c S) (a : Over w x y h b c f) :
    Stem w y (f h) (f b) (f c) (tr f S) :=
  ⟨by simpa using q.1,fun z g k=>by rw [tr_comp];exact q.2 _ _ (a.comp k)⟩

theorem Stem.get (q : Stem w x h b c S) (u : Block w x h b D) (ad : b+D.length=c) :
    Block w x h b (D++S) := by
  have p := u.1
  refine ⟨by simp;omega,fun y f a=>?_⟩
  rw [tr_add]
  exact q.2 _ _ (a.over (by omega)) _ (by rw [tr_len,←a.add,ad]) (u.map a)

theorem Stem.iterate (q : Stem w x h b c S) (u : Block w x h b D) (ad : b+D.length=c)
    (hh : w.top x<h) (hb : h<b) (n) : Block w x h b (D++copies c S n) := by
  have bc : b<c := by have := u.1;omega
  induction n with
  | zero => simpa [RawTransientClosure.copies] using u
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    have a : Over w x x h b c (sh c (S.length*n)) :=
      ⟨Move.shift (by have := w.high x;omega) _,w.fix (fun _ _=>if_pos (by omega)),
        by simp [sh,hb.trans bc,hh],by simp [sh,hb.trans bc,bc,hb],by simp [sh,bc];omega⟩
    have r := q.map a
    simp only [sh,if_pos (hb.trans bc),if_pos bc,lt_self_iff_false,if_false] at r
    exact r.get ih (by rw [List.length_append,copies_len];omega)

def AtStem (w : World) : Check w := fun x c i E =>
  ∀ h b (D S : Pat),w.top x<h → h<b → b+D.length=c → c+S.length=i →
  Block w x h b D → Stem w x h b c S → Red w x h b (D++S++E)

theorem Stem.extend (q : Stem w x h b c S) (r : Moves w (AtStem w) x c i E)
    (ad : c+S.length=i) : Stem w x h b c (S++E) := by
  have p := q.1
  refine ⟨by simp;omega,fun y f a D eq z=>?_⟩
  rw [tr_add,←List.append_assoc]
  have k := r.map (a.inner (by omega))
  have l : f c+(tr f S).length=f i := by rw [tr_len,←a.add,ad]
  have hi := (a.pos.trans a.lt).trans a.bc
  have ci := (a.inner (by omega : c< i)).lt
  exact ⟨k.avoid hi ci (q.2 _ _ a _ eq z).1 a.bc.le (free_above a.pos _),
    (k.get hi ci).2 _ _ _ _ a.pos a.lt eq l z (q.map a)⟩

theorem Stem.many (q : Stem w x h b c S) (r : Moves w (AtStem w) x c i E)
    (ad : c+S.length=i) (hc : w.top x<c) (n) : Stem w x h b c (S++copies i E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend (r.slide hc (by have := q.1;omega) _) (by rw [List.length_append,copies_len];omega)

theorem stem_rules (per : Persistent w) : Rules w (AtStem w) := by
  constructor
  · intro x c i h b D S hh hb bc ci z t
    have := z.1
    have := w.high x
    apply Red.step
    intro U _ ad v _
    have u := read (D:=S) (U:=U++D) (i:=i) (by omega : 3<c)
      (by rw [List.length_append];omega) (by simpa only [List.append_assoc] using v)
    apply single _ (by simpa only [List.append_assoc] using u)
    exact fun m=>⟨_,rfl,t.iterate z bc hh hb _⟩
  intro x c i E e h b D S hh hb bc ci z t
  have := z.1
  apply Red.step
  intro U ctx ad v s
  rw [←List.append_assoc] at v s
  obtain ⟨p,u,r⟩ := e (U++(D++S)) (per _ _ _ ctx (List.prefix_append ..))
    (by simp only [List.length_append];omega) v s
  apply single _ (by rw [←List.append_assoc];exact u)
  intro m
  obtain ⟨F,n,a,y⟩ := r m
  exact ⟨_,by rw [a,List.append_assoc,List.append_assoc D],(t.many y ci (by omega) (n+1)).get z bc⟩

theorem Stem.child (per : Persistent w) (q : Stem w x h b c S) (r : Block w x c i E)
    (ad : c+S.length=i) : Stem w x h b c (S++E) :=
  q.extend ⟨r.1,fun _ _ a=>⟨(r.2 _ _ a).1,(r.2 _ _ a).2 _ (stem_rules per)⟩⟩ ad

#print axioms Over.comp
#print axioms Over.inner
#print axioms Map.over
#print axioms Stem.map
#print axioms Stem.get
#print axioms Stem.iterate
#print axioms Stem.extend
#print axioms Stem.many
#print axioms stem_rules
#print axioms Stem.child
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param

