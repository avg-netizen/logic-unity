import LogicUnity.Lanes.AstraA7.ParamStem
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {w : World} {x y z : w.Ctx}

variable {l m' : Level w}

/-- An interior suffix relative to the last saved receiver. In
particular the portion S between that receiver and the aim is kept. -/
def Layer (w : World) (l : Level w) (i : ℕ) (T : Pat) :=
  0<T.length ∧ ∀ (m : Level w) f,w.push.mor l m f → Move i f → m.c<f i →
    ∀ D S : Pat,m.b+D.length=m.c → m.c+S.length=f i →
    Block w m.prev m.h m.b D → Stem w m.prev m.h m.b m.c S →
    Clear m.h m.b (D++S++tr f T) ∧ Red w m.prev m.h m.b (D++S++tr f T)

theorem Layer.map (q : Layer w l i T) (r : w.push.mor l m' f) (a : Move i f) (_hi : m'.c<f i) :
    Layer w m' (f i) (tr f T) := by
  refine ⟨by simpa using q.1,fun m g t b u=>?_⟩
  rw [tr_comp]
  exact q.2 _ _ (w.push.comp r t) (a.comp b) u

theorem Layer.get (q : Layer w l i T) (t : Stem w l.prev l.h l.b l.c S)
    (ad : l.c+S.length=i) : Stem w l.prev l.h l.b l.c (S++T) := by
  have p := t.1
  refine ⟨by simp;omega,fun y f a D eq z=>?_⟩
  rw [tr_add,←List.append_assoc]
  let m : Level w := ⟨y,f l.h,f l.b,f l.c,a.pos,a.lt,a.bc⟩
  have k := a.inner (show l.c< i by omega)
  exact q.2 m f ⟨a.rel,rfl,rfl,rfl⟩ k.toMove k.lt _ _ eq (by
    change f l.c+_=_
    rw [tr_len,←a.add,ad]) z (t.map a)

theorem Layer.shift (q : Layer w l i T) (ci : l.c< i) (d) :
    Layer w l (i+d) (tr (sh i d) T) := by
  have high : 3≤l.c := w.push.high l
  have r : w.push.mor l l (sh i d) := w.push.fix (fun u h=>if_pos (h.trans_lt ci))
  simpa [sh] using q.map r (Move.shift (by omega) d) (by simp [sh];omega)

theorem Layer.iterate (q : Layer w l i T) (t : Stem w l.prev l.h l.b l.c S)
    (ad : l.c+S.length=i) (n) : Stem w l.prev l.h l.b l.c (S++copies i T n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using t
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact (q.shift (by have := t.1;omega) _).get ih (by rw [List.length_append,copies_len];omega)

def AtLayer (w : World) : Check w.push := fun (l : Level w) i j E =>
  ∀ D S T : Pat,l.b+D.length=l.c → l.c+S.length=i → i+T.length=j →
    Block w l.prev l.h l.b D → Stem w l.prev l.h l.b l.c S → Layer w l i T →
    Red w l.prev l.h l.b (D++S++T++E)

theorem Layer.extend (q : Layer w l i T) (y : Moves w.push (AtLayer w) l i j E)
    (ad : i+T.length=j) : Layer w l i (T++E) := by
  have p := q.1
  refine ⟨by simp;omega,fun m f r a hi D S eq u z t=>?_⟩
  rw [tr_add,←List.append_assoc]
  have ij : f i<f j := by rw [←ad,a.add];omega
  have k := y.map (show Map w.push l m i j f from ⟨a.after (by omega),r,hi,ij⟩)
  have e : f i+(tr f T).length=f j := by rw [tr_len,←a.add,ad]
  exact ⟨k.avoid hi ij (q.2 _ _ r a hi _ _ eq u z t).1 (by have := m.bc;omega)
    (free_level m),(k.get hi ij).2 _ _ _ eq u e z t (q.map r a hi)⟩

theorem Layer.many (q : Layer w l i T) (y : Moves w.push (AtLayer w) l i j E)
    (ad : i+T.length=j) (ci : l.c< i) (n) : Layer w l i (T++copies j E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend (y.slide ci (by have := q.1;omega) _) (by rw [List.length_append,copies_len];omega)

/-- Interpret a proof over the extended history. An ordinary pointer
repeats just T. Every other branch sees the saved receiver literally. -/
theorem layer_rules (w : World) : Rules w.push (AtLayer w) := by
  constructor
  · intro l i j D S T eq ci ij z t r
    change Level w at l
    have := t.1
    have hi : 3≤l.c := w.push.high l
    apply Red.step
    intro U _ ad v _
    have u := read (D:=T) (U:=U++D++S) (i:=j) (by omega : 3< i)
      (by simp only [List.length_append];omega) (by simpa only [List.append_assoc] using v)
    apply single _ (by simpa only [List.append_assoc] using u)
    exact fun m=>⟨_,rfl,(r.iterate t ci _).get z eq⟩
  intro l i j E e D S T eq ci ij z t r
  change Level w at l
  apply Red.step
  intro U ctx ad v s
  rw [←List.append_assoc] at v s
  have real : Level.real l (U++(D++S++T)) :=
    ⟨U,D,ctx,ad,eq,z,by simp only [List.append_assoc];rw [←List.append_assoc];exact List.prefix_append ..⟩
  obtain ⟨p,u,o⟩ := e _ real (by simp only [List.length_append];omega) v s
  apply single _ (by rw [←List.append_assoc];exact u)
  intro m
  obtain ⟨F,n,a,y⟩ := o m
  exact ⟨_,by rw [a];simp only [List.append_assoc],
    ((r.many y ij (by have := t.1;omega) (n+1)).get t ci).get z eq⟩

theorem Layer.child (q : Layer w l i T) (y : Block w.push l i j E) (ad : i+T.length=j) :
    Layer w l i (T++E) :=
  q.extend ⟨y.1,fun _ _ a=>⟨(y.2 _ _ a).1,(y.2 _ _ a).2 _ (layer_rules w)⟩⟩ ad

#print axioms Layer.map
#print axioms Layer.get
#print axioms Layer.shift
#print axioms Layer.iterate
#print axioms Layer.extend
#print axioms Layer.many
#print axioms layer_rules
#print axioms Layer.child
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param

