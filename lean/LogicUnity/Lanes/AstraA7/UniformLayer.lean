import LogicUnity.Lanes.AstraA7.UniformStem
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


structure Above (h b c i : ℕ) (f : ℕ → ℕ) : Prop extends Move i f where
  pos : 3<f h
  lt : f h<f b
  bc : f b<f c
  ci : f c<f i

theorem Above.comp (a : Above h b c i f) (r : Above (f h) (f b) (f c) (f i) g) :
    Above h b c i (g ∘ f) := ⟨a.toMove.comp r.toMove,r.pos,r.lt,r.bc,r.ci⟩

theorem Above.inner (a : Above h b c i f) (z : i<j) : At i j f :=
  At.inner (h:=c) ⟨a.toMove,(a.pos.trans a.lt).trans a.bc,a.ci⟩ z

theorem Over.above (a : Over h b c f) (z : c< i) : Above h b c i f :=
  ⟨a.after z.le,a.pos,a.lt,a.bc,(a.inner z).lt⟩

def Layer (h b c i : ℕ) (T : Pat) :=
  0<T.length ∧ ∀ f,Above h b c i f → ∀ D S : Pat,
    f b+D.length=f c → f c+S.length=f i → Good (f h) (f b) D → Stem (f h) (f b) (f c) S →
    Safe (f h) (f b) (D++S++tr f T) ∧ Live (f h) (f b) (D++S++tr f T)

theorem Layer.map (x : Layer h b c i T) (a : Above h b c i f) :
    Layer (f h) (f b) (f c) (f i) (tr f T) :=
  ⟨by simpa using x.1,fun g z=>by rw [tr_comp];exact x.2 _ (a.comp z)⟩

theorem Layer.slide (x : Layer h b c i T) (hh : 3<h) (hb : h<b) (bc : b<c) (ci : c< i) (d) :
    Layer h b c (i+d) (tr (sh i d) T) := by
  have a : Above h b c i (sh i d) :=
    ⟨Move.shift (by omega) _,by simp [sh,show h< i by omega,hh],
      by simp [sh,show h< i by omega,show b< i by omega,hb],
      by simp [sh,show b< i by omega,ci,bc],by simp [sh,ci];omega⟩
  simpa [sh,show h< i by omega,show b< i by omega,ci] using x.map a

theorem Layer.get (x : Layer h b c i T) (t : Stem h b c S) (ad : c+S.length=i) :
    Stem h b c (S++T) := by
  have p := t.1
  refine ⟨by rw [List.length_append];omega,fun f a D eq z=>?_⟩
  rw [tr_add,←List.append_assoc]
  exact x.2 _ (a.above (by omega)) _ _ eq (by rw [tr_len,←a.add,ad]) z (t.map a)

theorem Layer.iterate (x : Layer h b c i T) (t : Stem h b c S) (ad : c+S.length=i)
    (hh : 3<h) (hb : h<b) (bc : b<c) (n) : Stem h b c (S++copies i T n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using t
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact (x.slide hh hb bc (by have := t.1;omega) _).get ih
      (by rw [List.length_append,copies_len];omega)

def OnLayer (i j : ℕ) (E : Pat) := ∀ h b c (D S T : Pat),3<h → h<b → b+D.length=c →
  c+S.length=i → i+T.length=j → Good h b D → Stem h b c S → Layer h b c i T →
    Live h b (D++S++T++E)

theorem Layer.extend (x : Layer h b c i T) (y : Mobile OnLayer i j E) (ad : i+T.length=j) :
    Layer h b c i (T++E) := by
  have p := x.1
  refine ⟨by rw [List.length_append];omega,fun f a D S eq l z t=>?_⟩
  rw [tr_add,←List.append_assoc]
  have k := y.2 _ (a.inner (by omega))
  have u : f i+(tr f T).length=f j := by rw [tr_len,←a.add,ad]
  exact ⟨combine (x.2 f a _ _ eq l z t).1 k.1 (by omega) (by omega),
    k.2 _ _ _ _ _ _ a.pos a.lt eq l u z t (x.map a)⟩

theorem Layer.many (x : Layer h b c i T) (y : Mobile OnLayer i j E) (ad : i+T.length=j)
    (hi : 3< i) (n) : Layer h b c i (T++copies j E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using x
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend (Uniform.slide y hi (by have := x.1;omega) _)
      (by rw [List.length_append,copies_len];omega)

theorem onLayer (x : Live i j E) : OnLayer i j E := by
  apply x OnLayer
  constructor
  · intro i j h b c D S T hh hb bc ci ij z t r
    have := z.1
    apply Live.step
    intro U ad v _
    have u := read (D:=T) (U:=U++D++S) (i:=j) (by omega : 3< i)
      (by simp only [List.length_append];omega) (by simpa only [List.append_assoc] using v)
    apply live_one _ (by simpa only [List.append_assoc] using u)
    exact fun m=>⟨_,rfl,(r.iterate t ci hh hb (by omega) _).get z bc⟩
  intro i j E e h b c D S T hh hb bc ci ij z t r
  have := z.1
  apply Live.step
  intro U ad v s
  rw [←List.append_assoc] at v s
  obtain ⟨q,u,w⟩ := e _ (by simp only [List.length_append];omega) v s
  apply live_one q (by rw [←List.append_assoc];exact u)
  intro m
  obtain ⟨F,n,a,y⟩ := w m
  exact ⟨_,by rw [a];simp only [List.append_assoc],
    ((r.many y ij (by omega) (n+1)).get t ci).get z bc⟩

theorem Layer.child (x : Layer h b c i T) (y : Good i j E) (ad : i+T.length=j) :
    Layer h b c i (T++E) :=
  x.extend ⟨y.1,fun _ a=>⟨(y.2 _ a).1,onLayer (y.2 _ a).2⟩⟩ ad

theorem acted (x : Good h b D) (hh : 3<h) (hb : h<b) (bp : b≤p) (pj : p<j) :
    Good p j (tr (action h b j p) D) := by
  let f := action h b j p
  have up (x) (l : b≤x) : f x=x+(j-b) := by unfold f action;split_ifs <;> omega
  have lo : f h=p := by simp [f,action,hb]
  have hi : f b=j := by rw [up _ le_rfl];omega
  have a : At h b f := ⟨⟨fun _ _=>if_pos (by omega),by omega,by rw [hi];exact up⟩,
    by omega,by omega⟩
  simpa only [lo,hi] using x.map a

theorem root (h b c i) : Layer h b c i [translated h b c i] := by
  refine ⟨by simp,fun f a D S eq ad z t=>?_⟩
  have hh := a.pos
  have hb := a.lt
  have bc := a.bc
  have ci := a.ci
  have y := (z.get hh hb).1
  rw [show tr f [translated h b c i]=[translated (f h) (f b) (f c) (f i)] by
    simp [tr,translated,row,mapRow,a.add]]
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact ((t.get z eq).get hh hb).1 _ hr
    obtain rfl := List.mem_singleton.mp hr
    simp [translated,row,suitable,gapHi];omega
  apply Live.step
  intro U l v s
  rw [←List.append_assoc] at v s
  have u := root_copy y hh hb l eq (Z:=U++(D++S)) (by rw [←List.append_assoc];exact List.prefix_append ..) v s
  have k := (t.child (acted z hh hb bc.le ci) ad).get z eq
  apply live_one _ (by rw [←List.append_assoc];exact u)
  exact fun _=>⟨_,by simp only [List.append_assoc,tr],k⟩

#print axioms Above.comp
#print axioms Above.inner
#print axioms Over.above
#print axioms Layer.map
#print axioms Layer.slide
#print axioms Layer.get
#print axioms Layer.iterate
#print axioms Layer.extend
#print axioms Layer.many
#print axioms onLayer
#print axioms Layer.child
#print axioms acted
#print axioms root

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
