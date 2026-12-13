import LogicUnity.Lanes.AstraA7.TwoLift
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- The block at j may extend any layer starting at i, including one
enlarged by earlier copies of the block. -/
structure Higher (h b c i j : ℕ) (f : ℕ → ℕ) : Prop extends Move j f where
  pos : 3<f h
  lt : f h<f b
  bc : f b<f c
  ci : f c<f i
  ij : f i<f j

def Extension (h b c i j : ℕ) (B : Pat) :=
  0<B.length ∧ ∀ f,Higher h b c i j f → ∀ D S T : Pat,
    f b+D.length=f c → f c+S.length=f i → f i+T.length=f j →
    Good (f h) (f b) D → Stem (f h) (f b) (f c) S → Layer (f h) (f b) (f c) (f i) T →
    Safe (f h) (f b) (D++S++T++tr f B) ∧ Live (f h) (f b) (D++S++T++tr f B)

theorem Extension.map (x : Extension h b c i j B) (a : Higher h b c i j f) :
    Extension (f h) (f b) (f c) (f i) (f j) (tr f B) := by
  refine ⟨by simpa using x.1,fun g y=>?_⟩
  rw [tr_comp]
  exact x.2 _ ⟨a.toMove.comp y.toMove,y.pos,y.lt,y.bc,y.ci,y.ij⟩

theorem Extension.get (x : Extension h b c i j B) (r : Layer h b c i T) (ad : i+T.length=j) :
    Layer h b c i (T++B) := by
  have p := r.1
  refine ⟨by rw [List.length_append];omega,fun f a D S eq l z t=>?_⟩
  rw [tr_add,←List.append_assoc]
  exact x.2 _ ⟨a.after (by omega),a.pos,a.lt,a.bc,a.ci,(a.inner (by omega)).lt⟩
    _ _ _ eq l (by rw [tr_len,←a.add,ad]) z t (r.map a)

theorem Extension.repeat (x : Extension h b c i j B) (r : Layer h b c i T)
    (ad : i+T.length=j) (hh : 3<h) (hb : h<b) (bc : b<c) (ci : c< i) (n) :
    Layer h b c i (T++copies j B n) := by
  have ij : i<j := by have := r.1;omega
  induction n with
  | zero => simpa [RawTransientClosure.copies] using r
  | succ n ih =>
    let f := sh j (B.length*n)
    have a : Higher h b c i j f := by
      refine ⟨Move.shift (by omega) _,?_,?_,?_,?_,?_⟩ <;>
        simp [f,sh,ij,show c<j by omega,show b<j by omega,show h<j by omega] <;> omega
    have w := x.map a
    simp only [f,sh,if_pos ij,if_pos (show c<j by omega),if_pos (show b<j by omega),
      if_pos (show h<j by omega),lt_self_iff_false,if_false] at w
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact w.get ih (by rw [List.length_append,copies_len];omega)

def OnExt (j k : ℕ) (E : Pat) := ∀ h b c i (D S T B : Pat),3<h → h<b → b+D.length=c →
  c+S.length=i → i+T.length=j → j+B.length=k → Good h b D → Stem h b c S →
  Layer h b c i T → Extension h b c i j B → Live h b (D++S++T++B++E)

theorem Extension.extend (x : Extension h b c i j B) (y : Mobile OnExt j k E)
    (ad : j+B.length=k) : Extension h b c i j (B++E) := by
  have p := x.1
  refine ⟨by rw [List.length_append];omega,fun f a D S T eq l m z t r=>?_⟩
  rw [tr_add,←List.append_assoc]
  have a' : At i j f := ⟨a.toMove,((a.pos.trans a.lt).trans a.bc).trans a.ci,a.ij⟩
  have w := y.2 _ (a'.inner (by omega))
  have u : f j+(tr f B).length=f k := by rw [tr_len,←a.add,ad]
  exact ⟨combine (x.2 f a _ _ _ eq l m z t r).1 w.1 (by omega) (by omega),
    w.2 _ _ _ _ _ _ _ _ a.pos a.lt eq l m u z t r (x.map a)⟩

theorem Extension.many (x : Extension h b c i j B) (y : Mobile OnExt j k E)
    (ad : j+B.length=k) (hj : 3<j) (n) : Extension h b c i j (B++copies k E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using x
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend (Uniform.slide y hj (by have := x.1;omega) _)
      (by rw [List.length_append,copies_len];omega)

theorem onExt (x : Live j k E) : OnExt j k E := by
  apply x OnExt
  constructor
  · intro j k h b c i D S T B hh hb bc ci ij jk z t r a
    have := z.1
    have := t.1
    apply Live.step
    intro U ad v _
    have u := read (D:=B) (U:=U++D++S++T) (i:=k) (by omega : 3<j)
      (by simp only [List.length_append];omega) (by simpa only [List.append_assoc] using v)
    apply live_one _ (by simpa only [List.append_assoc] using u)
    exact fun m=>⟨_,rfl,((a.repeat r ij hh hb (by omega) (by omega) _).get t ci).get z bc⟩
  intro j k E e h b c i D S T B hh hb bc ci ij jk z t r a
  apply Live.step
  intro U ad v s
  rw [←List.append_assoc] at v s
  obtain ⟨q,u,w⟩ := e _ (by simp only [List.length_append];omega) v s
  apply live_one q (by rw [←List.append_assoc];exact u)
  intro m
  obtain ⟨F,n,l,y⟩ := w m
  exact ⟨_,by rw [l];simp only [List.append_assoc],
    (((a.many y jk (by omega) (n+1)).get r ij).get t ci).get z bc⟩

theorem Extension.child (x : Extension h b c i j B) (y : Good j k E) (ad : j+B.length=k) :
    Extension h b c i j (B++E) :=
  x.extend ⟨y.1,fun _ a=>⟨(y.2 _ a).1,onExt (y.2 _ a).2⟩⟩ ad

theorem first_point (h b c i j) : Extension h b c i j [pointRow h b c i j] := by
  refine ⟨by simp,fun f a D S T eq l m z t r=>?_⟩
  rw [show tr f [pointRow h b c i j]=[pointRow (f h) (f b) (f c) (f i) (f j)] by
    simp [tr,pointRow,mapRow,a.add],List.append_assoc,List.append_assoc]
  exact (((r.point m).get t l).get z eq).get a.pos a.lt

theorem Extension.point (x : Extension h b c i j B) (ad : j+B.length=k) :
    Extension h b c i j (B++[pointRow h b c j k]) := by
  have p := x.1
  refine ⟨by simp,fun f a D S T eq l m z t r=>?_⟩
  have hh := a.pos
  have hb := a.lt
  have jk : f j+(tr f B).length=f k := by rw [tr_len,←a.add,ad]
  have fj := a.ij
  have y := (z.get hh hb).1
  rw [tr_add,←List.append_assoc,show tr f [pointRow h b c j k]=
      [pointRow (f h) (f b) (f c) (f j) (f k)] by
    simp [tr,pointRow,mapRow,(a.after (by omega : j≤k)).add]]
  constructor
  · intro u hu
    rcases List.mem_append.mp hu with hu|hu
    · exact (x.2 _ a _ _ _ eq l m z t r).1 _ hu
    obtain rfl := List.mem_singleton.mp hu
    simp [pointRow,suitable];omega
  apply Live.step
  intro U u v s
  rw [←List.append_assoc] at v s
  have br := point_copy y hh hb u eq (Z:=U++(D++S++T++tr f B))
    (by simp only [List.append_assoc];rw [←List.append_assoc];exact List.prefix_append ..) v s
  have k' := ((((x.map a).child (acted z hh hb (by omega) (by rw [tr_len] at jk;omega)) jk).get r m).get t l).get z eq
  apply live_one _ (by rw [←List.append_assoc];exact br)
  exact fun _=>⟨_,by simp only [List.append_assoc,tr],k'⟩

#print axioms Extension.map
#print axioms Extension.get
#print axioms Extension.repeat
#print axioms Extension.extend
#print axioms Extension.many
#print axioms onExt
#print axioms Extension.child
#print axioms first_point
#print axioms Extension.point
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

