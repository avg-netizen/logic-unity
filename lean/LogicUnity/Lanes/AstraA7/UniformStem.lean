import LogicUnity.Lanes.AstraA7.UniformBlock
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


structure Over (h b c : ℕ) (f : ℕ → ℕ) : Prop extends Move c f where
  pos : 3<f h
  lt : f h<f b
  bc : f b<f c

theorem Over.refl (hh : 3<h) (hb : h<b) (bc : b<c) : Over h b c id :=
  ⟨(At.refl (by omega) bc).toMove,hh,hb,bc⟩

theorem Over.shift (hh : 3<h) (hb : h<b) (bc : b<c) (d) : Over h b c (sh c d) := by
  exact ⟨Move.shift (by omega) d,by simp [sh,hb.trans bc,hh],by simp [sh,hb.trans bc,bc,hb],
    by simp [sh,bc];omega⟩

theorem Over.comp (a : Over h b c f) (r : Over (f h) (f b) (f c) g) : Over h b c (g ∘ f) :=
  ⟨a.toMove.comp r.toMove,r.pos,r.lt,r.bc⟩

theorem Over.inner (a : Over h b c f) (z : c< i) : At c i f :=
  At.inner (h:=b) ⟨a.toMove,a.pos.trans a.lt,a.bc⟩ z

theorem At.over (a : At h b f) (z : b<c) : Over h b c f :=
  ⟨a.after z.le,a.pos,a.lt,(a.inner z).lt⟩

def Stem (h b c : ℕ) (S : Pat) :=
  0<S.length ∧ ∀ f,Over h b c f → ∀ D : Pat,
    f b+D.length=f c → Good (f h) (f b) D →
    Safe (f h) (f b) (D++tr f S) ∧ Live (f h) (f b) (D++tr f S)

theorem Stem.map (x : Stem h b c S) (a : Over h b c f) : Stem (f h) (f b) (f c) (tr f S) :=
  ⟨by simpa using x.1,fun g z=>by rw [tr_comp];exact x.2 _ (a.comp z)⟩

theorem Stem.slide (x : Stem h b c S) (hh : 3<h) (hb : h<b) (bc : b<c) (d) :
    Stem h b (c+d) (tr (sh c d) S) := by
  simpa [sh,hb.trans bc,bc] using x.map (.shift hh hb bc d)

theorem Stem.get (x : Stem h b c S) (z : Good h b D) (ad : b+D.length=c) :
    Good h b (D++S) := by
  have p := z.1
  refine ⟨by rw [List.length_append];omega,fun f a=>?_⟩
  rw [tr_add]
  exact x.2 _ (a.over (by omega)) _ (by rw [tr_len,←a.add,ad]) (z.map a)

theorem Stem.iterate (x : Stem h b c S) (z : Good h b D) (ad : b+D.length=c)
    (hh : 3<h) (hb : h<b) (n) : Good h b (D++copies c S n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using z
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact (x.slide hh hb (by have := z.1;omega) _).get ih
      (by rw [List.length_append,copies_len];omega)

def OnStem (c i : ℕ) (E : Pat) := ∀ h b (D S : Pat),3<h → h<b → b+D.length=c →
  c+S.length=i → Good h b D → Stem h b c S → Live h b (D++S++E)

theorem Stem.extend (x : Stem h b c S) (y : Mobile OnStem c i E) (ad : c+S.length=i) :
    Stem h b c (S++E) := by
  have p := x.1
  refine ⟨by rw [List.length_append];omega,fun f a D eq z=>?_⟩
  rw [tr_add,←List.append_assoc]
  have k := y.2 _ (a.inner (by omega))
  have l : f c+(tr f S).length=f i := by rw [tr_len,←a.add,ad]
  have := a.bc
  exact ⟨combine (x.2 f a _ eq z).1 k.1 this.le (by omega),
    k.2 _ _ _ _ a.pos a.lt eq l z (x.map a)⟩

theorem Stem.many (x : Stem h b c S) (y : Mobile OnStem c i E) (ad : c+S.length=i)
    (hc : 3<c) (n) : Stem h b c (S++copies i E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using x
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend (Uniform.slide y hc (by have := x.1;omega) _)
      (by rw [List.length_append,copies_len];omega)

theorem onStem (x : Live c i E) : OnStem c i E := by
  apply x OnStem
  constructor
  · intro c i h b D S hh hb bc ci z t
    have := z.1
    apply Live.step
    intro U ad v _

    have u := read (D:=S) (U:=U++D) (i:=i) (by omega : 3<c)
      (by rw [List.length_append];omega) (by simpa only [List.append_assoc] using v)
    apply live_one _ (by simpa only [List.append_assoc] using u)
    exact fun m=>⟨_,rfl,t.iterate z bc hh hb _⟩
  intro c i E e h b D S hh hb bc ci z t
  have := z.1
  apply Live.step
  intro U ad v s
  rw [←List.append_assoc] at v s
  obtain ⟨q,u,r⟩ := e _ (by simp only [List.length_append];omega) v s
  apply live_one q (by rw [←List.append_assoc];exact u)
  intro m
  obtain ⟨F,n,a,y⟩ := r m
  exact ⟨_,by rw [a,List.append_assoc,List.append_assoc D],(t.many y ci (by omega) (n+1)).get z bc⟩

theorem Stem.child (x : Stem h b c S) (y : Good c i E) (ad : c+S.length=i) :
    Stem h b c (S++E) :=
  x.extend ⟨y.1,fun _ a=>⟨(y.2 _ a).1,onStem (y.2 _ a).2⟩⟩ ad

theorem key (h b c) : Stem h b c [face h b c] := by
  refine ⟨by simp,fun f a D eq z=>?_⟩
  have hh := a.pos
  have hb := a.lt
  have bc := a.bc
  have y := (z.get hh hb).1
  rw [show tr f [face h b c]=[face (f h) (f b) (f c)] by simp [tr,face,mapRow,a.low,a.add]]
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact y _ hr
    obtain rfl := List.mem_singleton.mp hr
    simp [face,suitable];omega
  apply Live.step
  intro U ad v s
  rw [←List.append_assoc] at v s
  let g := att (f h) (f b) D.length
  have k : At (f h) (f b) g := by
    have up (x) (l : f b≤x) : g x=x+D.length := by unfold g att;split_ifs <;> omega
    refine ⟨⟨fun _ _=>if_pos (by omega),by rw [up _ le_rfl];omega,?_⟩,?_,?_⟩
    · intro x l;rw [up _ l,up _ le_rfl];omega
    · simp [g,att,hb];omega
    · rw [up _ le_rfl];simp [g,att,hb];omega
  have u : Branch (U++D++[face (f h) (f b) (f c)]) (fun _=>U++D++tr g D) := by
    apply face_branch (S:=D) rfl ad hh hb bc (by rw [List.length_append];omega) v s
    · exact fun _ hr=>(y _ hr).2
    · exact fun _=>rfl
    intro no
    exact (no fun _ hr _ hx=>by have := (y _ hr).1 _ hx;omega).elim
  have t := z.map k
  rw [show g (f h)=f b by simp [g,att,hb],show g (f b)=f b+D.length by simp [g,att,not_lt.mpr hb.le]] at t
  apply live_one _ (by rw [←List.append_assoc];exact u)
  exact fun _=>⟨_,List.append_assoc ..,child z t rfl⟩

#print axioms Over.refl
#print axioms Over.shift
#print axioms Over.comp
#print axioms Over.inner
#print axioms At.over
#print axioms Stem.map
#print axioms Stem.slide
#print axioms Stem.get
#print axioms Stem.iterate
#print axioms Stem.extend
#print axioms Stem.many
#print axioms onStem
#print axioms Stem.child
#print axioms key

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
