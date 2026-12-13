import LogicUnity.Lanes.AstraA7.ActivationCofinal
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


def tr (f : ℕ → ℕ) (D : Pat) := D.map (mapRow f)

structure Move (b : ℕ) (f : ℕ → ℕ) : Prop where
  low : ∀ x,x≤3 → f x=x
  le : b≤f b
  up : ∀ x,b≤x → f x=x+(f b-b)

structure At (h b : ℕ) (f : ℕ → ℕ) : Prop extends Move b f where
  pos : 3<f h
  lt : f h<f b


@[simp] theorem tr_id (D : Pat) : tr id D=D := by
  exact (List.map_congr_left (g:=id) (fun r _=>by simp [mapRow])).trans (List.map_id D)

@[simp] theorem tr_len (f D) : (tr f D).length=D.length := List.length_map _
@[simp] theorem tr_add (f D E) : tr f (D++E)=tr f D++tr f E := List.map_append

theorem tr_comp (f g D) : tr g (tr f D)=tr (g ∘ f) D := by
  simp only [tr,List.map_map]
  apply List.map_congr_left
  intro r _
  simp [mapRow,List.map_map]

theorem Move.after (a : Move b f) (le : b≤c) : Move c f := by
  have := a.up c le
  exact ⟨a.low,by omega,fun x u=>by rw [a.up _ (by omega)];omega⟩

theorem Move.add (a : Move b f) (k) : f (b+k)=f b+k := by
  have := a.le
  rw [a.up _ (by omega)];omega

theorem Move.comp (a : Move b f) (r : Move (f b) g) : Move b (g ∘ f) := by
  refine ⟨fun x hx=>by simp [a.low x hx,r.low x hx],a.le.trans r.le,?_⟩
  intro x bx
  have := a.le
  have := r.le
  have := a.up x bx
  simp only [Function.comp_apply,r.up (f x) (by omega)]
  omega

theorem Move.shift (hb : 3<b) (d) : Move b (sh b d) := by
  refine ⟨fun x hx=>if_pos (by omega),by simp [sh],?_⟩
  intro x bx
  simp [sh,not_lt.mpr bx]

theorem At.shift (hh : 3<h) (hb : h<b) (d) : At h b (sh b d) :=
  ⟨Move.shift (by omega) _,by simp [sh,hb,hh],by simp [sh,hb];omega⟩

theorem At.refl (hh : 3<h) (hb : h<b) : At h b id :=
  ⟨⟨fun _ _=>rfl,le_rfl,by simp⟩,hh,hb⟩

theorem At.comp (a : At h b f) (r : At (f h) (f b) g) : At h b (g ∘ f) :=
  ⟨a.toMove.comp r.toMove,r.pos,r.lt⟩

theorem At.inner (a : At h b f) (z : b<c) : At b c f := by
  have := a.pos
  have := a.lt
  have := a.le
  have := a.up c z.le
  exact ⟨a.after z.le,by omega,by omega⟩

abbrev Test := ℕ → ℕ → Pat → Prop

def Mobile (R : Test) (h b : ℕ) (D : Pat) :=
  0<D.length ∧ ∀ f,At h b f → Safe (f h) (f b) (tr f D) ∧ R (f h) (f b) (tr f D)

def Next (R : Test) (h b : ℕ) (D : Pat) :=
  ∀ U : Pat,U.length+1=b → Valid (U++D) → Stable (U++D) →
    ∃ q, Branch (U++D) q ∧ ∀ m,∃ E n, q m=U++copies b E (n+1) ∧ Mobile R h b E

def Closed (R : Test) :=
  (∀ h b,R h b [pt h b]) ∧ ∀ h b D,Next R h b D → R h b D

def Live (h b : ℕ) (D : Pat) := ∀ R,Closed R → R h b D
abbrev Good := Mobile Live

variable {R A : Test}

theorem Next.mono (x : Next R h b D) (f : ∀ h b D,R h b D → A h b D) : Next A h b D := by
  intro U ad v s
  obtain ⟨q,u,r⟩ := x U ad v s
  refine ⟨q,u,fun m=>?_⟩
  obtain ⟨E,n,e,p,g⟩ := r m
  exact ⟨E,n,e,p,fun k a=>⟨(g k a).1,f _ _ _ (g k a).2⟩⟩

theorem Live.step (x : Next Live h b D) : Live h b D :=
  fun R r=>r.2 _ _ _ (x.mono fun _ _ _ l=>l R r)

theorem Live.done (h b) : Live h b [pt h b] := fun _ r=>r.1 _ _

theorem Live.ind (x : Live h b D) (R : Test) (done : ∀ h b,R h b [pt h b])
    (step : ∀ h b D, Next (fun a c E=>Live a c E ∧ R a c E) h b D → R h b D) :
    R h b D := by
  refine (x (fun a c E=>Live a c E ∧ R a c E) ⟨fun h b=>⟨.done h b,done h b⟩,?_⟩).2
  exact fun _ _ _ t=>⟨.step (t.mono fun _ _ _ z=>z.1),step _ _ _ t⟩

theorem Mobile.map (x : Mobile R h b D) (a : At h b f) : Mobile R (f h) (f b) (tr f D) :=
  ⟨by simpa using x.1,fun g z=>by rw [tr_comp];exact x.2 _ (a.comp z)⟩

theorem Mobile.get (x : Mobile R h b D) (hh : 3<h) (hb : h<b) : Safe h b D ∧ R h b D := by
  simpa using x.2 _ (.refl hh hb)

theorem Mobile.weak (x : Mobile (fun a c E=>Live a c E ∧ R a c E) h b D) : Good h b D :=
  ⟨x.1,fun _ z=>⟨(x.2 _ z).1,(x.2 _ z).2.1⟩⟩

theorem pointer (h b) : Good h b [pt h b] := by
  refine ⟨by simp,fun f a=>?_⟩
  have e : tr f [pt h b]=[pt (f h) (f b)] := by
    simp [tr,pt,mapRow,a.low,a.add]
  rw [e]
  exact ⟨by simp [Safe,pt,suitable],.done _ _⟩

theorem combine (x : Safe h b D) (y : Safe c i E) (bc : b≤c) (bi : b≤ i) :
    Safe h b (D++E) := by
  intro r hr
  rcases List.mem_append.mp hr with u|u
  · exact x _ u
  obtain ⟨a,s⟩ := y _ u
  exact ⟨fun _ e=>by have := a _ e;omega,fun t=>bi.trans (s t)⟩

theorem read (hb : 3<b) (ad : U.length+1=b) (v : Valid (U++(D++[pt b i]))) :
    Branch (U++(D++[pt b i])) (fun m=>U++copies b D (2^(m+1))) := by
  rw [←List.append_assoc] at v ⊢
  apply limit_branch
  intro m
  erw [(node_run (p:=b) hb.le v m).2,show b-1=U.length by omega,List.take_left,List.drop_left]


theorem slide (x : Mobile R h b D) (hh : 3<h) (hb : h<b) (d) :
    Mobile R h (b+d) (tr (sh b d) D) := by
  simpa [sh,hb] using x.map (.shift hh hb d)

theorem live_one (q : ℕ → Pat) (a : Branch (U++D) q)
    (y : ∀ m,∃ E, q m=U++E ∧ Good h b E) :
    ∃ q, Branch (U++D) q ∧ ∀ m,∃ E n, q m=U++copies b E (n+1) ∧ Good h b E := by
  refine ⟨q,a,fun m=>?_⟩
  obtain ⟨E,e,z⟩ := y m
  exact ⟨E,0,by rw [copies_one,e],z⟩

def Parent (b i : ℕ) (E : Pat) := ∀ h D,3<h → h<b → b+D.length=i →
  Good h b D → Live h b (D++E)

theorem extend (x : Good h b D) (y : Mobile Parent b i E) (ad : b+D.length=i) :
    Good h b (D++E) := by
  have z := x.1
  refine ⟨by rw [List.length_append];omega,fun f a=>?_⟩
  have r := y.2 _ (a.inner (by omega))
  rw [tr_add]
  have eq : f b+(tr f D).length=f i := by rw [tr_len,←a.add,ad]
  exact ⟨combine (x.2 _ a).1 r.1 le_rfl (by omega),r.2 _ _ a.pos a.lt eq (x.map a)⟩

theorem extendMany (x : Good h b D) (y : Mobile Parent b i E) (ad : b+D.length=i)
    (hb : 3<b) (n) : Good h b (D++copies i E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using x
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact extend ih (slide y hb (by have := x.1;omega) _) (by rw [List.length_append,copies_len];omega)

theorem parent (x : Live b i E) : Parent b i E := by
  apply x Parent
  constructor
  · intro b i h D hh hb ad z
    apply Live.step
    intro U l v _
    refine ⟨_,read (by omega) l v,fun m=>⟨D,count m,by rw [count_eq],z⟩⟩
  intro b i E e h D hh hb ad x
  apply Live.step
  intro U l v s
  rw [←List.append_assoc] at v s
  obtain ⟨q,u,r⟩ := e (U++D) (by rw [List.length_append];omega) v s
  apply live_one q (by rw [←List.append_assoc];exact u)
  intro m
  obtain ⟨F,n,a,y⟩ := r m
  exact ⟨_,by rw [a,List.append_assoc],extendMany x y ad (by omega) (n+1)⟩

theorem child (x : Good h b D) (y : Good b i E) (ad : b+D.length=i) :
    Good h b (D++E) :=
  extend x ⟨y.1,fun _ a=>⟨(y.2 _ a).1,parent (y.2 _ a).2⟩⟩ ad

#print axioms tr_id
#print axioms tr_len
#print axioms tr_add
#print axioms tr_comp
#print axioms Move.after
#print axioms Move.add
#print axioms Move.comp
#print axioms Move.shift
#print axioms At.shift
#print axioms At.refl
#print axioms At.comp
#print axioms At.inner
#print axioms Next.mono
#print axioms Live.step
#print axioms Live.done
#print axioms Live.ind
#print axioms Mobile.map
#print axioms Mobile.get
#print axioms Mobile.weak
#print axioms pointer
#print axioms combine
#print axioms read
#print axioms slide
#print axioms live_one
#print axioms extend
#print axioms extendMany
#print axioms parent
#print axioms child

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
