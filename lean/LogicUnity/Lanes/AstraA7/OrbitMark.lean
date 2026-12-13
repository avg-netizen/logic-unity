import LogicUnity.Lanes.AstraA7.OrbitPair
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}

structure Mark where
  site : Site
  aim : ℕ
  lt : site.c<aim

def Mark.real (x : Mark) (W : Pat) :=
  ∃ V S,x.site.real V ∧ V.length+1=x.site.c ∧ x.site.c+S.length=x.aim ∧
    Rich x.site S ∧ V++S <+: W

def marked : World where
  Ctx := Mark
  top := Mark.aim
  real := Mark.real
  mor x y f := Across x.site y.site f ∧ f x.aim=y.aim
  high x := x.site.ord.2.2.trans x.lt.le
  fix := by
    intro x f a
    exact ⟨.fixed _ (fun _ b=>a _ (b.trans x.lt.le)),a _ le_rfl⟩
  comp := by
    rintro x y z f g ⟨a,b⟩ ⟨r,t⟩
    exact ⟨a.comp r,by simp [b,t]⟩

theorem marked_per : Persistent marked := by
  rintro x U V ⟨Y,S,r,a,b,q,p⟩ u
  exact ⟨Y,S,r,a,b,q,p.trans u⟩

theorem mark_view (x : Mark) : View arena x.site marked x := by
  refine ⟨fun l (y : Mark)=>l=y.site,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ y rfl
    change Mark at y
    exact y.lt.le
  · rintro _ _ _ rfl ⟨_,_,r,_,_,_,p⟩
    exact arena_per _ _ _ r ((List.prefix_append ..).trans p)
  rintro _ _ z _ rfl a
  change Mark at z
  exact ⟨z.site,a.1,rfl⟩

theorem marked_free (x : Mark) :
    ∀ a,x.site.h<a → a<x.site.b → 2<a ∧
      ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → marked.mor x x f := by
  intro a h b
  obtain ⟨t,r⟩ := site_free x.site a h b
  have := x.lt
  have := x.site.ord.2.1
  exact ⟨t,fun f e=>⟨r f e,e _ (by omega)⟩⟩

def OnMark : Check marked := fun (x : Mark) i j E =>
  ∀ S T : Pat,x.aim< i → x.site.c+S.length=i → i+T.length=j →
    levels 1 x.site [x.aim] S → Allows (levels 1) x.site [x.aim] i T →
      Ready x.site (S++T++E)

variable {x : Mark}

theorem mark_extend (q : Allows (levels 1) x.site [x.aim] i T)
    (u : Moves marked OnMark x i j E) (ad : i+T.length=j) :
    Allows (levels 1) x.site [x.aim] i (T++E) := by
  have := q.1
  refine ⟨by simp;omega,fun o f a t hi low S eq y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have e : f i+(tr f T).length=f j := by rw [tr_len,←t.add,ad]
  have ij : f i<f j := by rw [tr_len] at e;omega
  let m : Mark := ⟨o,f x.aim,y.1⟩
  have lt := low _ (List.mem_singleton_self _)
  have r := u.map (show Map marked x m i j f from ⟨t.after (by omega),⟨a,rfl⟩,lt,ij⟩)
  have z := q.2 _ _ a t hi low _ eq y
  have bc := o.ord.2.1
  refine ⟨z.head.trans (List.prefix_append ..),r.avoid lt ij z.safe (by omega) (marked_free m),
    ?_,(r.get lt ij).2 _ _ lt eq e y (q.map a t)⟩
  intro t ht su
  rcases List.mem_append.mp ht with u|u
  · exact z.high _ u su
  exact (hi.trans ij).le.trans (((r.get lt ij).1 _ u).2 su)

theorem mark_many (q : Allows (levels 1) x.site [x.aim] i T)
    (u : Moves marked OnMark x i j E) (ad : i+T.length=j) (hi : x.aim< i) (k) :
    Allows (levels 1) x.site [x.aim] i (T++copies j E k) := by
  induction k with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ k ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact mark_extend ih (u.slide hi (by have := q.1;omega) _)
      (by rw [List.length_append,copies_len];omega)

theorem mark_rules : Rules marked OnMark := by
  constructor
  · intro x i j S T hi eq ad y q
    change Mark at x
    apply ready_step
    intro V _ b v _
    rw [←List.append_assoc,←List.append_assoc V] at v
    have u := read (D:=T) (U:=V++S) (i:=j) ((marked.high x).trans_lt hi)
      (by rw [List.length_append];omega) (by rwa [←List.append_assoc])
    refine ⟨_,by simpa only [List.append_assoc] using u,fun m=>?_⟩
    exact ⟨_,rfl,(q.repeat (levels_usable _) (x.lt.trans hi) (by simpa) eq y _).rich⟩
  intro x i j E e S T hi eq ad y q
  change Mark at x
  apply ready_step
  intro V ctx b v s
  rw [←List.append_assoc] at v s
  have ctx' : x.real (V++(S++T)) := by
    obtain ⟨_,_,A,B,rfl,sz,g,_⟩ := y
    exact ⟨V,A,ctx,b,sz,g.rich,by rw [List.append_assoc,←List.append_assoc];exact List.prefix_append ..⟩
  obtain ⟨p,r,k⟩ := e _ ctx' (by simp only [List.length_append];omega) v s
  refine ⟨p,by rw [←List.append_assoc];exact r,fun m=>?_⟩
  obtain ⟨F,u,a,z⟩ := k m
  exact ⟨_,by rw [a];simp only [List.append_assoc],((mark_many q z ad hi (u+1)).more eq y).rich⟩

theorem mark_child (q : Allows (levels 1) x.site [x.aim] i T)
    (u : Block marked x i j E) (ad : i+T.length=j) :
    Allows (levels 1) x.site [x.aim] i (T++E) :=
  mark_extend q ⟨u.1,fun _ _ a=>⟨(u.2 _ _ a).1,(u.2 _ _ a).2 _ mark_rules⟩⟩ ad

#print axioms marked_per
#print axioms mark_view
#print axioms marked_free
#print axioms mark_extend
#print axioms mark_many
#print axioms mark_rules
#print axioms mark_child
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
