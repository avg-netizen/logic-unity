import LogicUnity.Lanes.AstraA7.OrbitRootedStack

/-! Sample the rooted interpretation itself. Every future
history must realize the same named predecessor edges,
even though it may use different rows and wider actions. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
variable {f g : ℕ→ℕ} {P Q S T E : Pat} {l : Site} {L : List ℕ} {n i j : ℕ}


def StackMark.rootReal (x : StackMark) (P : Pat) : Prop :=
  ∃ V S,x.site.real V ∧ V.length+1=x.site.c ∧
    rooted x.aims.length x.site x.aims S ∧ V++S <+: P

def rootStackWorld : World :=
  { stackWorld with real := StackMark.rootReal }

theorem root_stack_per : Persistent rootStackWorld := by
  rintro x P Q ⟨V,S,r,a,w,p⟩ u
  exact ⟨V,S,r,a,w,p.trans u⟩

theorem root_stack_forget (x : StackMark) : View arena x.site rootStackWorld x := by
  refine ⟨fun l y=>l=y.site,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ x rfl
    exact x.base_bound
  · rintro _ x _ rfl ⟨V,S,real,_,_,pre⟩
    exact arena_per _ _ _ real ((List.prefix_append V S).trans pre)
  rintro _ _ y _ rfl m
  exact ⟨y.site,m.site,rfl⟩

theorem StackMark.real_edges {x : StackMark} {P : Pat} (r : x.rootReal P) :
    Edges P x.site.c x.aims := by
  obtain ⟨V,S,_,pos,q,p⟩ := r
  exact rooted_edges q pos p

variable {x : StackMark}
def OnRootStack : Check rootStackWorld := fun (x : StackMark) i j E =>
  ∀ S T : Pat,(rootStackWorld.top x) < i → x.site.c+S.length=i → i+T.length=j →
    rooted x.aims.length x.site x.aims S →
    Allows (rooted x.aims.length) x.site x.aims i T → Ready x.site (S++T++E)

theorem root_stack_extend (q : Allows (rooted x.aims.length) x.site x.aims i T)
    (u : Moves rootStackWorld OnRootStack x i j E) (ad : i+T.length=j) :
    Allows (rooted x.aims.length) x.site x.aims i (T++E) := by
  have := q.1
  refine ⟨by simp;omega,fun o f a t hi low S eq y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have e : f i+(tr f T).length=f j := by rw [tr_len,←t.add,ad]
  have ij : f i<f j := by rw [tr_len] at e;omega
  obtain ⟨ln,ord,lo⟩ := rooted_order y
  let m : StackMark := ⟨o,x.aims.map f,lo,ord⟩
  have size : m.aims.length=x.aims.length := ln
  have top : rootStackWorld.top m < f i := by
    change ((x.aims.map f).headD o.c)<f i
    cases h : x.aims with
    | nil => simp [hi]
    | cons w W =>
      simp only [List.map_cons,List.headD_cons]
      exact low _ (by simp [h])
  have r := u.map (show Map rootStackWorld x m i j f from ⟨t.after (by omega),⟨a,rfl⟩,top,ij⟩)
  have w := q.2 _ _ a t hi low _ eq y
  have bc := o.ord.2.1
  refine ⟨w.anchor.append _,r.avoid top ij w.safe (by omega) (stack_free m),?_,?_⟩
  · intro t ht su
    rcases List.mem_append.mp ht with ht|ht
    · exact w.high _ ht su
    exact (hi.trans ij).le.trans (((r.get top ij).1 _ ht).2 su)
  have Y : rooted m.aims.length o m.aims S := by rw [size];exact y
  have Q : Allows (rooted m.aims.length) o m.aims (f i) (tr f T) := by rw [size];exact q.map a t
  exact (r.get top ij).2 _ _ top eq e Y Q

theorem root_stack_many (q : Allows (rooted x.aims.length) x.site x.aims i T)
    (u : Moves rootStackWorld OnRootStack x i j E) (ad : i+T.length=j) (hi : rootStackWorld.top x < i) (k) :
    Allows (rooted x.aims.length) x.site x.aims i (T++copies j E k) := by
  induction k with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ k ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact root_stack_extend ih (u.slide hi (by have := q.1;omega) _) (by rw [List.length_append,copies_len];omega)

theorem root_stack_rules : Rules rootStackWorld OnRootStack := by
  constructor
  · intro x i j S T hi eq ad y q
    change StackMark at x
    have ci := x.base_bound.trans_lt hi
    have low : ∀ a∈x.aims,a < i := fun _ h=>(x.mem_bound h).trans_lt hi
    apply ready_step
    intro V _ b v _
    rw [←List.append_assoc,←List.append_assoc V] at v
    have br := read (D:=T) (U:=V++S) (b:=i) (i:=j) (by have := x.site.ord.2.2;omega)
      (by rw [List.length_append];omega) (by rwa [←List.append_assoc])
    exact ⟨_,by simpa only [List.append_assoc] using br,
      fun m=>⟨_,rfl,(rooted_usable _).rich (q.repeat (rooted_usable _) ci low eq y _)⟩⟩
  intro x i j E e S T hi eq ad y q
  change StackMark at x
  apply ready_step
  intro V ctx b v s
  rw [←List.append_assoc] at v s
  have ctx' : StackMark.rootReal x (V++(S++T)) :=
    ⟨V,S,ctx,b,y,by rw [←List.append_assoc];exact List.prefix_append ..⟩
  obtain ⟨p,r,k⟩ := e _ ctx' (by simp only [List.length_append];omega) v s
  refine ⟨p,by rw [←List.append_assoc];exact r,fun m=>?_⟩
  obtain ⟨F,u,a,z⟩ := k m
  exact ⟨_,by rw [a];simp only [List.append_assoc],(rooted_usable _).rich ((rooted_usable _).close (root_stack_many q z ad hi (u+1)) eq y)⟩

/-- Arbitrary stack depth is interpreted without
an induction on the number of visits to the
reflecting site, or a bound on the return pattern. -/
theorem reflect_root_stack (q : Red (sample root_stack_per x).world [] i j E) : OnRootStack x i j E :=
  reflect_red root_stack_per x q _ root_stack_rules

#print axioms root_stack_rules
#print axioms reflect_root_stack
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
