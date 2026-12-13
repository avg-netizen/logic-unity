import LogicUnity.Lanes.AstraA7.OrbitDonorWorld

/-! A finite list of live aims can be sampled as one
world. Neither its depth nor the widths of the live
frames occur in the interpreter. Its realizations
carry the actual actions of the frames at each aim,
not just the addresses or particular row contents. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
variable {f g : ℕ→ℕ} {P Q S T E : Pat} {l : Site} {L : List ℕ} {n i j : ℕ}

theorem levels.order_data (w : levels n l L S) :
    L.length=n ∧ L.Pairwise (fun a b=>b < a) ∧ ∀ u∈L,l.c < u := by
  induction n generalizing L S with
  | zero =>
    obtain ⟨rfl,_⟩ := w
    simp
  | succ n ih =>
    cases L with
    | nil => exact False.elim w
    | cons c L =>
      obtain ⟨ci,old,A,B,rfl,ad,y,f⟩ := w
      obtain ⟨size,ord,low⟩ := ih y
      refine ⟨by simp [size],List.pairwise_cons.mpr ⟨old,ord⟩,?_⟩
      intro u mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ci
      · exact low _ mem

structure StackMark where
  site : Site
  aims : List ℕ
  earlier : ∀ u∈aims,site.c < u
  order : aims.Pairwise (fun a b=>b < a)

theorem StackMark.mem_bound (x : StackMark) {v : ℕ} (h : v∈x.aims) :
    v≤x.aims.headD x.site.c := by
  cases e : x.aims with
  | nil => simp [e] at h
  | cons w L =>
    rw [List.headD_cons]
    rw [e] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact le_rfl
    · have a := x.order
      rw [e,List.pairwise_cons] at a
      exact (a.1 _ h).le

theorem StackMark.base_bound (x : StackMark) : x.site.c≤x.aims.headD x.site.c := by
  cases e : x.aims with
  | nil => simp [e]
  | cons w L =>
    rw [List.headD_cons]
    exact (x.earlier w (by simp [e])).le

def StackMark.real (x : StackMark) (P : Pat) : Prop :=
  ∃ V S,x.site.real V ∧ V.length+1=x.site.c ∧
    levels x.aims.length x.site x.aims S ∧ V++S <+: P

structure StackMap (x y : StackMark) (f : ℕ→ℕ) : Prop where
  site : Across x.site y.site f
  aims : x.aims.map f=y.aims

variable {x y z : StackMark}

theorem StackMap.comp (a : StackMap x y f) (b : StackMap y z g) :
    StackMap x z (g ∘ f) := ⟨a.site.comp b.site,by rw [←List.map_map,a.aims,b.aims]⟩

def stackWorld : World where
  Ctx := StackMark
  top x := x.aims.headD x.site.c
  real := StackMark.real
  mor := StackMap
  high x := x.site.ord.2.2.trans x.base_bound
  fix := by
    intro x f same
    refine ⟨Across.fixed x.site (fun u h=>same u (h.trans x.base_bound)),?_⟩
    conv_rhs => rw [←List.map_id x.aims]
    exact List.map_congr_left (fun _ h=>same _ (x.mem_bound h))
  comp := StackMap.comp

theorem stack_per : Persistent stackWorld := by
  rintro x P Q ⟨V,S,r,a,w,p⟩ u
  exact ⟨V,S,r,a,w,p.trans u⟩

theorem stack_forget (x : StackMark) : View arena x.site stackWorld x := by
  refine ⟨fun l y=>l=y.site,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ x rfl
    exact x.base_bound
  · rintro _ x _ rfl ⟨V,S,real,_,_,pre⟩
    exact arena_per _ _ _ real ((List.prefix_append V S).trans pre)
  rintro _ _ y _ rfl m
  exact ⟨y.site,m.site,rfl⟩

theorem stack_free (x : StackMark) (u : ℕ) (a : x.site.h<u) (b : u<x.site.b) :
    2<u ∧ ∀ f : ℕ→ℕ,(∀ v,v≠u → f v=v) → stackWorld.mor x x f := by
  obtain ⟨lo,r⟩ := site_free x.site u a b
  refine ⟨lo,fun f fixed=>⟨r f fixed,?_⟩⟩
  conv_rhs => rw [←List.map_id x.aims]
  exact List.map_congr_left fun v h=>fixed _ (by have := x.earlier _ h;have := x.site.ord.2.1;omega)

def OnStack : Check stackWorld := fun (x : StackMark) i j E =>
  ∀ S T : Pat,(stackWorld.top x) < i → x.site.c+S.length=i → i+T.length=j →
    levels x.aims.length x.site x.aims S →
    Allows (levels x.aims.length) x.site x.aims i T → Ready x.site (S++T++E)

theorem stack_extend (q : Allows (levels x.aims.length) x.site x.aims i T)
    (u : Moves stackWorld OnStack x i j E) (ad : i+T.length=j) :
    Allows (levels x.aims.length) x.site x.aims i (T++E) := by
  have := q.1
  refine ⟨by simp;omega,fun o f a t hi low S eq y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have e : f i+(tr f T).length=f j := by rw [tr_len,←t.add,ad]
  have ij : f i<f j := by rw [tr_len] at e;omega
  obtain ⟨ln,ord,lo⟩ := y.order_data
  let m : StackMark := ⟨o,x.aims.map f,lo,ord⟩
  have size : m.aims.length=x.aims.length := ln
  have top : stackWorld.top m < f i := by
    change ((x.aims.map f).headD o.c)<f i
    cases h : x.aims with
    | nil => simp [h,hi]
    | cons w W =>
      simp only [h,List.map_cons,List.headD_cons]
      exact low _ (by simp [h])
  have r := u.map (show Map stackWorld x m i j f from ⟨t.after (by omega),⟨a,rfl⟩,top,ij⟩)
  have w := q.2 _ _ a t hi low _ eq y
  have bc := o.ord.2.1
  refine ⟨w.anchor.append _,r.avoid top ij w.safe (by omega) (stack_free m),?_,?_⟩
  · intro t ht su
    rcases List.mem_append.mp ht with ht|ht
    · exact w.high _ ht su
    exact (hi.trans ij).le.trans (((r.get top ij).1 _ ht).2 su)
  have Y : levels m.aims.length o m.aims S := by rw [size];exact y
  have Q : Allows (levels m.aims.length) o m.aims (f i) (tr f T) := by rw [size];exact q.map a t
  exact (r.get top ij).2 _ _ top eq e Y Q

theorem stack_many (q : Allows (levels x.aims.length) x.site x.aims i T)
    (u : Moves stackWorld OnStack x i j E) (ad : i+T.length=j) (hi : stackWorld.top x < i) (k) :
    Allows (levels x.aims.length) x.site x.aims i (T++copies j E k) := by
  induction k with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ k ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact stack_extend ih (u.slide hi (by have := q.1;omega) _) (by rw [List.length_append,copies_len];omega)

theorem stack_rules : Rules stackWorld OnStack := by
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
      fun m=>⟨_,rfl,(q.repeat (levels_usable _) ci low eq y _).rich⟩⟩
  intro x i j E e S T hi eq ad y q
  change StackMark at x
  apply ready_step
  intro V ctx b v s
  rw [←List.append_assoc] at v s
  have ctx' : StackMark.real x (V++(S++T)) :=
    ⟨V,S,ctx,b,y,by rw [←List.append_assoc];exact List.prefix_append ..⟩
  obtain ⟨p,r,k⟩ := e _ ctx' (by simp only [List.length_append];omega) v s
  refine ⟨p,by rw [←List.append_assoc];exact r,fun m=>?_⟩
  obtain ⟨F,u,a,z⟩ := k m
  exact ⟨_,by rw [a];simp only [List.append_assoc],((stack_many q z ad hi (u+1)).more eq y).rich⟩

/-- Arbitrary stack depth is interpreted without
an induction on the number of visits to the
reflecting site, or a bound on the return pattern. -/
theorem reflect_stack (q : Red (sample stack_per x).world [] i j E) : OnStack x i j E :=
  reflect_red stack_per x q _ stack_rules

#print axioms stack_rules
#print axioms reflect_stack
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
