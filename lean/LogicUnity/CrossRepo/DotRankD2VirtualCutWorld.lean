import LogicUnity.CrossRepo.DotRankD2VirtualExcessRead
import LogicUnity.Lanes.AstraA7.OrbitAllNativeStages

/-! A rooted cut, rather than an independently rooted last mark.
The newest named address is merely a terminal cut: all older
intervals are certified, but no row at the cut is assumed. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

def StackMark.cutReal (x:StackMark) (P:Pat) : Prop :=
  ∃ V S,x.site.real V ∧ V.length+1=x.site.c ∧
    rooted x.aims.tail.length x.site x.aims.tail S ∧
    x.site.c+S.length=x.aims.headD x.site.c ∧ V++S<+:P

def cutStackWorld : World :=
  { stackWorld with real:=StackMark.cutReal }

theorem cut_stack_per : Persistent cutStackWorld := by
  rintro x P Q ⟨V,S,r,pin,w,ad,pre⟩ u
  exact ⟨V,S,r,pin,w,ad,pre.trans u⟩

theorem cut_stack_forget (x:StackMark) : View arena x.site cutStackWorld x := by
  refine ⟨fun l y=>l=y.site,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ x rfl
    exact x.base_bound
  · rintro _ x _ rfl ⟨V,S,real,_,_,_,pre⟩
    exact arena_per _ _ _ real ((List.prefix_append V S).trans pre)
  · rintro _ _ y _ rfl m
    exact ⟨y.site,m.site,rfl⟩

def StackMark.dropTop (x:StackMark) : StackMark :=
  ⟨x.site,x.aims.tail,fun u hu=>x.earlier u ((List.tail_sublist _).subset hu),x.order.tail⟩

theorem cut_stack_older_view (x:StackMark) : View rootStackWorld (StackMark.dropTop x) cutStackWorld x := by
  refine ⟨fun u y=>u=(StackMark.dropTop y),⟨?_,?_,?_⟩,rfl⟩
  · rintro _ y rfl
    change y.aims.tail.headD y.site.c≤y.aims.headD y.site.c
    cases h:y.aims.tail with
    | nil => simpa [h] using y.base_bound
    | cons a B =>
      change a≤y.aims.headD y.site.c
      apply y.mem_bound
      apply (List.tail_sublist _).subset
      rw [h]
      simp
  · rintro _ y P rfl ⟨V,S,real,pin,proof,len,pre⟩
    exact ⟨V,S,real,pin,proof,pre⟩
  · rintro _ y z f rfl m
    refine ⟨(StackMark.dropTop z),⟨m.site,?_⟩,rfl⟩
    change y.aims.tail.map f=z.aims.tail
    rw [List.map_tail,m.aims]

/-- The actual interval ending at ANY named cut exists as a
rooted proof of its older part, without assuming the cut row. -/
theorem cut_interval {x:StackMark} {P:Pat} (real:StackMark.cutReal x P)
    {H B:List ℕ} {j i:ℕ} (shape:x.aims=H++j::i::B) :
    ∃ V S,x.site.real V ∧ V.length+1=x.site.c ∧
      rooted (B.length+1) x.site (i::B) S ∧ x.site.c+S.length=j ∧ V++S<+:P := by
  obtain ⟨V,S,ctx,pin,proof,len,pre⟩:=real
  cases H with
  | nil =>
    have sh:x.aims=j::i::B:=by simpa using shape
    rw [sh] at proof len
    simpa using
      (show ∃ V S,x.site.real V ∧ V.length+1=x.site.c ∧
        rooted (B.length+1) x.site (i::B) S ∧ x.site.c+S.length=j ∧ V++S<+:P from
        ⟨V,S,ctx,pin,proof,len,pre⟩)
  | cons a H =>
    have sh:x.aims=a::(H++j::i::B):=by simpa only [List.cons_append] using shape
    rw [sh] at proof
    change rooted (H++j::i::B).length x.site (H++j::i::B) S at proof
    obtain ⟨Q,qs,rq⟩:=rooted_drop_newer H proof
    change rooted (B.length+1+1) x.site (j::i::B) Q at rq
    obtain ⟨_,_,A,D,rfl,ad,seed,_,_⟩:=rq
    exact ⟨V,A,ctx,pin,seed,ad,
      ((List.prefix_append_right_inj V).mpr ((List.prefix_append A D).trans qs)).trans pre⟩

/-- Adjacent marked source interval with terminal endpoint,
including the literal portable support and replay function. -/
theorem terminal_interval_world_replay {l:Site} {i j:ℕ} {B:List ℕ} {S:Pat}
    (w:rooted (B.length+1) l (i::B) S) (endAt:l.c+S.length=j) :
    ∃ A D,S=A++D ∧ l.c+A.length=i ∧ i+D.length=j ∧ StackPortable l B i D ∧
      (∀ r∈D,suitable r.1=true → l.c≤gapHi r) ∧
      ∀ o f,Across l o f → Tail i f → o.c<f i → (∀ a∈B,f a<f i) → 
        ∀ K,o.c+K.length=f i → rooted B.length o (B.map f) K → 
          rooted (B.length+1) o ((i::B).map f) (K++tr f D) := by
  have w' : rooted (B.length+1) l ([]++i::B) S := w
  obtain ⟨A,D,rfl,ai,seed,pos,replay⟩:=rooted_join_from_replay [] B w'
  have go : Allows (rooted B.length) l B i D :=
    ⟨pos,fun o f a t ci low K ad k=>((rooted_usable _).rich (replay o f a t ci low K ad k)).get⟩
  have cert := rooted_order w
  have below : ∀ a∈B,a < i := (List.pairwise_cons.mp cert.2.1).1
  have il : l.c< i := cert.2.2 _ (by simp)
  have rich := (rooted_usable _).rich ((rooted_usable _).close go ai seed)
  refine ⟨A,D,rfl,ai,?_,rooted_stack_portable seed go il below ai,
    fun r m=>rich.get.high r (List.mem_append_right _ m),replay⟩
  simp only [List.length_append] at endAt
  omega

#print axioms cut_stack_older_view
#print axioms cut_interval
#print axioms terminal_interval_world_replay
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
