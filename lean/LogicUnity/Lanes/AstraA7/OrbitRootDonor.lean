import LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay

/-! The same two-aim Red proof can be consumed at a rooted
stack. At depth two the actual donor still depends only on
the ordinary zero-layer action between its two aims. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy RawReplicaSweep
open LogicUnity.Lanes.AstraA
variable {f g : ℕ→ℕ} {P Q : Pat}


theorem two_rooted_real {x : DonorMark} {S V : Pat}
    (v : x.mark.site.real V) (ad : V.length+1=x.mark.site.c)
    (level : rooted 2 x.mark.site [x.stop,x.mark.aim] S) :
    DonorMark.real x (V++S) := by
  obtain ⟨_,_,A,T,rfl,pin,y,_,_⟩ := level
  obtain ⟨_,_,B,D,rfl,enter,y0,d,_⟩ := y
  refine ⟨V,B,D,v,ad,enter,?_,y0.2,d,?_⟩
  · rw [List.length_append] at pin;omega
  · rw [←List.append_assoc V (B++D) T,←List.append_assoc V B D]
    exact List.prefix_append ..

variable {x : DonorMark} {i j : ℕ} {T E : Pat}
def OnRootDonor : Check donorWorld := fun (x : DonorMark) i j E =>
  ∀ S T : Pat,x.stop < i → x.mark.site.c+S.length=i → i+T.length=j →
    rooted 2 x.mark.site [x.stop,x.mark.aim] S →
    Allows (rooted 2) x.mark.site [x.stop,x.mark.aim] i T → Ready x.mark.site (S++T++E)

variable {i j : ℕ} {T E : Pat}
theorem root_donor_extend (q : Allows (rooted 2) x.mark.site [x.stop,x.mark.aim] i T)
    (u : Moves donorWorld OnRootDonor x i j E) (ad : i+T.length=j) :
    Allows (rooted 2) x.mark.site [x.stop,x.mark.aim] i (T++E) := by
  have := q.1
  refine ⟨by simp;omega,fun o f a t hi low S eq y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have e : f i+(tr f T).length=f j := by rw [tr_len,←t.add,ad]
  have ij : f i < f j := by rw [tr_len] at e;omega
  have mem : f x.mark.aim∈[x.stop,x.mark.aim].map f := by simp
  have order : f x.mark.aim < f x.stop := y.2.1 _ (by simp)
  let m : Mark := ⟨o,f x.mark.aim,(rooted_order y).2.2 _ mem⟩
  let z : DonorMark := ⟨m,f x.stop,order⟩
  have lt := low x.stop (by simp)
  have r := u.map (show Map donorWorld x z i j f from ⟨t.after (by omega),⟨⟨a,rfl⟩,rfl⟩,lt,ij⟩)
  have w := q.2 _ _ a t hi low _ eq y
  have bc := o.ord.2.1
  have free : ∀ b,o.h < b → b < o.b → 2 < b ∧
      ∀ a : ℕ→ℕ,(∀ u,u≠b → a u=u) → donorWorld.mor z z a := by
    intro b h g
    have ll := (marked_free m b h g)
    refine ⟨ll.1,fun ff fixed=>⟨ll.2 _ fixed,fixed _ ?_⟩⟩
    change f x.stop≠b
    have := m.lt
    change o.c < f x.mark.aim at this
    omega
  refine ⟨w.anchor.append _,r.avoid lt ij w.safe (by omega) free,
    ?_,(r.get lt ij).2 _ _ lt eq e y (q.map a t)⟩
  intro t ht su
  rcases List.mem_append.mp ht with v|v
  · exact w.high _ v su
  exact (hi.trans ij).le.trans (((r.get lt ij).1 _ v).2 su)

theorem root_donor_many (q : Allows (rooted 2) x.mark.site [x.stop,x.mark.aim] i T)
    (u : Moves donorWorld OnRootDonor x i j E) (ad : i+T.length=j) (hi : x.stop < i) (k) :
    Allows (rooted 2) x.mark.site [x.stop,x.mark.aim] i (T++copies j E k) := by
  induction k with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ k ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact root_donor_extend ih (u.slide hi (by have := q.1;omega) _) (by rw [List.length_append,copies_len];omega)

theorem root_donor_rules : Rules donorWorld OnRootDonor := by
  constructor
  · intro x i j S T hi eq ad y q
    change DonorMark at x
    have ci := y.1.trans hi
    have low : ∀ a∈[x.stop,x.mark.aim],a < i := by simp;have := x.late;omega
    apply ready_step
    intro V _ b v _
    rw [←List.append_assoc,←List.append_assoc V] at v
    have u := read (D:=T) (U:=V++S) (b:=i) (i:=j) (by have := x.mark.site.ord.2.2;omega)
      (by rw [List.length_append];omega) (by rwa [←List.append_assoc])
    refine ⟨_,by simpa only [List.append_assoc] using u,fun m=>?_⟩
    exact ⟨_,rfl,(rooted_usable _).rich (q.repeat (rooted_usable _) ci low eq y _)⟩
  intro x i j E e S T hi eq ad y q
  change DonorMark at x
  apply ready_step
  intro V ctx b v s
  rw [←List.append_assoc] at v s
  have ctx' : DonorMark.real x (V++(S++T)) :=
    donor_per x _ _ (two_rooted_real ctx b y) (by rw [←List.append_assoc];exact List.prefix_append ..)
  obtain ⟨p,r,k⟩ := e _ ctx' (by simp only [List.length_append];omega) v s
  refine ⟨p,by rw [←List.append_assoc];exact r,fun m=>?_⟩
  obtain ⟨F,u,a,z⟩ := k m
  exact ⟨_,by rw [a];simp only [List.append_assoc],(rooted_usable _).rich ((rooted_usable _).close (root_donor_many q z ad hi (u+1)) eq y)⟩

#print axioms root_donor_rules
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
