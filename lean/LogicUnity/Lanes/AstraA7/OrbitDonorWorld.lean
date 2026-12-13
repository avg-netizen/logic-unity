import LogicUnity.Lanes.AstraA7.OrbitPortableRead

/-! A saved world can retain a live proof of the
donor action instead of fixed packet rows. Its two
endpoints move independently: in a new history the
read may have different contents and greater width.
What persists is the lower interpreter layer. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy RawReplicaSweep
open LogicUnity.Lanes.AstraA
variable {f g : ℕ→ℕ} {P Q : Pat}

structure DonorMark where
  mark : Mark
  stop : ℕ
  late : mark.aim < stop

def DonorMark.real (x : DonorMark) (P : Pat) : Prop :=
  ∃ V A D,x.mark.site.real V ∧ V.length+1=x.mark.site.c ∧
    x.mark.site.c+A.length=x.mark.aim ∧ x.mark.aim+D.length=x.stop ∧
    AnchorRich x.mark.site A ∧ Allows (levels 0) x.mark.site [] x.mark.aim D ∧
    (V++A)++D <+: P

structure DonorMap (x y : DonorMark) (f : ℕ→ℕ) : Prop where
  marked : anchorMarked.mor x.mark y.mark f
  endpoint : f x.stop=y.stop

variable {x y z : DonorMark}
theorem DonorMap.comp (a : DonorMap x y f) (b : DonorMap y z g) :
    DonorMap x z (g ∘ f) := ⟨anchorMarked.comp a.marked b.marked,by simp [a.endpoint,b.endpoint]⟩

def donorWorld : World where
  Ctx := DonorMark
  top x := x.stop
  real := DonorMark.real
  mor := DonorMap
  high x := (x.mark.site.ord.2.2.trans x.mark.lt.le).trans x.late.le
  fix := by
    intro x f same
    exact ⟨anchorMarked.fix (fun u h=>same u (h.trans x.late.le)),same _ le_rfl⟩
  comp := DonorMap.comp

theorem donor_per : Persistent donorWorld := by
  intro x P Q h pr
  obtain ⟨V,A,D,vr,pin,a,b,r,d,p⟩ := h
  exact ⟨V,A,D,vr,pin,a,b,r,d,p.trans pr⟩

theorem donor_forget (x : DonorMark) : View anchorMarked x.mark donorWorld x := by
  refine ⟨fun m y=>m=y.mark,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ y rfl
    exact y.late.le
  · rintro _ y P rfl ⟨V,A,D,vr,pin,a,b,r,d,p⟩
    exact ⟨V,A,vr,pin,a,r,(List.prefix_append ..).trans p⟩
  rintro _ y z f rfl a
  exact ⟨z.mark,a.marked,rfl⟩

theorem two_levels_real {x : DonorMark} {S V : Pat}
    (v : x.mark.site.real V) (ad : V.length+1=x.mark.site.c)
    (level : levels 2 x.mark.site [x.stop,x.mark.aim] S) :
    DonorMark.real x (V++S) := by
  obtain ⟨_,_,A,T,rfl,pin,y,_⟩ := level
  obtain ⟨_,_,B,D,rfl,enter,y0,d⟩ := y
  refine ⟨V,B,D,v,ad,enter,?_,y0.2,d,?_⟩
  · rw [List.length_append] at pin;omega
  · rw [←List.append_assoc V (B++D) T,←List.append_assoc V B D]
    exact List.prefix_append ..

def OnDonor : Check donorWorld := fun (x : DonorMark) i j E =>
  ∀ S T : Pat,x.stop < i → x.mark.site.c+S.length=i → i+T.length=j →
    levels 2 x.mark.site [x.stop,x.mark.aim] S →
    Allows (levels 2) x.mark.site [x.stop,x.mark.aim] i T → Ready x.mark.site (S++T++E)

variable {i j : ℕ} {T E : Pat}
theorem donor_extend (q : Allows (levels 2) x.mark.site [x.stop,x.mark.aim] i T)
    (u : Moves donorWorld OnDonor x i j E) (ad : i+T.length=j) :
    Allows (levels 2) x.mark.site [x.stop,x.mark.aim] i (T++E) := by
  have := q.1
  refine ⟨by simp;omega,fun o f a t hi low S eq y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have e : f i+(tr f T).length=f j := by rw [tr_len,←t.add,ad]
  have ij : f i < f j := by rw [tr_len] at e;omega
  have mem : f x.mark.aim∈[x.stop,x.mark.aim].map f := by simp
  have order : f x.mark.aim < f x.stop := y.2.1 _ (by simp)
  let m : Mark := ⟨o,f x.mark.aim,(y.source mem).1⟩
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

theorem donor_many (q : Allows (levels 2) x.mark.site [x.stop,x.mark.aim] i T)
    (u : Moves donorWorld OnDonor x i j E) (ad : i+T.length=j) (hi : x.stop < i) (k) :
    Allows (levels 2) x.mark.site [x.stop,x.mark.aim] i (T++copies j E k) := by
  induction k with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ k ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact donor_extend ih (u.slide hi (by have := q.1;omega) _) (by rw [List.length_append,copies_len];omega)

theorem donor_rules : Rules donorWorld OnDonor := by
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
    exact ⟨_,rfl,(q.repeat (levels_usable _) ci low eq y _).rich⟩
  intro x i j E e S T hi eq ad y q
  change DonorMark at x
  apply ready_step
  intro V ctx b v s
  rw [←List.append_assoc] at v s
  have ctx' : DonorMark.real x (V++(S++T)) :=
    donor_per x _ _ (two_levels_real ctx b y) (by rw [←List.append_assoc];exact List.prefix_append ..)
  obtain ⟨p,r,k⟩ := e _ ctx' (by simp only [List.length_append];omega) v s
  refine ⟨p,by rw [←List.append_assoc];exact r,fun m=>?_⟩
  obtain ⟨F,u,a,z⟩ := k m
  exact ⟨_,by rw [a];simp only [List.append_assoc],((donor_many q z ad hi (u+1)).more eq y).rich⟩

#print axioms donor_rules
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
