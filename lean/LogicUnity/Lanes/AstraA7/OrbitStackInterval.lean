import LogicUnity.Lanes.AstraA7.OrbitStackProjection

/-! A read can cross arbitrarily many intermediate
live aims. The composite action actually rebuilds
those intervening stack frames in the recipient,
rather than presuming their old addresses still
name valid donors. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
variable {l : Site} {S : Pat} {n i j : ℕ}

theorem levels.join_from_replay (I B : List ℕ) (w : levels n l (I++i::B) S) :
    ∃ A D,S=A++D ∧ l.c+A.length=i ∧ levels B.length l B A ∧ 0<D.length ∧
      ∀ o f,Across l o f → Tail i f → o.c < f i → (∀ a∈B,f a < f i) →
        ∀ K,o.c+K.length=f i → levels B.length o (B.map f) K →
          levels n o ((I++i::B).map f) (K++tr f D) := by
  induction I generalizing n S with
  | nil =>
    change levels n l (i::B) S at w
    have ln := w.order_data.1
    have e : n=B.length+1 := by simp at ln;omega
    subst n
    obtain ⟨_,_,A,D,rfl,ad,y,q⟩ := w
    refine ⟨A,D,rfl,ad,y,q.1,fun o f a t h low K pin k=>?_⟩
    exact ⟨h,by simpa using low,_,_,rfl,pin,k,q.map a t⟩
  | cons j I ih =>
    change levels n l (j::(I++i::B)) S at w
    cases n with
    | zero => have e := w.1;contradiction
    | succ n =>
      obtain ⟨_,low',Z,D,rfl,ad,y,q⟩ := w
      obtain ⟨A,B0,rfl,base,c,pos,replay⟩ := ih y
      have ij := low' i (by simp)
      refine ⟨A,B0++D,List.append_assoc ..,base,c,by simp;omega,
        fun o f a t h low K kpin k=>?_⟩
      have len : i+B0.length=j := by rw [List.length_append] at ad;omega
      have fj : f i+B0.length=f j := by rw [←t.add,len]
      have fast : f i < f j := by omega
      have upper : ∀ u∈I++i::B,f u < f j := by
        intro u mu
        rcases List.mem_append.mp mu with old|m
        · have qord := (List.pairwise_append.mp y.order_data.2.1).2.2 u old i (by simp)
          have uj := low' u (List.mem_append_left _ old)
          rw [t.up _ qord.le,t.up _ ij.le]
          omega
        · rcases List.mem_cons.mp m with rfl|m
          · exact fast
          · exact (low _ m).trans fast
      rw [tr_add,←List.append_assoc]
      change levels (n+1) o (f j :: (I++i::B).map f) _
      refine ⟨h.trans fast,?_,_,_,rfl,?_,replay o f a t h low K kpin k,q.map a (t.after ij.le)⟩
      · intro v mv
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
        exact upper _ mu
      · rw [List.length_append,tr_len]
        omega

theorem levels.join_from (I B : List ℕ) (w : levels n l (I++i::B) S) :
    ∃ A D,S=A++D ∧ l.c+A.length=i ∧ levels B.length l B A ∧ Allows (levels B.length) l B i D := by
  obtain ⟨A,D,rfl,ad,y,p,replay⟩ := w.join_from_replay I B
  exact ⟨A,D,rfl,ad,y,p,fun o f a t hi low K kpin k=>
    (replay o f a t hi low K kpin k).rich.get⟩

theorem levels.interval (H I B : List ℕ) (w : levels n l (H++j::(I++i::B)) S) :
    ∃ A D,A++D<+:S ∧ l.c+A.length=i ∧ i+D.length=j ∧
      levels B.length l B A ∧ Allows (levels B.length) l B i D := by
  obtain ⟨F,pre,q⟩ := w.drop_newer H
  obtain ⟨_,_,P,T,rfl,pin,v,_⟩ := q
  obtain ⟨A,D,rfl,ai,y,d⟩ := v.join_from I B
  refine ⟨A,D,(List.prefix_append ..).trans pre,ai,?_,y,d⟩
  rw [List.length_append] at pin
  omega

/-- Even a moving read spanning any number of
intervening aims has a portable action on just
the genuinely older live names. -/
theorem stack_interval_donor (H I B : List ℕ) (w : levels n l (H++j::(I++i::B)) S) :
    ∃ A D,A++D<+:S ∧ l.c+A.length=i ∧ i+D.length=j ∧
      levels B.length l B A ∧ Allows (levels B.length) l B i D ∧ StackPortable l B i D := by
  obtain ⟨A,D,p,ai,dj,a,d⟩ := w.interval H I B
  have cert := w.order_data
  have m : i∈H++j::(I++i::B) := by simp
  have ord := (List.pairwise_append.mp cert.2.1).2.1
  have ord' := (List.pairwise_cons.mp ord).2
  have under := (List.pairwise_append.mp ord').2.1
  have lo : ∀ u∈B,u < i := (List.pairwise_cons.mp under).1
  exact ⟨A,D,p,ai,dj,a,d,allows_stack_portable a d (cert.2.2 _ m) lo ai⟩

#print axioms stack_interval_donor
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
