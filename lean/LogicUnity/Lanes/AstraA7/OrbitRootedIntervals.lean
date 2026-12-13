import LogicUnity.Lanes.AstraA7.OrbitRootStackWorld

/-! A saved interval recreates both the frame actions and
their predecessor certificates at every transplanted aim. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
variable {l : Site} {S D : Pat} {n i j : ℕ} {L : List ℕ}

theorem rooted_join_from_replay (I B : List ℕ) (w : rooted n l (I++i::B) S) :
    ∃ A D,S=A++D ∧ l.c+A.length=i ∧ rooted B.length l B A ∧ 0<D.length ∧
      ∀ o f,Across l o f → Tail i f → o.c < f i → (∀ a∈B,f a < f i) →
        ∀ K,o.c+K.length=f i → rooted B.length o (B.map f) K →
          rooted n o ((I++i::B).map f) (K++tr f D) := by
  induction I generalizing n S with
  | nil =>
    change rooted n l (i::B) S at w
    have ln := (rooted_order w).1
    have e : n=B.length+1 := by simp at ln;omega
    subst n
    obtain ⟨_,_,A,D,rfl,ad,y,q,rh⟩ := w
    refine ⟨A,D,rfl,ad,y,q.1,fun o f a t h low K pin k=>?_⟩
    exact ⟨h,by simpa using low,_,_,rfl,pin,k,q.map a t,by simpa only [headD_relocate a] using rh.map (f:=f)⟩
  | cons j I ih =>
    change rooted n l (j::(I++i::B)) S at w
    cases n with
    | zero => have e := w.1;contradiction
    | succ n =>
      obtain ⟨_,low',Z,D,rfl,ad,y,q,rh⟩ := w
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
        · have qord := (List.pairwise_append.mp (rooted_order y).2.1).2.2 u old i (by simp)
          have uj := low' u (List.mem_append_left _ old)
          rw [t.up _ qord.le,t.up _ ij.le]
          omega
        · rcases List.mem_cons.mp m with rfl|m
          · exact fast
          · exact (low _ m).trans fast
      rw [tr_add,←List.append_assoc]
      change rooted (n+1) o (f j :: (I++i::B).map f) _
      refine ⟨h.trans fast,?_,_,_,rfl,?_,replay o f a t h low K kpin k,q.map a (t.after ij.le),?_⟩
      · intro v mv
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
        exact upper _ mu
      · rw [List.length_append,tr_len]
        omega
      · simpa only [headD_relocate a] using rh.map (f:=f)

theorem rooted_drop_newer (H : List ℕ) (q : rooted n l (H++L) S) :
    ∃ P,P<+:S ∧ rooted L.length l L P := by
  induction H generalizing n S with
  | nil =>
    change rooted n l L S at q
    exact ⟨S,List.prefix_refl _,(rooted_order q).1.symm ▸ q⟩
  | cons a H ih =>
    change rooted n l (a::(H++L)) S at q
    cases n with
    | zero => have e := q.1;contradiction
    | succ n =>
      obtain ⟨_,_,A,B,rfl,ad,q,_,_⟩ := q
      obtain ⟨P,p,v⟩ := ih q
      exact ⟨P,p.trans (List.prefix_append ..),v⟩

theorem rooted_stack_portable (seed : rooted n l L S) (q : Allows (rooted n) l L i D)
    (late : l.c < i) (low : ∀ a∈L,a < i) (ad : l.c+S.length=i) :
    StackPortable l L i D := by
  intro r mem x input
  by_contra! bad
  obtain ⟨o,gap,inf,move⟩ := spaced_receiver l i
  obtain ⟨hb,bc,_⟩ := l.ord
  let g := fun u => if l.c≤u then o.c+(u-l.c) else
    if u=l.h then o.h else if u=l.b then o.b else u
  let f := fun u => if u=x then o.h+1 else g u
  have gx : g l.c=o.c := by simp [g]
  have t0 : Tail l.c g := by
    refine ⟨by rw [gx];omega,?_⟩
    intro u hu
    rw [gx];simp [g,hu];omega
  have a0 : Across l o g := by
    apply move g
    · intro u h
      simp [g,show ¬l.c≤u by omega,show u≠l.h by omega,show u≠l.b by omega]
    · simp [g,show ¬l.c≤l.h by omega]
    · simp [g,show ¬l.c≤l.b by omega,hb.ne']
    · exact gx
  have a : Across l o f := by
    apply move f
    · intro u h
      simp [f,show u≠x by omega]
      simp [g,show ¬l.c≤u by omega,show u≠l.h by omega,show u≠l.b by omega]
    · simpa only [f,if_neg (Ne.symm bad.2.1)] using a0.h
    · simpa only [f,if_neg (Ne.symm bad.2.2.1)] using a0.b
    · simpa only [f,if_neg (Ne.symm bad.2.2.2.1)] using a0.c
  have fi : f i=g i := if_neg (by omega)
  have tail : Tail i f := by
    have t := t0.after late.le
    refine ⟨by rw [fi];exact t.le,?_⟩
    intro u hu
    rw [show f u=g u from if_neg (by omega),fi]
    exact t.up _ hu
  have maps : L.map f=L.map g := by
    apply List.map_congr_left
    intro u hu
    exact if_neg (fun (h : u=x)=>bad.2.2.2.2.1 (by rw [←h];exact hu))
  have v := rooted_map seed a0 t0
  have j0 : o.c+S.length=f i := by rw [fi,←gx,←t0.add,ad]
  have lo : ∀ u∈L,f u<f i := by
    intro u hu
    have a := (rooted_order seed).2.2 _ hu
    rw [show f u=g u from if_neg (fun (h : u=x)=>bad.2.2.2.2.1 (by rw [←h];exact hu)),fi,t0.up _ a.le,t0.up _ late.le]
    have := low _ hu
    omega
  have w := q.2 o f a tail (by have := ((rooted_usable _).rich seed).pos;omega) lo (tr g S)
    (by rw [tr_len];exact j0) (maps.symm ▸ v)
  have cut := (w.safe (mapRow f r) (List.mem_append_right _ (List.mem_map_of_mem mem))).1
    (f x) (List.mem_map_of_mem input)
  rw [show f x=o.h+1 by simp [f]] at cut
  omega

theorem rooted_interval_world_replay (H I B : List ℕ)
    (w : rooted n l (H++j::(I++i::B)) S) :
    ∃ A D,A++D<+:S ∧ l.c+A.length=i ∧ i+D.length=j ∧ StackPortable l B i D ∧
      (∀ r∈D,suitable r.1=true → l.c ≤ gapHi r) ∧
    ∀ o f,Across l o f → Tail i f → o.c < f i → (∀ a∈B,f a < f i) →
      ∀ K,o.c+K.length=f i → rooted B.length o (B.map f) K →
        rooted (I++i::B).length o ((I++i::B).map f) (K++tr f D) := by
  obtain ⟨F,pre,q⟩ := rooted_drop_newer H w
  change rooted ((I++i::B).length+1) l (j::(I++i::B)) F at q
  obtain ⟨_,_,P,T,rfl,pin,v,_,_⟩ := q
  obtain ⟨A,D,rfl,ai,seed,pos,replay⟩ := rooted_join_from_replay I B v
  have go : Allows (rooted B.length) l B i D :=
    ⟨pos,fun o f a t ci low K ad k=>((rooted_usable _).rich (replay o f a t ci low K ad k)).get⟩
  have cert := (rooted_order v)
  have im : i∈I++i::B := by simp
  have below : ∀ a∈B,a < i := (List.pairwise_cons.mp (List.pairwise_append.mp cert.2.1).2.1).1
  have rich := (rooted_usable _).rich ((rooted_usable _).close go ai seed)
  refine ⟨A,D,(List.prefix_append ..).trans pre,ai,?_,rooted_stack_portable seed go (cert.2.2 _ im) below ai,
    fun r m=>rich.get.high r (List.mem_append_right _ m),replay⟩
  rw [List.length_append] at pin
  omega

#print axioms rooted_interval_world_replay
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
