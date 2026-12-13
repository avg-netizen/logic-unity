import LogicUnity.Lanes.AstraA7.OrbitStackWorld

/-! The accessibility evidence between adjacent
saved aims may itself be a higher-layer action.
Extract that action even below arbitrarily many
newer saves. A support theorem then excludes all
unrecorded live names regardless of stack depth. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
variable {l o : Site} {S D : Pat} {L : List ℕ} {n i j : ℕ} {f : ℕ→ℕ}

theorem levels.map (p : levels n l L S) (a : Across l o f) (t : Tail l.c f) :
    levels n o (L.map f) (tr f S) := by
  induction n generalizing L S with
  | zero =>
    obtain ⟨rfl,p⟩ := p
    exact ⟨rfl,p.map a t⟩
  | succ n ih =>
    cases L with
    | nil => exact False.elim p
    | cons i L =>
      obtain ⟨li,low,A,B,rfl,ad,v,q⟩ := p
      have same : o.c+(tr f A).length=f i := by rw [tr_len,←a.c,←t.add,ad]
      have lt : o.c<f i := by have := q.1;have := v.rich.pos;rw [tr_len] at same;omega
      rw [List.map_cons,tr_add]
      refine ⟨lt,?_,_,_,rfl,same,ih v,q.map a (t.after li.le)⟩
      intro v mv
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
      have below := low _ mu
      have bound := ‹levels n l L A›.order_data.2.2 u mu
      rw [t.up _ bound.le,t.up _ li.le]
      omega

theorem levels.adjacent (H B : List ℕ) (w : levels n l (H++j::i::B) S) :
    ∃ A D,A++D<+:S ∧ l.c+A.length=i ∧ i+D.length=j ∧
      levels B.length l B A ∧ Allows (levels B.length) l B i D := by
  induction H generalizing n S with
  | nil =>
    change levels n l (j::i::B) S at w
    have size := w.order_data.1
    have e : n=B.length+2 := by simp at size;omega
    subst n
    obtain ⟨_,_,U,T,rfl,uj,v,_⟩ := w
    obtain ⟨_,_,A,D,rfl,ai,a,d⟩ := v
    refine ⟨A,D,List.prefix_append ..,ai,?_,a,d⟩
    rw [List.length_append] at uj
    omega
  | cons h H ih =>
    change levels n l (h::(H++j::i::B)) S at w
    cases n with
    | zero =>
      have e := w.1
      contradiction
    | succ n =>
      obtain ⟨_,_,U,T,rfl,_,v,_⟩ := w
      obtain ⟨A,D,p,ai,dj,a,d⟩ := ih v
      exact ⟨A,D,p.trans (List.prefix_append ..),ai,dj,a,d⟩

def StackPortable (l : Site) (L : List ℕ) (i : ℕ) (D : Pat) : Prop :=
  ∀ r∈D,∀ x∈r.1,x<l.h ∨ x=l.h ∨ x=l.b ∨ x=l.c ∨ x∈L ∨ i≤x

theorem allows_stack_portable (seed : levels n l L S) (q : Allows (levels n) l L i D)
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
  have v := seed.map a0 t0
  have j0 : o.c+S.length=f i := by rw [fi,←gx,←t0.add,ad]
  have lo : ∀ u∈L,f u<f i := by
    intro u hu
    have a := seed.order_data.2.2 _ hu
    rw [show f u=g u from if_neg (fun (h : u=x)=>bad.2.2.2.2.1 (by rw [←h];exact hu)),fi,t0.up _ a.le,t0.up _ late.le]
    have := low _ hu
    omega
  have w := q.2 o f a tail (by have := seed.rich.pos;omega) lo (tr g S)
    (by rw [tr_len];exact j0) (maps.symm ▸ v)
  have cut := (w.safe (mapRow f r) (List.mem_append_right _ (List.mem_map_of_mem mem))).1
    (f x) (List.mem_map_of_mem input)
  rw [show f x=o.h+1 by simp [f]] at cut
  omega

/-- A saved stack exposes an actual donor carrying
only the base anchors, old live aims, and its own
tail. The donor theorem holds at arbitrary depth,
not just for the zero-layer read used in A-R936. -/
theorem stack_adjacent_donor (H B : List ℕ) (w : levels n l (H++j::i::B) S) :
    ∃ A D,A++D<+:S ∧ l.c+A.length=i ∧ i+D.length=j ∧
      levels B.length l B A ∧ Allows (levels B.length) l B i D ∧ StackPortable l B i D := by
  obtain ⟨A,D,p,ai,dj,a,d⟩ := w.adjacent H B
  have cert := w.order_data
  have m : i∈H++j::i::B := by simp
  have lo : ∀ u∈B,u < i := by
    have good := List.pairwise_cons.mp ((List.pairwise_cons.mp ((List.pairwise_append.mp cert.2.1).2.1)).2)
    exact good.1
  exact ⟨A,D,p,ai,dj,a,d,allows_stack_portable a d (cert.2.2 _ m) lo ai⟩

#print axioms stack_adjacent_donor
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
