import LogicUnity.Lanes.AstraA7.OrbitCapReplay

/-! A reusable frame can expose its first predecessor,
not just rankability and its live cut. Carry that actual
edge through sampled world moves and arbitrary extension.
This is what a wider cap can read, even when two actions
with the same addresses differ in their rows. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {l o : Site} {L : List ℕ} {S A B T V Z : Pat} {i j : ℕ} {f : ℕ→ℕ} {n : ℕ} {K : Env}

def RootHead (v : ℕ) (D : Pat) : Prop :=
  ∃ r W,D=r::W ∧ 3 ≤ r.1.length ∧ fromEnd r.1 3=v

theorem RootHead.append (h : RootHead i A) (B : Pat) : RootHead i (A++B) := by
  obtain ⟨r,W,rfl,e,p⟩ := h
  exact ⟨r,W++B,rfl,e,p⟩

theorem RootHead.map (h : RootHead i A) : RootHead (f i) (tr f A) := by
  obtain ⟨r,W,rfl,e,p⟩ := h
  refine ⟨mapRow f r,tr f W,rfl,by simpa [mapRow],?_⟩
  change fromEnd (r.1.map f) 3=f i
  rw [fromEnd_map f _ (by decide) e,p]

theorem RootHead.edge (h : RootHead i B) (ad : A.length+1=j) (pr : A++B<+:S) :
    predecessor S j=i := by
  obtain ⟨r,W,rfl,_,e⟩ := h
  have k : j-1<(A++r::W).length := by simp;omega
  obtain ⟨U,eU⟩ := pr
  unfold predecessor
  rw [←eU,List.getD_append _ _ _ _ k,show j-1=A.length by omega,
      List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  exact e

def rootPush (K : Env) : Env
  | l,i::L,S => l.c < i ∧ (∀ a∈L,a < i) ∧ ∃ A B,S=A++B ∧ l.c+A.length=i ∧
      K l L A ∧ Allows K l L i B ∧ RootHead (L.headD l.c) B
  | _,[],_ => False

def rooted : ℕ→Env
  | 0 => levels 0
  | n+1 => rootPush (rooted n)

theorem headD_relocate (a : Across l o f) (L : List ℕ) :
    (L.map f).headD o.c=f (L.headD l.c) := by
  cases L <;> simp [a.c]

theorem rooted_join (q : Allows (rootPush K) l (i::L) j T)
    (s : Allows K l L i B) (rh : RootHead (L.headD l.c) B) (ad : i+B.length=j) :
    Allows K l L i (B++T) := by
  have := s.1
  refine ⟨by simp;omega,fun o f a t h low S e k=>?_⟩
  rw [tr_add,←List.append_assoc]
  have j' : f i+B.length=f j := by rw [←t.add,ad]
  have H : RootHead ((L.map f).headD o.c) (tr f B) := by
    simpa only [headD_relocate a] using (rh.map (f:=f))
  exact q.2 _ _ a (t.after (by omega)) (by omega)
    (by intro x m;rcases List.mem_cons.mp m with rfl|m;omega;have := low _ m;omega)
    _ (by rw [List.length_append,tr_len];omega)
    ⟨h,by simpa using low,_,_,rfl,e,k,s.map a t,H⟩

theorem Usable.rootPush (u : Usable K) : Usable (Anchored.rootPush K) := by
  constructor
  · intro l L S y
    cases L with
    | nil => exact False.elim y
    | cons i L =>
      obtain ⟨_,_,A,B,rfl,e,t,q,_⟩ := y
      exact u.rich (u.close q e t)
  intro l L S i T q ad k
  cases L with
  | nil => exact False.elim k
  | cons c L =>
    obtain ⟨h,b,A,B,rfl,e,y,s,rh⟩ := k
    exact ⟨h,b,A,B++T,List.append_assoc ..,e,y,rooted_join q s rh (by rw [List.length_append] at ad;omega),
      rh.append _⟩

theorem rooted_usable (n : ℕ) : Usable (rooted n) := by
  induction n with
  | zero => exact levels_usable _
  | succ n ih => exact ih.rootPush

theorem rooted_order (w : rooted n l L S) :
    L.length=n ∧ L.Pairwise (fun a b=>b < a) ∧ ∀ u∈L,l.c < u := by
  induction n generalizing L S with
  | zero => obtain ⟨rfl,_⟩ := w; simp
  | succ n ih =>
    cases L with
    | nil => exact False.elim w
    | cons a L =>
      obtain ⟨ci,old,A,B,rfl,ad,q,_,_⟩ := w
      obtain ⟨size,ord,low⟩ := ih q
      refine ⟨by simp [size],List.pairwise_cons.mpr ⟨old,ord⟩,?_⟩
      intro u mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ci
      · exact low _ mem

theorem rooted_map (q : rooted n l L S) (a : Across l o f) (t : Tail l.c f) :
    rooted n o (L.map f) (tr f S) := by
  induction n generalizing L S with
  | zero =>
    obtain ⟨rfl,q⟩ := q
    exact ⟨rfl,q.map a t⟩
  | succ n ih =>
    cases L with
    | nil => exact False.elim q
    | cons i L =>
      obtain ⟨li,low,A,B,rfl,ad,v,q,rh⟩ := q
      have same : o.c+(tr f A).length=f i := by rw [tr_len,←a.c,←t.add,ad]
      have lt : o.c < f i := by have := (rooted_usable n).rich v |>.pos;rw [tr_len] at same;omega
      rw [List.map_cons,tr_add]
      refine ⟨lt,?_,_,_,rfl,same,ih v,q.map a (t.after li.le),?_⟩
      · intro v mv
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
        have below := low _ mu
        have bound := (rooted_order ‹rooted n l L A›).2.2 u mu
        rw [t.up _ bound.le,t.up _ li.le]
        omega
      · simpa only [headD_relocate a] using (rh.map (f:=f))

/-- The entire named predecessor chain is read from
the real tape at any cut beyond its rooted stack. -/
def Edges (P : Pat) (base : ℕ) : List ℕ→Prop
  | [] => True
  | i::L => predecessor P i=L.headD base ∧ Edges P base L

theorem rooted_edges (w : rooted n l L S) (pin : V.length+1=l.c) (pre : V++S<+:Z) :
    Edges Z l.c L := by
  induction n generalizing L S with
  | zero => obtain ⟨rfl,_⟩ := w; trivial
  | succ n ih =>
    cases L with
    | nil => exact False.elim w
    | cons i L =>
      obtain ⟨_,_,A,B,rfl,loc,v,_,h⟩ := w
      rw [←List.append_assoc] at pre
      exact ⟨h.edge (by simp only [List.length_append];omega) pre,
        ih v ((List.prefix_append ..).trans pre)⟩

#print axioms rooted_usable
#print axioms rooted_map
#print axioms rooted_edges
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
