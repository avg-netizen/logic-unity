import LogicUnity.CrossRepo.WideNativeColdCopy

/-! All archived native copies preserve the same named
head and the same two completion endpoints. This applies
to arbitrary actual X choices as well as the final cold fan. -/
namespace LogicUnity.CrossRepo.WideNativeCompanionScope

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeX WideNativeTail WideReadChart WideArchiveStore
open LogicUnity.CrossRepo.WideCompletionWord WideXDrain WideWarmExit WideWarmRibbon WideMixedLimit WideArchiveFrame
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

def names (u v : ℕ) (D : Pat) : Prop :=
  ∀ r∈D,∀ x∈r.1,x=u ∨ x=v ∨ v+1≤x

def roots (u v : ℕ) (D : Pat) : Prop :=
  ∀ r∈D,suitable r.1=true → ∃ j l : ℕ,r=([u,v,v+1,j,l],2)

theorem names_append {u v : ℕ} {A B : Pat} (ha : names u v A) (hb : names u v B) :
    names u v (A++B) :=
  fun r m x hx=>(List.mem_append.mp m).elim (fun h=>ha r h x hx) (fun h=>hb r h x hx)

theorem roots_append {u v : ℕ} {A B : Pat} (ha : roots u v A) (hb : roots u v B) :
    roots u v (A++B) :=
  fun r m fit=>(List.mem_append.mp m).elim (fun h=>ha r h fit) (fun h=>hb r h fit)

theorem names_shift {u v p : ℕ} {D : Pat} (uv : u<v) (vp : v+1<p) (h : names u v D) (d : ℕ) :
    names u v (D.map (mapRow (sh p d))) := by
  intro r hr x hx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  rcases h s hs z hz with rfl|rfl|lo
  · exact Or.inl (if_pos (by omega))
  · exact Or.inr (Or.inl (if_pos (by omega)))
  · unfold sh
    split_ifs <;> omega

theorem roots_shift {u v p : ℕ} {D : Pat} (uv : u<v) (vp : v+1<p) (h : roots u v D) (d : ℕ) :
    roots u v (D.map (mapRow (sh p d))) := by
  intro r hr fit
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨j,l,rfl⟩ := h s hs (by simpa [mapRow,suitable] using fit)
  refine ⟨sh p d j,sh p d l,?_⟩
  simp only [mapRow,List.map_cons,List.map_nil,show sh p d u=u from if_pos (by omega),
    show sh p d v=v from if_pos (by omega),show sh p d (v+1)=v+1 from if_pos vp]

theorem body_names {u v a n : ℕ} (va : v+1<a) : names u v (bodyAt u v a n) := by
  intro r hr x hx
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  unfold nativeAt
  split_ifs <;> omega

theorem body_roots {u v a n : ℕ} (va : v+1<a) : roots u v (bodyAt u v a n) := by
  intro r hr fit
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have old : suitable s.1=true := by simpa [mapRow,suitable] using fit
  simp only [body,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl)|(band|rfl|rfl)
  · exact ⟨a,a+1,by simp [nodeRow,mapRow,nativeAt]⟩
  · refine ⟨a+1,a+2,?_⟩
    simp [nodeRow,mapRow,nativeAt]
  · rw [repeatWord_even n s band] at old
    cases old
  · simp [nodeRow,suitable] at old
  · simp [suitable] at old

theorem x_names (u v p c n : ℕ) (vp : v+1<p) (pc : p<c) : names u v (xRows u v p c n) := by
  induction n with
  | zero => simp [names,xRows]
  | succ n ih =>
    apply names_append ih
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp only [firstRow,X_head,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega

theorem x_roots (u v p c n : ℕ) : roots u v (xRows u v p c n) := by
  induction n with
  | zero => simp [roots,xRows]
  | succ n ih =>
    apply roots_append ih
    intro r hr fit
    obtain rfl := List.mem_singleton.mp hr
    simp [firstRow,X_head,suitable] at fit

theorem block_guards {u v n : ℕ} (F : XFrame u v n) {k : ℕ}
    (form : F.window=bodyAt u v F.owner k) (j : ℕ) :
    names u v (F.layout.blocks F.owner j) ∧ roots u v (F.layout.blocks F.owner j) ∧
      (∀ r∈F.layout.blocks F.owner j,∀ x∈r.1,x≤F.owner+F.layout.width*j) := by
  have named : names u v F.band := by
    rw [XFrame.band,form]
    exact names_append (body_names F.owner_lo) (x_names _ _ _ _ _ F.owner_lo F.nonempty)
  have guarded : roots u v F.band := by
    rw [XFrame.band,form]
    exact roots_append (body_roots F.owner_lo) (x_roots _ _ _ _ _)
  induction j with
  | zero => simp [Layout.blocks,names,roots]
  | succ j ih =>
    obtain ⟨oldNames,oldRoots,oldBound⟩ := ih
    rw [Layout.blocks]
    refine ⟨names_append oldNames (names_shift F.head_order F.owner_lo named _),
      roots_append oldRoots (roots_shift F.head_order F.owner_lo guarded _),?_⟩
    intro r hr x hx
    rcases List.mem_append.mp hr with old|last
    · have h := oldBound r old x hx
      rw [Nat.mul_succ]
      omega
    · have h := F.layout.bound (F.owner+F.layout.width*j) (by change F.owner≤_; omega) r last x hx
      rw [Nat.mul_succ]
      omega

structure Archive {u v n : ℕ} (Q : Pat) (F : XFrame u v n) (k : ℕ) where
  tape : Pat
  shape : F.older=Q++tape
  form : F.window=bodyAt u v F.owner k
  named : names u v tape
  guarded : roots u v tape
  bounded : ∀ r∈tape,∀ x∈r.1,x≤F.owner

def initial {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) (n : ℕ) :
    Archive C.fixed (nativeFrame C N n) N.index where
  tape := []
  shape := by simp [nativeFrame]
  form := initial_body C N
  named := by simp [names]
  guarded := by simp [roots]
  bounded := by simp

def Archive.next {u v n k : ℕ} {Q : Pat} {F : XFrame u v (n+1)}
    (K : Archive Q F k) (m : ℕ) : Archive Q (F.next m) k := by
  let j := XFrame.cutCount m
  have h := block_guards F K.form j
  refine ⟨K.tape++F.layout.blocks F.owner j,?_,?_,names_append K.named h.1,
    roots_append K.guarded h.2.1,?_⟩
  · simp only [XFrame.next,K.shape,List.append_assoc,j]
  · change F.window.map (mapRow (sh F.owner (F.shiftBy m)))=_
    rw [K.form,bodyAt_shift F.head_order F.owner_lo]
    rfl
  · intro r hr x hx
    rcases List.mem_append.mp hr with old|new
    · have bound := K.bounded r old x hx
      change x≤F.owner+F.shiftBy m
      omega
    · exact h.2.2 r new x hx

def Archive.drain {u v k : ℕ} {Q : Pat} :
    ∀ n (F : XFrame u v n) (A : Archive Q F k) (x : Choices n),Archive Q (xDrain n F x) k
  | 0,_,A,_ => A
  | n+1,F,A,x => Archive.drain n (F.next x.1) (A.next x.1) x.2

def Archive.cold {u v k : ℕ} {Q : Pat} {F : XFrame u v 0}
    (K : Archive Q F k) (m : ℕ) : Archive Q (nativeOuter F m) k := by
  let q := 2^(m+1)-1
  have h := block_guards F K.form q
  refine ⟨K.tape++F.layout.blocks F.owner q,?_,outer_bodyAt F k m K.form,
    names_append K.named h.1,roots_append K.guarded h.2.1,?_⟩
  · simp only [nativeOuter,XFrame.atCopy,K.shape,List.append_assoc,q]
  · intro r hr x hx
    rcases List.mem_append.mp hr with old|new
    · have b := K.bounded r old x hx
      change x≤F.owner+F.layout.width*q
      omega
    · exact h.2.2 r new x hx

end LogicUnity.CrossRepo.WideNativeCompanionScope
#print axioms LogicUnity.CrossRepo.WideNativeCompanionScope.Archive.cold
