import LogicUnity.CrossRepo.WideWarmArchive

/-! The bottom archive in a drained branch begins at the
old native fourth even row. All intermediate copies have
the same older columns and the same odd predecessor test. -/
namespace LogicUnity.CrossRepo.WideWarmBottomSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon WideAlternatingSeam
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion WideHeadOdd WideHeadEven
open LogicUnity.CrossRepo.WideWarmReady WideSiblingDrain WideNextFrame WideCallerRank
open LogicUnity.CrossRepo.WideWarmRun

/-- Allowed entries in the bottom read. Below the new head they
stay fixed; above it the only older names are these four. -/
def Names (u v : ℕ) (x : ℕ) : Prop :=
  x<u ∨ x=u ∨ x=v ∨ x=v+1 ∨ x=v+2 ∨ v+3≤x

/-- The same interface when a full copy has detached the
parent address from the old three-column head. -/
def NamedAt (u v p x : ℕ) : Prop :=
  x<u ∨ x=u ∨ x=v ∨ x=v+1 ∨ x=v+2 ∨ p≤x

theorem named_shift {u v p x b d : ℕ} (uv : u<v) (vp : v+2<p)
    (named : NamedAt u v p x) (bound : x≤b) :
    NamedAt u v (p+d) (sh p d x) ∧ sh p d x≤b+d := by
  unfold NamedAt at named ⊢
  unfold sh
  split <;> omega

structure Tail (u v a : ℕ) (D : Pat) : Prop where
  entries : ∀ r∈D,∀ x∈r.1,Names u v x ∧ x≤a
  odd : ∀ r∈D,suitable r.1=true →
    r.2<r.1.length ∧ r.1.getD r.2 0=v+3 ∧ r.1.getD (r.2-1) 0=v+2

theorem Tail.empty (u v a : ℕ) : Tail u v a [] := by
  constructor <;> simp

theorem Tail.append {u v a : ℕ} {P D : Pat} (hp : Tail u v a P) (hd : Tail u v a D) :
    Tail u v a (P++D) := by
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact hp.entries _ h
    · exact hd.entries _ h
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact hp.odd _ h
    · exact hd.odd _ h

theorem Tail.increase {u v a b : ℕ} {D : Pat} (h : Tail u v a D) (ab : a≤b) :
    Tail u v b D :=
  ⟨fun r hr x hx=>⟨(h.entries r hr x hx).1,(h.entries r hr x hx).2.trans ab⟩,h.odd⟩

theorem warm_tail (u v a k : ℕ) (uv : u<v) (va : v+3<a) :
    Tail u v (a+3*k+6) (warm u v a k) := by
  constructor
  · intro r hr x hx
    simp only [warm,List.mem_append,List.mem_singleton] at hr
    rcases hr with ((rfl|h)|h)|h
    · simp only [retainedHead,WideCleanupMiddle.transferRequest,List.mem_cons,
        List.not_mem_nil,or_false] at hx
      unfold Names
      omega
    · have t := ribbon_head_entries [u,v,v+1] [v+2] (v+3) (a+1) _ h _ hx
      simp only [List.mem_cons,List.not_mem_nil,or_false,List.length_singleton] at t
      unfold Names
      omega
    · have t := tape_head_entries _ _ _ _ _ _ _ _ h _ hx
      unfold Names
      omega
    · have t := pair_entries _ _ _ _ _ _ _ h _ hx
      unfold Names
      omega
  · intro r hr h
    obtain rfl := warm_only_odd u v a k _ hr h
    exact ⟨by simp [oddHead],oddHead_hi _ _ _ _ rfl,oddHead_low _ _ _ _ rfl (by simp)⟩

theorem warm_length (u v a k : ℕ) : (warm u v a k).length=3*k+6 := by
  simp [warm,ribbonHead_length,tape_head_length,pair_length]
  omega

theorem shifted_children_tail (u v a j k d : ℕ) (ulo : 3<u) (va : v+3<a) (aj : a≤j) :
    Tail u v (j+k+d) ((WideLimitPair.children a j k).map (mapRow (sh a d))) := by
  induction k with
  | zero => simpa [WideLimitPair.children] using Tail.empty u v (j+0+d)
  | succ k ih =>
    rw [WideLimitPair.children,List.map_append,List.map_singleton]
    apply (ih.increase (by omega)).append
    constructor
    · intro r hr x hx
      obtain rfl := List.mem_singleton.mp hr
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      simp [nodeRow,show a≠0 by omega] at hz
      unfold Names sh
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> split <;> omega
    · simp [mapRow,nodeRow,show a≠0 by omega,suitable]



/-- A whole number of complete sibling blocks is bounded at
its own endpoint, even before the next copied warm chart. -/
theorem blocks_tail {j : ℕ} (F : Frame (j+1)) (u v k : ℕ)
    (ulo : 3<u) (uv : u<v) (va : v+3<F.owner)
    (win : F.window=warm u v F.owner k) (n : ℕ) :
    Tail u v (F.owner+F.layout.width*n) (F.layout.blocks F.owner n) := by
  let L := F.layout
  have len : F.childAt=F.owner+3*k+6 := by
    rw [←F.window_at,win,warm_length]
    omega
  have W : L.width=3*k+6+j := by
    rw [F.layout_width,win,warm_length]
  induction n with
  | zero => simpa [Layout.blocks] using Tail.empty u v (F.owner+L.width*0)
  | succ n ih =>
    let d := L.width*n
    have a' : v+3<F.owner+d := by omega
    have eq : L.atRow (F.owner+L.width*n)=warm u v (F.owner+d) k++
        (WideLimitPair.children F.owner F.childAt j).map (mapRow (sh F.owner d)) := by
      change ((F.window++WideLimitPair.children F.owner F.childAt j).map
        (mapRow (sh F.owner (F.owner+L.width*n-F.owner))))=_
      rw [show F.owner+L.width*n-F.owner=d by simp [d],
        List.map_append,win,warm_shift _ _ _ _ _ uv va]
    rw [Layout.blocks,eq,Nat.mul_succ,←Nat.add_assoc]
    have upper : F.owner+d+3*k+6≤F.owner+L.width*n+L.width := by dsimp only [d]; rw [W]; omega
    have bound : F.childAt+j+d≤F.owner+L.width*n+L.width := by
      dsimp only [d]
      rw [len,W]
      omega
    exact (ih.increase (by omega)).append
      (((warm_tail u v (F.owner+d) k uv a').increase upper).append
        ((shifted_children_tail u v F.owner F.childAt j d ulo va F.window_nonempty.le).increase bound))

/-- Each sibling choice contributes already completed rows
before the new owner, but no new low name or odd test. -/
theorem next_tail {j : ℕ} (F : Frame (j+1)) (u v k m : ℕ)
    (ulo : 3<u) (uv : u<v) (va : v+3<F.owner)
    (win : F.window=warm u v F.owner k) :
    Tail u v (F.next m).owner (F.layout.blocks F.owner (2^m-1)) := by
  let L := F.layout
  have own : (F.next m).owner=F.owner+L.width*(2^m-1) := by
    change F.owner+F.offset m=_
    rw [F.layout_width]
    rfl
  exact own.symm ▸ blocks_tail F u v k ulo uv va win (2^m-1)

theorem drain_tail :
    ∀ (j : ℕ) (F : Frame j) (x : Choices j) (u v k : ℕ) (P D : Pat),
      3<u → u<v → v+3<F.owner →
      F.window=warm u v F.owner k → F.older=P++D → Tail u v F.owner D →
      ∃ D', (drain j F x).older=P++D' ∧ Tail u v (drain j F x).owner D'
  | 0,_,_,_,_,_,_,D,_,_,_,_,eq,t => ⟨D,eq,t⟩
  | j+1,F,x,u,v,k,P,D,ulo,uv,va,win,eq,t => by
    let G := F.next (x.1+1)
    have ago : F.owner≤G.owner := by change F.owner≤F.owner+_; omega
    have vw : G.window=warm u v G.owner k := by
      change F.window.map (mapRow (sh F.owner (F.offset (x.1+1))))=_
      rw [win,warm_shift _ _ _ _ _ uv va]
      rfl
    let R := F.layout.blocks F.owner (2^(x.1+1)-1)
    have r : Tail u v G.owner R := next_tail F u v k _ ulo uv va win
    have eq' : G.older=P++(D++R) := by
      change F.older++R=_
      rw [eq,List.append_assoc]
    exact drain_tail j G x.2 u v k P (D++R) ulo uv (va.trans_le ago) vw eq'
      ((t.increase ago).append r)

/-- The exact retained source before the warm ribbon: earlier
native rows, then an arbitrary number of certified copies. -/
theorem actual_bottom_source (m l : ℕ) (x : Choices (2^(l+1))) :
    let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
    ∃ (P D : Pat) (u v p q : ℕ),
      3<u ∧ u<v ∧ 3<p ∧ p<q ∧ q<u ∧ P.length+1=v ∧
      v+3<T.owner ∧ Stable P ∧ Ready v T.older ∧
      T.older=P++evenRows [3,p,q] u v++D ∧ Tail u v T.owner D ∧
      T.window=warm u v T.owner (2^(m+1)-2) := by
  let F := nextFrame m
  let G := F.withCount (2^(l+1))
  let T := drain (2^(l+1)) G x
  let k := 2^(m+1)-2
  have h : CallerShape F k := (Classical.choose_spec (nextLimit_frame m)).2.2.2
  obtain ⟨P,u,v,p,q,u3,uv,p3,pq,qu,pv,st,eq,owner,win,_,_,_⟩ := h.shape
  have va : v+3<F.owner := by omega
  have vaT : v+3<T.owner := va.trans_le (drain_owner_le _ G x)
  have W : F.window=warm u v F.owner k :=
    win.trans (warm_eq_caller _ _ _ _ (by decide : 2<(3:ℕ)) p3 pq)
  have WT : T.window=warm u v T.owner k := by
    rw [drain_window _ G x]
    change F.window.map (mapRow (sh F.owner (T.owner-F.owner)))=_
    have le := drain_owner_le _ G x
    rw [W,warm_shift _ _ _ _ _ uv va,show F.owner+(T.owner-F.owner)=T.owner by omega]
  have iR : Ready v F.older := eq.symm ▸ initial_ready pv st
  have eqG : G.older=(P++evenRows [3,p,q] u v)++[] := by
    change F.older=(P++evenRows [3,p,q] u v)++[]
    simpa only [List.append_nil] using eq
  obtain ⟨D,ED,TD⟩ := drain_tail _ G x u v k (P++evenRows [3,p,q] u v) [] u3 uv va W eqG
    (Tail.empty ..)
  exact ⟨P,D,u,v,p,q,u3,uv,p3,pq,qu,pv,vaT,st,drain_ready _ G x u v k uv va W iR,ED,TD,WT⟩

end LogicUnity.CrossRepo.WideWarmBottomSource

#print axioms LogicUnity.CrossRepo.WideWarmBottomSource.actual_bottom_source
