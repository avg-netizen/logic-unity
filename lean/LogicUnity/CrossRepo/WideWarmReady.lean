import LogicUnity.CrossRepo.WideHeadCompletion

/-! Drained warm windows retain the two old predecessor rows.
Stability is proved through every copied block using that
unchanged witness, not assumed from successful tests. -/

namespace LogicUnity.CrossRepo.WideWarmReady

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion WideSiblingDrain
open LogicUnity.CrossRepo.WideCleanupPair WideArchiveEven WideAlternatingSeam WideNextFrame

structure Ready (v : ℕ) (P : Pat) : Prop where
  stable : Stable P
  covered : v+3≤P.length
  pred : completionPredecessor P (v+3)=v+2

theorem Ready.appendLocal {v : ℕ} {P B : Pat} (h : Ready v P)
    (rows : ∀ r∈B,suitable r.1=true → Local (P++B) r) : Ready v (P++B) := by
  have plenty := h.covered
  refine ⟨stable_append_local h.stable rows,by simp; omega,?_⟩
  rw [predecessor_append _ _ (by have := h.covered; omega)]
  exact h.pred

theorem Ready.appendEven {v : ℕ} {P B : Pat} (h : Ready v P)
    (even : ∀ r∈B,suitable r.1=false) : Ready v (P++B) := by
  apply h.appendLocal
  intro r hr fit
  rw [even _ hr] at fit
  cases fit

theorem tapeHead_unsuitable (u v p b c a k : ℕ) :
    ∀ r∈tape_head u v p b c a k,suitable r.1=false := by
  induction k with
  | zero => simp [tape_head]
  | succ k ih =>
    intro r hr
    simp only [tape_head,word_head,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|rfl|rfl|rfl
    · exact ih _ h
    all_goals simp [X_head,Y,Z,suitable]

theorem childRows_unsuitable {a j : ℕ} (k : ℕ) (pos : a≠0) :
    ∀ r∈WideLimitPair.children a j k,suitable r.1=false := by
  induction k with
  | zero => simp [WideLimitPair.children]
  | succ k ih =>
    intro r hr
    rcases List.mem_append.mp hr with old|new
    · exact ih _ old
    · obtain rfl := List.mem_singleton.mp new
      simp [nodeRow,pos,suitable]

theorem warm_only_odd (u v a k : ℕ) : ∀ r∈warm u v a k,suitable r.1=true →
    r=oddHead [u,v,v+1] [v+2] (v+3) (a+1) := by
  intro r hr fit
  simp only [warm,List.mem_append,List.mem_singleton] at hr
  rcases hr with ((rfl|head)|tab)|pair
  · simp [WideCallerRank.retainedHead,LogicUnity.CrossRepo.WideCleanupMiddle.transferRequest,suitable] at fit
  · rcases List.mem_append.mp head with even|odd
    · have E := evens_unsuitable [u,v,v+1] [v+2] (v+3) (a+1) rfl r even
      rw [E] at fit
      cases fit
    · exact List.mem_singleton.mp odd
  · rw [tapeHead_unsuitable _ _ _ _ _ _ _ _ tab] at fit
    cases fit
  · simp only [pair_head,List.mem_cons,List.not_mem_nil,or_false] at pair
    rcases pair with rfl|rfl <;> simp [X_head,Y,suitable] at fit

theorem Ready.appendWarmPart {P B : Pat} {u v a k : ℕ} (h : Ready v P)
    (subset : ∀ r∈B,r∈warm u v a k) : Ready v (P++B) := by
  apply h.appendLocal
  intro r hr fit
  obtain rfl := warm_only_odd u v a k r (subset _ hr) fit
  unfold Local
  change (oddHead [u,v,v+1] [v+2] (v+3) (a+1)).1.getD ([v+2].length+3) 0≤
      (oddHead [u,v,v+1] [v+2] (v+3) (a+1)).1.getD ([v+2].length+3-1) 0 ∨ _
  rw [oddHead_hi _ _ _ _ rfl,oddHead_low _ _ _ _ rfl (by simp)]
  change v+3≤v+2 ∨ _
  right
  have pre := h.covered
  have q : completionPredecessor (P++B) (v+3)=v+2 := by
    rw [predecessor_append _ _ (by omega)]
    exact h.pred
  change (v+3)-1<(P++B).length ∧ completionPredecessor (P++B) (v+3)≤v+2
  rw [q]
  simp only [List.length_append]
  exact ⟨by omega,le_rfl⟩

theorem Ready.appendWarm {P : Pat} {u v a k : ℕ} (h : Ready v P) :
    Ready v (P++warm u v a k) := h.appendWarmPart (fun _ h=>h)

theorem initial_ready {P : Pat} {u v p₁ p₂ : ℕ}
    (pre : P.length+1=v) (stable : Stable P) :
    Ready v (P++evenRows [3,p₁,p₂] u v) := by
  refine ⟨stable_even_suffix stable (evenRows_unsuitable _ _ _),?_,?_⟩
  · simp [evenRows_length]
    omega
  · have h := even_predecessor P [] [3,p₁,p₂] u v 3 pre (by decide) (by simp)
    simpa only [List.append_nil,show v+3-1=v+2 by omega] using h

theorem next_ready {k : ℕ} (F : WideSiblingDrain.Frame (k+1)) (u v K m : ℕ)
    (uv : u<v) (va : v+3<F.owner)
    (w : F.window=warm u v F.owner K) (old : Ready v F.older) :
    Ready v (F.next m).older := by
  let L := F.layout
  have steps : ∀ n : ℕ, Ready v (F.older++L.blocks F.owner n) := by
    intro n
    induction n with
    | zero => simpa only [Layout.blocks,List.append_nil] using old
    | succ n ih =>
      let d := L.width*n
      have eq : L.atRow (F.owner+L.width*n)=warm u v (F.owner+d) K++
          (WideLimitPair.children F.owner F.childAt k).map (mapRow (sh F.owner d)) := by
        change ((F.window++WideLimitPair.children F.owner F.childAt k).map
          (mapRow (sh F.owner (F.owner+L.width*n-F.owner))))=_
        rw [show F.owner+L.width*n-F.owner=d by simp [d],
          List.map_append,w,warm_shift _ _ _ _ _ uv va]
      rw [Layout.blocks,←List.append_assoc,eq,←List.append_assoc]
      apply (Ready.appendWarm (u:=u) (a:=F.owner+d) (k:=K) ih).appendEven
      intro r hr
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      have pos : F.owner≠0 := by have := F.owner_large; omega
      simpa [mapRow,suitable] using childRows_unsuitable k pos _ hs
  exact steps (2^m-1)

theorem drain_ready :
    ∀ (k : ℕ) (F : WideSiblingDrain.Frame k) (x : Choices k) (u v K : ℕ),
      u<v → v+3<F.owner → F.window=warm u v F.owner K → Ready v F.older →
      Ready v (drain k F x).older
  | 0,_,_,_,_,_,_,_,_,ready => ready
  | k+1,F,x,u,v,K,uv,va,w,ready => by
    have shift : (F.next (x.1+1)).window=warm u v (F.next (x.1+1)).owner K := by
      change F.window.map (mapRow (sh F.owner (F.offset (x.1+1))))=_
      rw [w,warm_shift _ _ _ _ _ uv va]
      rfl
    have upper : v+3<(F.next (x.1+1)).owner := by change v+3<F.owner+_; omega
    exact drain_ready k (F.next (x.1+1)) x.2 u v K uv upper shift
      (next_ready F u v K (x.1+1) uv va w ready)

theorem actual_drained_ready (m l : ℕ) (x : Choices (2^(l+1))) :
    let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
    ∃ u v : ℕ, 3<u ∧ u<v ∧ v+3<T.owner ∧
      T.window=warm u v T.owner (2^(m+1)-2) ∧ Ready v T.older := by
  let F := nextFrame m
  let G := F.withCount (2^(l+1))
  let T := drain (2^(l+1)) G x
  have info : CallerShape F (2^(m+1)-2) := (Classical.choose_spec (nextLimit_frame m)).2.2.2
  obtain ⟨P,u,v,p₁,p₂,ulo,uv,po,pp,_,pl,st,rows,own,win,_⟩ := info.shape
  have ownF : v+3<F.owner := by omega
  have ownT : v+3<T.owner := ownF.trans_le (drain_owner_le _ G x)
  have startR : Ready v F.older := rows.symm ▸ initial_ready pl st
  have W : F.window=warm u v F.owner (2^(m+1)-2) :=
    win.trans (warm_eq_caller _ _ _ _ (by decide : 2<(3:ℕ)) po pp)
  have RW : T.window=warm u v T.owner (2^(m+1)-2) := by
    rw [drain_window _ G x]
    change F.window.map (mapRow (sh F.owner (T.owner-F.owner)))=_
    have le : F.owner≤T.owner := drain_owner_le _ G x
    rw [W,warm_shift _ _ _ _ _ uv ownF,show F.owner+(T.owner-F.owner)=T.owner by omega]
  exact ⟨u,v,ulo,uv,ownT,RW,drain_ready _ G x u v _ uv ownF W startR⟩

theorem actual_stable_before_Y (m l : ℕ) (x : Choices (2^(l+1))) :
    let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
    ∃ u v : ℕ, T.window=warm u v T.owner (2^(m+1)-2) ∧
      Ready v (T.older++T.window.dropLast) := by
  obtain ⟨u,v,_,_,_,W,r⟩ := actual_drained_ready m l x
  exact ⟨u,v,W,r.appendWarmPart (fun row hr=>W ▸ List.mem_of_mem_dropLast hr)⟩

end LogicUnity.CrossRepo.WideWarmReady

#print axioms LogicUnity.CrossRepo.WideWarmReady.actual_drained_ready
#print axioms LogicUnity.CrossRepo.WideWarmReady.actual_stable_before_Y

#print axioms LogicUnity.CrossRepo.WideWarmReady.drain_ready
