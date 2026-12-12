import LogicUnity.CrossRepo.WideWarmBottomSource

/-! The last sibling move leaves a full archived warm block
immediately before the active one. Its position is independent
of the shape or depth of the earlier expanded blocks. -/
namespace LogicUnity.CrossRepo.WideWarmLastArchive

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmReady WideSiblingDrain WideNextFrame
open LogicUnity.CrossRepo.WideWarmBottomSource
open LogicUnity.CrossRepo.WideCompletionRibbon (evenRows)

theorem final_sibling_archives (F : Frame 1) (u v k m : ℕ)
    (uv : u<v) (va : v+3<F.owner) (W : F.window=warm u v F.owner k) :
    ∃ B a, F.older<+:B ∧ B.length+1=a ∧ v+3<a ∧
      (F.next (m+1)).older=B++warm u v a k ∧
      a+(3*k+6)=(F.next (m+1)).owner := by
  let L := F.layout
  let q := 2^(m+1)-2
  let d := L.width*q
  let B := F.older++L.blocks F.owner q
  let a := F.owner+d
  have wlen : L.width=3*k+6 := by
    rw [F.layout_width,W,warm_length]
  have count : q+1=2^(m+1)-1 := by
    dsimp [q]
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  have one : L.atRow a=warm u v a k := by
    change ((F.window++WideLimitPair.children F.owner F.childAt 0).map
      (mapRow (sh F.owner (a-F.owner))))=_
    rw [WideLimitPair.children,List.append_nil,show a-F.owner=d by simp [a],W,warm_shift _ _ _ _ _ uv va]
  have p : B.length+1=a := by
    have l := L.blocks_len (a:=F.owner) (by rfl) q
    simp only [B,List.length_append,l,a,d]
    have := F.owner_at
    omega
  refine ⟨B,a,List.prefix_append ..,p,by dsimp [a]; omega,?_,?_⟩
  · change F.older++L.blocks F.owner (2^(m+1)-1)=_
    rw [←count,Layout.blocks]
    change F.older++(L.blocks F.owner q++L.atRow a)=_
    rw [←List.append_assoc,one]
  · change F.owner+d+(3*k+6)=F.owner+F.offset (m+1)
    rw [Frame.offset,←F.layout_width,←count,Nat.mul_succ,←wlen]
    dsimp only [d,L]
    omega

theorem drain_last_archived :
    ∀ (n : ℕ) (F : Frame (n+1)) (x : Choices (n+1)) (u v k : ℕ),
      u<v → v+3<F.owner → F.window=warm u v F.owner k →
      ∃ B a, F.older<+:B ∧ B.length+1=a ∧ v+3<a ∧
        (drain (n+1) F x).older=B++warm u v a k ∧
        a+(3*k+6)=(drain (n+1) F x).owner
  | 0,F,x,u,v,k,uv,va,W => final_sibling_archives F u v k x.1 uv va W
  | n+1,F,x,u,v,k,uv,va,W => by
    let G := F.next (x.1+1)
    have good : v+3<G.owner := by change v+3<F.owner+_; omega
    have win : G.window=warm u v G.owner k := by
      change F.window.map (mapRow (sh F.owner (F.offset (x.1+1))))=_
      rw [W,warm_shift _ _ _ _ _ uv va]
      rfl
    obtain ⟨D,a,pr,ln,al,eq,endpt⟩ := drain_last_archived n G x.2 u v k uv good win
    have e : F.older<+:G.older := List.prefix_append ..
    exact ⟨D,a,e.trans pr,ln,al,eq,endpt⟩

/-- Sharpen the last archived slice: all rows strictly before
its warm block already respect that block's starting address. -/
theorem drain_last_archived_sharp :
    ∀ (n : ℕ) (F : Frame (n+1)) (x : Choices (n+1)) (u v k : ℕ) (P D : Pat),
      3<u → u<v → v+3<F.owner → F.window=warm u v F.owner k →
      F.older=P++D → Tail u v F.owner D →
      ∃ D' a, v+3<a ∧ Tail u v a D' ∧
        (drain (n+1) F x).older=P++D'++warm u v a k ∧
        a+(3*k+6)=(drain (n+1) F x).owner
  | 0,F,x,u,v,k,P,D,ulo,uv,va,W,ed,old => by
    let L := F.layout
    let q := 2^(x.1+1)-2
    let d := L.width*q
    let a := F.owner+d
    let R := L.blocks F.owner q
    have wr : L.width=3*k+6 := by rw [F.layout_width,W,warm_length]
    have count : q+1=2^(x.1+1)-1 := by
      dsimp [q]
      rw [pow_succ]
      have := Nat.two_pow_pos x.1
      omega
    have one : L.atRow a=warm u v a k := by
      change ((F.window++WideLimitPair.children F.owner F.childAt 0).map
        (mapRow (sh F.owner (a-F.owner))))=_
      rw [WideLimitPair.children,List.append_nil,show a-F.owner=d by simp [a],W,
        warm_shift _ _ _ _ _ uv va]
    have rt : Tail u v a R := blocks_tail F u v k ulo uv va W q
    refine ⟨D++R,a,by dsimp [a]; omega,(old.increase (by dsimp [a]; omega)).append rt,?_,?_⟩
    · change F.older++L.blocks F.owner (2^(x.1+1)-1)=_
      rw [←count,Layout.blocks]
      change F.older++(R++L.atRow a)=_
      rw [ed,one]
      simp only [List.append_assoc]
    · change F.owner+d+(3*k+6)=F.owner+F.offset (x.1+1)
      rw [Frame.offset,←F.layout_width,←count,Nat.mul_succ,←wr]
      dsimp only [d,L]
      omega
  | n+1,F,x,u,v,k,P,D,ulo,uv,va,W,ed,old => by
    let G := F.next (x.1+1)
    let R := F.layout.blocks F.owner (2^(x.1+1)-1)
    have le : F.owner≤G.owner := by change F.owner≤F.owner+_; omega
    have win : G.window=warm u v G.owner k := by
      change F.window.map (mapRow (sh F.owner (F.offset (x.1+1))))=_
      rw [W,warm_shift _ _ _ _ _ uv va]
      rfl
    have rt : Tail u v G.owner R := next_tail F u v k _ ulo uv va W
    have eq : G.older=P++(D++R) := by
      change F.older++R=_
      rw [ed,List.append_assoc]
    exact drain_last_archived_sharp n G x.2 u v k P (D++R) ulo uv (va.trans_le le) win eq
      ((old.increase le).append rt)

/-- The archived warm block at the bottom is not just a
syntactic match: here it is the last exact sibling block. -/
theorem actual_last_archived (m l : ℕ) (x : Choices (2^(l+1))) :
    let F := nextFrame m
    let T := drain (2^(l+1)) (F.withCount (2^(l+1))) x
    let k := 2^(m+1)-2
    ∃ (P D : Pat) (u v p q a : ℕ),
      3<u ∧ u<v ∧ 3<p ∧ p<q ∧ q<u ∧ P.length+1=v ∧
      v+3<a ∧ a+3*k+6=T.owner ∧ Stable P ∧ Ready v T.older ∧
      F.older=P++evenRows [3,p,q] u v ∧ F.owner=v+4 ∧ F.window=warm u v F.owner k ∧
      WideCoreDeletion.SeamRead P p q ∧
      T.older=F.older++D++warm u v a k ∧
      Tail u v a D ∧ Tail u v T.owner (D++warm u v a k) ∧ T.window=warm u v T.owner k ∧
      p=9+3*(k+1) ∧ WideCompletionSecond.oldPrefix (k+1)<+:P := by
  let F := nextFrame m
  let G := F.withCount (2^(l+1))
  let T := drain (2^(l+1)) G x
  let k := 2^(m+1)-2
  have info : CallerShape F k := (Classical.choose_spec (nextLimit_frame m)).2.2.2
  obtain ⟨P,u,v,p,q,u3,uv,p3,pq,qu,pv,st,old,owner,raw,missing,id,early⟩ := info.shape
  have a0 : v+3<F.owner := by omega
  have win : F.window=warm u v F.owner k := raw.trans (warm_eq_caller _ _ _ _ (by decide) p3 pq)
  have WT : T.window=warm u v T.owner k := by
    rw [drain_window _ G x]
    change F.window.map (mapRow (sh F.owner (T.owner-F.owner)))=_
    have le := drain_owner_le _ G x
    change F.owner≤T.owner at le
    rw [win,warm_shift _ _ _ _ _ uv a0,show F.owner+(T.owner-F.owner)=T.owner by omega]
  have rp : 0<2^(l+1) := Nat.two_pow_pos _
  have gen (n : ℕ) (pos : 0<n) (xs : Choices n) :
      let R := drain n (F.withCount n) xs
      ∃ D a, v+3<a ∧ Tail u v a D ∧
        R.older=F.older++D++warm u v a k ∧ a+(3*k+6)=R.owner := by
    cases n with
    | zero => omega
    | succ t =>
      exact drain_last_archived_sharp t (F.withCount (t+1)) xs u v k F.older [] u3 uv a0 win
        (by simp [Frame.withCount]) (Tail.empty ..)
  obtain ⟨D,a,va,bounded,whole,eo⟩ := gen _ rp x
  have r0 : Ready v F.older := old.symm ▸ initial_ready pv st
  have ready := drain_ready _ G x u v k uv a0 win r0
  have upper : a≤T.owner := by change a+(3*k+6)=T.owner at eo; omega
  have block : Tail u v T.owner (warm u v a k) := eo ▸ warm_tail u v a k uv va
  exact ⟨P,D,u,v,p,q,a,u3,uv,p3,pq,qu,pv,va,eo,st,ready,old,owner,win,missing,whole,bounded,
    (bounded.increase upper).append block,WT,id,early⟩

end LogicUnity.CrossRepo.WideWarmLastArchive

#print axioms LogicUnity.CrossRepo.WideWarmLastArchive.final_sibling_archives
#print axioms LogicUnity.CrossRepo.WideWarmLastArchive.actual_last_archived
