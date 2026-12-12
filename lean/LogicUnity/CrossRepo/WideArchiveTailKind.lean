import LogicUnity.CrossRepo.WideWarmLastArchive

/-! The end of the pre-warm archive is classified by the
last positive ordinary sibling choice, not guessed from
the size of the only surviving frame. -/
namespace LogicUnity.CrossRepo.WideArchiveTailKind

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideSiblingDrain WideWarmRibbon
open LogicUnity.CrossRepo.WideWarmBottomSource WideWarmLastArchive WideLimitPair

def lastChoice : (n : ℕ) → Choices n → ℕ
  | 0,_ => 0
  | 1,x => x.1
  | n+2,x => lastChoice (n+1) x.2

def Payload (u v k : ℕ) (child : Bool) (endpoint : ℕ) (D : Pat) : Prop :=
  ∃ A s,v+3<s ∧ Tail u v s A ∧ endpoint=s+(3*k+6)+(if child then 1 else 0) ∧
    D=A++warm u v s k++(if child then [nodeRow s (s+3*k+6)] else [])

theorem blocks_last_shape {j : ℕ} (F : Frame (j+1)) (u v k q : ℕ)
    (uv : u<v) (va : v+3<F.owner) (win : F.window=warm u v F.owner k) :
    let b := F.owner+F.layout.width*q
    F.layout.blocks F.owner (q+1)=F.layout.blocks F.owner q++
      warm u v b k++children b (b+3*k+6) j := by
  let d := F.layout.width*q
  let b := F.owner+d
  have cj : F.childAt=F.owner+3*k+6 := by rw [←F.window_at,win,warm_length]; omega
  have ad : F.owner≤F.childAt := F.window_nonempty.le
  rw [Layout.blocks]
  change F.layout.blocks F.owner q++((F.window++children F.owner F.childAt j).map
      (mapRow (sh F.owner (b-F.owner))))=_
  rw [show b-F.owner=d by simp [b],List.map_append,win,warm_shift _ _ _ _ _ uv va,
    children_shift _ _ _ _ F.owner_large ad]
  rw [show F.childAt+d=b+3*k+6 by dsimp [b]; omega,List.append_assoc]

private theorem copies (m : ℕ) : (2^(m+1)-2)+1=2^(m+1)-1 := by
  rw [pow_succ]
  have := Nat.two_pow_pos m
  omega

private theorem copies_zero (m : ℕ) : 2^(m+1)-2=0 ↔ m=0 := by
  cases m with
  | zero => decide
  | succ n =>
    rw [show n+1+1=n+2 by omega,pow_add]
    have p := Nat.two_pow_pos n
    norm_num
    omega

theorem step_owner {j : ℕ} (F : Frame (j+1)) (m : ℕ) :
    (F.next m).owner=F.owner+F.layout.width*(2^m-1) := by
  change F.owner+F.offset m=_
  rw [F.layout_width]
  rfl

/-- Two ordinary sibling steps suffice to see exactly which
kind of payload immediately precedes the last warm block. -/
theorem last_two (F : Frame 2) (x : Choices 2) (u v k : ℕ) (P D : Pat)
    (ulo : 3<u) (uv : u<v) (va : v+3<F.owner) (W : F.window=warm u v F.owner k)
    (ed : F.older=P++D) (before : Tail u v F.owner D) :
    ∃ D' a, v+3<a ∧ Tail u v a D' ∧ Payload u v k (x.2.1==0) a D' ∧
      (drain 2 F x).older=P++D'++warm u v a k ∧
      a+(3*k+6)=(drain 2 F x).owner := by
  let d := 2^(x.1+1)-2
  let q := 2^(x.2.1+1)-2
  let G := F.next (x.1+1)
  let H := G.next (x.2.1+1)
  let s := F.owner+F.layout.width*d
  let a := G.owner+G.layout.width*q
  let A := D++F.layout.blocks F.owner d
  let B := D++F.layout.blocks F.owner (d+1)
  have gd : d+1=2^(x.1+1)-1 := copies _
  have hd : q+1=2^(x.2.1+1)-1 := copies _
  have len : F.layout.width=3*k+6+1 := by rw [F.layout_width,W,warm_length]
  have ss : v+3<s := by dsimp [s]; omega
  have sBound : Tail u v s A :=
    (before.increase (by dsimp [s]; omega)).append (blocks_tail F u v k ulo uv va W d)
  have above : F.owner≤G.owner := by rw [step_owner]; omega
  have vg : v+3<G.owner := va.trans_le above
  have vA : v+3<a := by dsimp [a]; omega
  have GW : G.window=warm u v G.owner k := by
    change F.window.map (mapRow (sh F.owner (F.offset (x.1+1))))=_
    rw [W,warm_shift _ _ _ _ _ uv va]
    rfl
  have glen : G.layout.width=3*k+6 := by rw [G.layout_width,GW,warm_length]
  have GB : G.older=P++B := by
    change F.older++F.layout.blocks F.owner (2^(x.1+1)-1)=_
    rw [←gd,ed,List.append_assoc]
  have Bshape : B=A++warm u v s k++[nodeRow s (s+3*k+6)] := by
    have tail := blocks_last_shape F u v k d uv va W
    change F.layout.blocks F.owner (d+1)=F.layout.blocks F.owner d++
      warm u v s k++children s (s+3*k+6) 1 at tail
    dsimp only [B]
    rw [tail]
    simp [A,children,List.append_assoc]
  have Gpos : G.owner=s+(3*k+6)+1 := by
    change G.owner=F.owner+F.layout.width*d+(3*k+6)+1
    rw [step_owner,←gd,Nat.mul_succ]
    omega
  have headBound : Tail u v G.owner B := by
    have r := next_tail F u v k (x.1+1) ulo uv va W
    rw [←gd] at r
    exact (before.increase above).append r
  have expand : H.older=P++(B++G.layout.blocks G.owner q)++warm u v a k := by
    have vl := blocks_last_shape G u v k q uv vg GW
    change G.layout.blocks G.owner (q+1)=G.layout.blocks G.owner q++
      warm u v a k++children a (a+3*k+6) 0 at vl
    change G.older++G.layout.blocks G.owner (2^(x.2.1+1)-1)=_
    rw [←hd,vl,GB,children,List.append_nil]
    simp only [List.append_assoc]
  have endpoint : a+(3*k+6)=H.owner := by
    change G.owner+G.layout.width*q+(3*k+6)=H.owner
    rw [step_owner G (x.2.1+1),←hd,Nat.mul_succ]
    omega
  have allBound : Tail u v a (B++G.layout.blocks G.owner q) :=
    (headBound.increase (by dsimp [a]; omega)).append (blocks_tail G u v k ulo uv vg GW q)
  refine ⟨B++G.layout.blocks G.owner q,a,vA,allBound,?_,expand,endpoint⟩
  cases hq : q with
  | zero =>
    have z : x.2.1=0 := (copies_zero _).mp hq
    have ea : a=G.owner := by simp [a,hq]
    exact ⟨A,s,ss,sBound,by simp [z,ea,Gpos],
      by simp [z,Layout.blocks,Bshape]⟩
  | succ n =>
    let t := G.owner+G.layout.width*n
    have nx : x.2.1≠0 := fun e=>by have ee := (copies_zero _).mpr e; omega
    have ts : v+3<t := by dsimp [t]; omega
    have good : Tail u v t (B++G.layout.blocks G.owner n) :=
      (headBound.increase (by dsimp [t]; omega)).append (blocks_tail G u v k ulo uv vg GW n)
    have size : a=t+(3*k+6) := by
      dsimp only [a,t]
      rw [hq,Nat.mul_succ,←Nat.add_assoc,glen]
    have split := blocks_last_shape G u v k n uv vg GW
    refine ⟨B++G.layout.blocks G.owner n,t,ts,good,by simpa [nx] using size,?_⟩
    change G.layout.blocks G.owner (n+1)=G.layout.blocks G.owner n++
      warm u v t k++children t (t+3*k+6) 0 at split
    rw [split]
    simp [children,List.append_assoc,nx]

theorem drain_last_payload :
    ∀ (n : ℕ) (F : Frame (n+2)) (x : Choices (n+2)) (u v k : ℕ) (P D : Pat),
      3<u → u<v → v+3<F.owner → F.window=warm u v F.owner k →
      F.older=P++D → Tail u v F.owner D →
      ∃ D' a, v+3<a ∧ Tail u v a D' ∧ Payload u v k (lastChoice (n+2) x==0) a D' ∧
        (drain (n+2) F x).older=P++D'++warm u v a k ∧
        a+(3*k+6)=(drain (n+2) F x).owner
  | 0,F,x,u,v,k,P,D,ulo,uv,va,W,ed,old => last_two F x u v k P D ulo uv va W ed old
  | n+1,F,x,u,v,k,P,D,ulo,uv,va,W,ed,old => by
    let G := F.next (x.1+1)
    let R := F.layout.blocks F.owner (2^(x.1+1)-1)
    have above : F.owner≤G.owner := by rw [step_owner]; omega
    have win : G.window=warm u v G.owner k := by
      change F.window.map (mapRow (sh F.owner (F.offset (x.1+1))))=_
      rw [W,warm_shift _ _ _ _ _ uv va]
      rfl
    have rt : Tail u v G.owner R := next_tail F u v k _ ulo uv va W
    have eq : G.older=P++(D++R) := by
      change F.older++R=_
      rw [ed,List.append_assoc]
    exact drain_last_payload n G x.2 u v k P (D++R) ulo uv (va.trans_le above) win eq
      ((old.increase above).append rt)

end LogicUnity.CrossRepo.WideArchiveTailKind

#print axioms LogicUnity.CrossRepo.WideArchiveTailKind.last_two
#print axioms LogicUnity.CrossRepo.WideArchiveTailKind.drain_last_payload
