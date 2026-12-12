import LogicUnity.CrossRepo.WideBareRibbon
import LogicUnity.CrossRepo.WidePackedLocal

/-! The older head read starts with the literal third even
row. Later shifts extend that same bounded band with
well-formed archive packets and earlier X rows. -/
namespace LogicUnity.CrossRepo.WideBareBandBuild

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideBareRibbon WidePackedLocal WidePackedWord WideHeadHistory
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion WideWarmPair WideWarmBottomSource
open LogicUnity.CrossRepo.WideMixedLimit WideXDrain WideCompletionWord WideWarmExit

def band_seed (P : Pat) (u v p a c : ℕ) (atP : P.length+1=c)
    (uv : u<v) (vp : v+2<p) (pa : p<a) (ac : a<c) :
    Band (P++evens [u,v,v+1] [v+2,p] a c) a c (c+3) where
  earlier := P++evens [u,v,v+1] [v+2] a c
  rows := [evenHead [u,v,v+1] [v+2,p] a c 2]
  shape := by
    have ext := evens_extend_public [u,v,v+1] [v+2] p a c
    change evens [u,v,v+1] [v+2,p] a c=evens [u,v,v+1] [v+2] a c++
      [evenHead [u,v,v+1] [v+2,p] a c 2] at ext
    rw [ext,List.append_assoc]
  beginAt := by simp [evens_length,atP]
  endAt := by simp
  entries := by
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp only [evenHead,List.take_of_length_le (by simp : ([v+2,p] : List ℕ).length≤2),
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_range',Nat.one_mul] at hx
    unfold NamedAt
    rcases hx with h|⟨i,hi,rfl⟩ <;> omega
  localRows := by simp [evenHead,suitable]
  high := by simp [evenHead,suitable]

def extend_band {U W : Pat} {u v p : ℕ} (B : Band U u v p)
    (entries : ∀ r∈W,∀ x∈r.1,NamedAt u v (v+2) x ∧ x≤p+W.length)
    (local' : ∀ r∈W,suitable r.1=true → Local (U++W) r)
    (high : ∀ r∈W,suitable r.1=true → v+2≤r.1.getD r.2 0) :
    Band (U++W) u v (p+W.length) where
  earlier := B.earlier
  rows := B.rows++W
  shape := (congrArg (·++W) B.shape).trans (List.append_assoc ..)
  beginAt := B.beginAt
  endAt := by rw [List.length_append,←Nat.add_assoc,B.endAt]
  entries := by
    intro r hr z hz
    rcases List.mem_append.mp hr with old|new
    · obtain ⟨nm,bd⟩ := B.entries r old z hz
      exact ⟨nm,bd.trans (by omega)⟩
    · exact entries r new z hz
  localRows := by
    intro r hr fit
    rcases List.mem_append.mp hr with old|new
    · exact local_append (B.localRows r old fit) W
    · exact local' r new fit
  high := by intro r hr; exact (List.mem_append.mp hr).elim (B.high r) (high r)

theorem packed_local {U W : Pat} {u v p k depth : ℕ} (K : Packed U W u v p k depth)
    (atU : U.length+1=p) :
    ∀ r∈W,suitable r.1=true→Local (U++W) r := by
  intro r hr fit
  obtain ⟨_,eq,el⟩ := (Packed.guard K).anchors r hr fit
  unfold Local
  change _ ∨ (r.1.getD r.2 0-1<(U++W).length ∧
    completionPredecessor (U++W) (r.1.getD r.2 0)≤r.1.getD (r.2-1) 0)
  rw [eq,el,Packed.predecessor K atU]
  have pos : 0<W.length := List.length_pos_of_ne_nil K.nonempty
  exact Or.inr ⟨by simp only [List.length_append]; omega,le_rfl⟩

def append_packed {U W : Pat} {u v p k depth : ℕ} (B : Band U u v p) (K : Packed U W u v p k depth)
    (atU : U.length+1=p) : Band (U++W) u v (p+W.length) := by
  refine extend_band B ?_ (packed_local K atU) ?_
  · intro r hr z hz
    obtain ⟨nm,hi⟩ := (Packed.guard K).names r hr z hz
    have h := K.before
    unfold NamedAt at nm ⊢
    rw [K.length_eq]
    omega
  · intro r hr fit
    obtain ⟨_,eq,_⟩ := (Packed.guard K).anchors r hr fit
    rw [eq]
    exact K.before.le

theorem xRow_entries (u v s t a b n : ℕ) (uv : u<v) (st : s<t) (av : v+2<a) (ab : a<b)
    (older : t+1<u ∨ (s=u ∧ t=v)) :
    ∀ r∈xRows s t a b n,∀ x∈r.1,NamedAt u v (v+2) x ∧ x≤b+n := by
  induction n with
  | zero => simp [xRows]
  | succ n ih =>
    intro r hr x hx
    rcases List.mem_append.mp hr with old|one
    · obtain ⟨nm,bnd⟩ := ih r old x hx
      exact ⟨nm,by omega⟩
    · obtain rfl := List.mem_singleton.mp one
      simp only [firstRow,X_head,List.mem_cons,List.not_mem_nil,or_false] at hx
      unfold NamedAt
      rcases older with old|⟨rfl,rfl⟩ <;> omega

def append_packed_X {U W : Pat} {u v s t p c k depth n : ℕ}
    (B : Band U u v p) (K : Packed U W u v p k depth) (atU : U.length+1=p)
    (start : p+W.length=c) (stime : p<c) (ts : s<t) (head : t+1<u ∨ (s=u ∧ t=v)) :
    Band ((U++W)++xRows s t p c n) u v (c+n) := by
  let C := append_packed B K atU
  have more : Band ((U++W)++xRows s t p c n) u v (p+W.length+(xRows s t p c n).length) :=
    extend_band C (by
      rw [start,xRows_length]
      exact xRow_entries u v s t p c n K.history.addresses.2 ts K.before stime head)
      (fun r hr fit=>by
        have ee := xRows_even s t p c n r hr
        rw [ee] at fit
        contradiction)
      (fun r hr fit=>by
        have ee := xRows_even s t p c n r hr
        rw [ee] at fit
        contradiction)
  rwa [start,xRows_length] at more

def append_layout {u v s t k depth n : ℕ} (F : XFrame u v n)
    (B : Band F.older s t F.owner) (K : Packed F.older F.window s t F.owner k depth)
    (reader : v+1<s ∨ (u=s ∧ v=t)) :
    (q : ℕ) → Band (F.older++F.layout.blocks F.owner q) s t (F.owner+F.layout.width*q)
  | 0 => by simpa [Layout.blocks] using B
  | q+1 => by
    let U := F.older++F.layout.blocks F.owner q
    let d := F.layout.width*q
    let W := F.window.map (mapRow (sh F.owner d))
    have pre : F.older<+:U := List.prefix_append ..
    let Bq : Band U s t (F.owner+d) := append_layout F B K reader q
    let Kq : Packed U W s t (F.owner+d) k depth := K.shift pre d
    have addr : U.length+1=F.owner+d := by
      dsimp only [U,d]
      rw [List.length_append,F.layout.blocks_len (a:=F.owner) le_rfl q]
      have := F.owner_at
      omega
    have cAt : F.owner+d+W.length=F.start+d := by
      dsimp only [W]
      rw [List.length_map]
      rw [add_right_comm,F.start_at]
    have HA := append_packed_X (n:=n) Bq Kq addr cAt
      (Nat.add_lt_add_right F.nonempty _) F.head_order reader
    have move : F.layout.atRow (F.owner+F.layout.width*q)=
        W++xRows u v (F.owner+d) (F.start+d) n := by
      change (F.window++xRows u v F.owner F.start n).map
        (mapRow (sh F.owner (F.owner+F.layout.width*q-F.owner)))=_
      rw [Nat.add_sub_cancel_left,List.map_append,
        xRows_shift u v F.owner F.start n d F.head_order F.owner_lo F.nonempty]
    have ed : F.start+d+n=F.owner+F.layout.width*(q+1) := by
      dsimp only [d]
      rw [Nat.mul_succ,←Nat.add_assoc]
      have hw := F.width
      have fs := F.start_at
      omega
    rw [Layout.blocks,move,←List.append_assoc,←ed]
    simpa only [U,List.append_assoc] using HA

def bandDrain {u v s t k depth : ℕ} :
    ∀ (n : ℕ) (F : XFrame u v n), (K : Packed F.older F.window s t F.owner k depth) →
      Band F.older s t F.owner → (v+1<s ∨ (u=s ∧ v=t)) →
      (x : WideSiblingDrain.Choices n) →
      Band (xDrain n F x).older s t (xDrain n F x).owner
  | 0,_,_,B,_,_ => B
  | n+1,F,K,B,old,x =>
    bandDrain n (F.next x.1) (K.shift (List.prefix_append ..) (F.shiftBy x.1))
      (append_layout F B K old (XFrame.cutCount x.1)) old x.2

end LogicUnity.CrossRepo.WideBareBandBuild

#print axioms LogicUnity.CrossRepo.WideBareBandBuild.band_seed
#print axioms LogicUnity.CrossRepo.WideBareBandBuild.append_packed_X
#print axioms LogicUnity.CrossRepo.WideBareBandBuild.append_layout
