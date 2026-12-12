import LogicUnity.CrossRepo.WideBareWarmFan

/-! The bottom of an empty-spine warm sweep reads one old
atom, all complete prior copies of the warm body, and the
first row of the final copy. Both parities read that interval. -/
namespace LogicUnity.CrossRepo.WideBareWarmSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideBareWarmFan WideNativeBottomSource WideNativeBottomReturn
open LogicUnity.CrossRepo.WideNativeWarmReduce WideArchiveStore WideNativeEchoSource
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion WideWarmRun WideWarmSweep
open LogicUnity.CrossRepo.WideWarmExit WideWarmTall WideWarmEven WideHeadHistory
open LogicUnity.CrossRepo.WideWarmPair (evens_extend_public)
open LogicUnity.CrossRepo.WideArchive (Slice)

def atom (s t p h u v : ℕ) : Row×ℕ := evenHead [s,t,t+1] [p,h] u v 2

structure Stamp {k : ℕ} (C : Chart k) where
  preRows : Pat
  s : ℕ
  t : ℕ
  p : ℕ
  h : ℕ
  d : ℕ
  head_older : t+2<C.u
  anchors : p<h ∧ h<C.u
  headHistory : History preRows s t d
  addr : preRows.length+1=C.v
  shape : C.older=restPrefix preRows s t p h C.u C.v
  base_owner : C.owner=C.v+3

def actual_stamp {P : Pat} {C : WideReadChart.Chart P} {N : Native C.source C.u C.v C.parent}
    {a : Args} (R : Returned C N a) : Stamp (actual R) where
  preRows := R.prefixRows
  s := C.anchor
  t := C.site
  p := (cold C N a.1 a.2.1 a.2.2).owner+1
  h := echoLo (cold C N a.1 a.2.1 a.2.2).owner N.index
  d := C.depth
  head_older := R.anchor_above
  anchors := by
    have later := R.anchor_after
    change _ < echoLo _ _ ∧ echoLo _ _ < R.anchor
    unfold echoLo echoHi at *
    omega
  headHistory := by
    let F := cold C N a.1 a.2.1 a.2.2
    obtain ⟨r,hr⟩ := N.oddIndex
    have form := cold_eq C N a
    rw [hr] at form
    have keep := older_retained F (k:=2*r) form
    rw [←hr] at keep
    have depth : F.headDepth=C.depth := cold_depth C N _ _ _
    rw [←depth]
    exact F.history.extend (keep.trans R.retained)
  addr := R.addr
  shape := rfl
  base_owner := rfl

theorem Stamp.older_eq {k : ℕ} {C : Chart k} (S : Stamp C) :
    C.older=(S.preRows++evens [S.s,S.t,S.t+1] [S.p] C.u C.v)++
      [atom S.s S.t S.p S.h C.u C.v] := by
  rw [S.shape,restPrefix]
  have move := evens_extend_public [S.s,S.t,S.t+1] [S.p] S.h C.u C.v
  rw [show [S.p,S.h]=[S.p]++[S.h] by rfl,move,List.append_assoc]
  unfold atom
  rfl

def suffix (u v p a : ℕ) : Row×ℕ := X_head u v (v+1) p a

def carried {k : ℕ} {C : Chart k} (S : Stamp C) (q : ℕ) : Slice :=
  ⟨C.v+2,[atom S.s S.t S.p S.h C.u C.v]++C.layout.blocks C.owner q++
    [suffix C.u C.v (C.v+2) (C.copy q).owner]⟩

theorem carried_present {k : ℕ} {C : Chart k} (S : Stamp C) (q : ℕ) :
    (carried S q).Present (C.copy q).site.preRows := by
  let U := S.preRows++evens [S.s,S.t,S.t+1] [S.p] C.u C.v
  have len : U.length+1=C.v+2 := by
    have v := S.addr
    simp only [U,List.length_append,evens_length,List.length_cons,List.length_nil]
    omega
  refine ⟨U,[],len,?_⟩
  change (C.older++C.layout.blocks C.owner q)++[_] = _
  rw [S.older_eq]
  simp only [carried,U,suffix,Chart.copy,List.append_assoc,List.append_nil]

theorem carried_stop {k : ℕ} {C : Chart k} (S : Stamp C) (q : ℕ) :
    (carried S q).stop=(C.copy q).owner+1 := by
  have e := C.layout.blocks_len (a:=C.owner) (by rfl) q
  have first := S.base_owner
  simp only [carried,Slice.stop,List.length_append,List.length_cons,List.length_nil,e,Chart.copy]
  omega

def blocks (u v p a k : ℕ) : ℕ → Pat
  | 0 => []
  | j+1 => blocks u v p a k j++bareWarm u v p (a+(3*k+5)*j) k

theorem blocks_length (u v p a k q : ℕ) :
    (blocks u v p a k q).length=(3*k+5)*q := by
  induction q with
  | zero => rfl
  | succ j ih => simp only [blocks,List.length_append,ih,bareWarm_length,Nat.mul_succ]

theorem layout_blocks {k : ℕ} (C : Chart k) (q : ℕ) :
    C.layout.blocks C.owner q=blocks C.u C.v (C.v+2) C.owner k q := by
  induction q with
  | zero => rfl
  | succ j ih =>
    rw [Layout.blocks,ih,blocks]
    change _++(C.window.map (mapRow (sh C.owner (C.owner+C.layout.width*j-C.owner))))=_ 
    rw [Nat.add_sub_cancel_left]
    have w : C.layout.width=3*k+5 := bareWarm_length .. 
    rw [w]
    unfold Chart.window
    rw [bareWarm_shift C.head_order (by omega) C.owner_gap]

theorem blocks_entries (u v p a k q : ℕ) :
    ∀ r∈blocks u v p a k q, ∀ x∈r.1,
      x=u ∨ x=v ∨ x=v+1 ∨ x=p ∨ (a≤x ∧ x≤a+(3*k+5)*q) := by
  induction q with
  | zero => simp [blocks]
  | succ j ih =>
    intro r hr x hx
    rw [blocks] at hr
    rcases List.mem_append.mp hr with old|new
    · have h := ih r old x hx
      rw [Nat.mul_succ]
      omega
    · have h := bareWarm_entries _ _ _ _ _ r new x hx
      rw [Nat.mul_succ]
      omega

theorem carried_entries {k : ℕ} {C : Chart k} (S : Stamp C) (q : ℕ) :
    ∀ r∈(carried S q).rows,∀ x∈r.1,
      x≤(carried S q).stop ∧ (C.u≤x → x<C.v+2 → x=C.u ∨ x=C.v ∨ x=C.v+1) := by
  intro r hr x hx
  have uv := C.head_order
  have st := S.headHistory.addresses.2
  have older := S.head_older
  have ⟨ph,hu⟩ := S.anchors
  have ow := S.base_owner
  have cpy : (C.copy q).owner=C.owner+(3*k+5)*q := by
    have h : C.layout.width=3*k+5 := bareWarm_length ..
    simp [Chart.copy,h]
  rw [carried_stop,cpy]
  simp only [carried,List.mem_append,List.mem_singleton] at hr
  rcases hr with (rfl|arch)|rfl
  · simp only [atom,evenHead,List.take_of_length_le (by simp : ([S.p,S.h] : List ℕ).length≤2),
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_range',Nat.one_mul] at hx
    rcases hx with h|⟨j,hj,rfl⟩ <;> omega
  · rw [layout_blocks C] at arch
    have names := blocks_entries _ _ _ _ _ _ r arch x hx
    omega
  · simp only [suffix,X_head,List.mem_cons,List.not_mem_nil,or_false,cpy] at hx
    omega

def spine (v b : ℕ) (e : Bool) : List ℕ := [v+2]++(if e then [b+1] else [])

theorem cuts (u v b a c : ℕ) (e : Bool) (early : e=false → a=b+1) :
    let w := spine v b e
    let T := tall u v w a c (parityPad e)
    fromEnd T (step w+2)=v+2 ∧ fromEnd T (step w+1)=b+1 ∧ fromEnd T 2=c+2 := by
  cases e with
  | false =>
    dsimp only
    rw [early rfl]
    obtain ⟨lo,hi⟩ := odd_read_cuts u v [] (v+2) (b+1) c
    exact ⟨lo,hi,by simpa [spine,parityPad,step] using at_own u v [v+2] (b+1) c 0 (by decide)⟩
  | true =>
    obtain ⟨lo,hi⟩ := even_read_cuts u v [] (v+2) (b+1) a c
    exact ⟨lo,hi,by simpa [spine,parityPad,step] using at_own u v [v+2,b+1] a c 1 (by decide)⟩

theorem ordered {u v b a c : ℕ} (e : Bool) (uv : u<v) (vb : v+2<b)
    (early : e=false → a=b+1) (late : e=true → b+1<a) (ac : a<c) :
    (tall u v (spine v b e) a c (parityPad e)).Pairwise (·<·) := by
  have step : b+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
  apply tall_ordered uv _ _ _ (by omega) ac
  · cases e <;> simp [spine,show v+2<b+1 by omega]
  · intro x hx
    cases e <;> simp [spine] at hx <;> omega
  · intro x hx
    cases e
    · simp [spine] at hx; omega
    · simp [spine] at hx
      have := late rfl
      omega

end LogicUnity.CrossRepo.WideBareWarmSource

#print axioms LogicUnity.CrossRepo.WideBareWarmSource.carried_present
#print axioms LogicUnity.CrossRepo.WideBareWarmSource.actual_stamp
