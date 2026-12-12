import LogicUnity.CrossRepo.WideBareWarmFan
import LogicUnity.CrossRepo.WideFirstHistory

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
open LogicUnity.CrossRepo.WideFirstHistory
open LogicUnity.CrossRepo.WideArchive (Slice)

def atomAt (s t p H u v j : ℕ) : Row×ℕ := ([s,t,t+1,p,H,u,v,v+1,j,j+1],5)

def atom (s t p h u v : ℕ) : Row×ℕ := atomAt s t p h u v (v+2)

theorem atom_evenHead (s t p h u v : ℕ) :
    evenHead [s,t,t+1] [p,h] u v 2=atom s t p h u v := by
  simp [atom,atomAt,evenHead,List.range',Nat.add_assoc]

structure Stamp {k : ℕ} (C : Chart k) where
  atomPrefix : Pat
  s : ℕ
  t : ℕ
  p : ℕ
  h : ℕ
  d : ℕ
  head_older : t+2<C.u
  anchors : p<h ∧ h<C.u
  atom_order : s<t
  firstHistory : FirstHistory C.older C.u C.v d
  addr : atomPrefix.length+1=C.parent
  shape : C.older=atomPrefix++[atomAt s t p h C.u C.v C.parent]
  base_owner : C.owner=C.parent+1

def actual_stamp {P : Pat} {C : WideReadChart.Chart P} {N : Native C.source C.u C.v C.parent}
    {a : Args} (R : Returned C N a) : Stamp (actual R) where
  atomPrefix := R.prefixRows++evens [C.anchor,C.site,C.site+1]
    [(cold C N a.1 a.2.1 a.2.2).owner+1] R.anchor R.caller
  s := C.anchor
  t := C.site
  p := (cold C N a.1 a.2.1 a.2.2).owner+1
  h := echoLo (cold C N a.1 a.2.1 a.2.2).owner N.index
  d := C.depth+1
  head_older := R.anchor_above
  anchors := by
    have later := R.anchor_after
    change _ < echoLo _ _ ∧ echoLo _ _ < R.anchor
    unfold echoLo echoHi at *
    omega
  atom_order := C.siteAbove
  firstHistory := by
    let F := cold C N a.1 a.2.1 a.2.2
    obtain ⟨r,hr⟩ := N.oddIndex
    have form := cold_eq C N a
    rw [hr] at form
    have keep := older_retained F (k:=2*r) form
    rw [←hr] at keep
    have depth : F.headDepth=C.depth := cold_depth C N _ _ _
    have old : History (actual R).older C.anchor C.site C.depth := by
      rw [←depth]
      exact F.history.extend (keep.trans (R.retained.trans (List.prefix_append ..)))
    exact .shifted (ofHistory old) R.anchor_above R.before (first_ribbon R.addr)
  addr := by
    have pos := R.addr
    simp only [actual,List.length_append,evens_length,List.length_cons,List.length_nil]
    omega
  shape := by
    unfold actual restPrefix
    let F := cold C N a.1 a.2.1 a.2.2
    let p := F.owner+1
    let H := echoLo F.owner N.index
    change R.prefixRows++evens [C.anchor,C.site,C.site+1] [p,H] R.anchor R.caller =
      (R.prefixRows++evens [C.anchor,C.site,C.site+1] [p] R.anchor R.caller)++
        [atomAt C.anchor C.site p H R.anchor R.caller (R.caller+2)]
    rw [show [p,H]=[p]++[H] by rfl,
      evens_extend_public [C.anchor,C.site,C.site+1] [p] H R.anchor R.caller,List.append_assoc]
    exact congrArg (fun x=>R.prefixRows++(evens [C.anchor,C.site,C.site+1] [p] R.anchor R.caller++[x]))
      (atom_evenHead C.anchor C.site p H R.anchor R.caller)
  base_owner := rfl

def suffix (u v p a : ℕ) : Row×ℕ := X_head u v (v+1) p a

def carried {k : ℕ} {C : Chart k} (S : Stamp C) (q : ℕ) : Slice :=
  ⟨C.parent,[atomAt S.s S.t S.p S.h C.u C.v C.parent]++C.layout.blocks C.owner q++
    [suffix C.u C.v (C.parent) (C.copy q).owner]⟩

theorem carried_present {k : ℕ} {C : Chart k} (S : Stamp C) (q : ℕ) :
    (carried S q).Present (C.copy q).site.preRows := by
  refine ⟨S.atomPrefix,[],S.addr,?_⟩
  change (C.older++C.layout.blocks C.owner q)++[_] = _
  rw [S.shape]
  simp only [carried,suffix,Chart.copy,List.append_assoc,List.append_nil]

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
    C.layout.blocks C.owner q=blocks C.u C.v (C.parent) C.owner k q := by
  induction q with
  | zero => rfl
  | succ j ih =>
    rw [Layout.blocks,ih,blocks]
    change _++(C.window.map (mapRow (sh C.owner (C.owner+C.layout.width*j-C.owner))))=_ 
    rw [Nat.add_sub_cancel_left]
    have w : C.layout.width=3*k+5 := bareWarm_length .. 
    rw [w]
    unfold Chart.window
    rw [bareWarm_shift C.head_order C.parent_gap.le C.owner_gap]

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
      x≤(carried S q).stop ∧ (C.u≤x → x<C.parent → x=C.u ∨ x=C.v ∨ x=C.v+1) := by
  intro r hr x hx
  have uv := C.head_order
  have st := S.atom_order
  have older := S.head_older
  have ⟨ph,hu⟩ := S.anchors
  have ow := S.base_owner
  have pg := C.parent_gap
  have cpy : (C.copy q).owner=C.owner+(3*k+5)*q := by
    have h : C.layout.width=3*k+5 := bareWarm_length ..
    simp [Chart.copy,h]
  rw [carried_stop,cpy]
  simp only [carried,List.mem_append,List.mem_singleton] at hr
  rcases hr with (rfl|arch)|rfl
  · simp only [atomAt,List.mem_cons,List.not_mem_nil,or_false] at hx
    have pg := C.parent_gap
    omega
  · rw [layout_blocks C] at arch
    have names := blocks_entries _ _ _ _ _ _ r arch x hx
    omega
  · simp only [suffix,X_head,List.mem_cons,List.not_mem_nil,or_false,cpy] at hx
    omega

def spine (p b : ℕ) (e : Bool) : List ℕ := [p]++(if e then [b+1] else [])

theorem cuts (u v p b a c : ℕ) (e : Bool) (early : e=false → a=b+1) :
    let w := spine p b e
    let T := tall u v w a c (parityPad e)
    fromEnd T (step w+2)=p ∧ fromEnd T (step w+1)=b+1 ∧ fromEnd T 2=c+2 := by
  cases e with
  | false =>
    dsimp only
    rw [early rfl]
    obtain ⟨lo,hi⟩ := odd_read_cuts u v [] p (b+1) c
    exact ⟨lo,hi,by simpa [spine,parityPad,step] using at_own u v [p] (b+1) c 0 (by decide)⟩
  | true =>
    obtain ⟨lo,hi⟩ := even_read_cuts u v [] p (b+1) a c
    exact ⟨lo,hi,by simpa [spine,parityPad,step] using at_own u v [p,b+1] a c 1 (by decide)⟩

theorem ordered {u v p b a c : ℕ} (e : Bool) (uv : u<v) (vp : v+1<p) (pb : p<b)
    (early : e=false → a=b+1) (late : e=true → b+1<a) (ac : a<c) :
    (tall u v (spine p b e) a c (parityPad e)).Pairwise (·<·) := by
  have step : b+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
  apply tall_ordered uv _ _ _ (by omega) ac
  · cases e <;> simp [spine,show p<b+1 by omega]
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
