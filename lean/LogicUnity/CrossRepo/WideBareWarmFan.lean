import LogicUnity.CrossRepo.WideNativeWarmReduce
import LogicUnity.CrossRepo.WideWarmSweep

/-! The bare warm limit opens a power-of-two fan of
literal shifted copies of its own width. The old atom
and head predecessor are retained at every child. -/
namespace LogicUnity.CrossRepo.WideBareWarmFan

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeBottomSource WideNativeBottomCopy WideNativeBottomReturn
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion WideHeadEven WideWarmExit
open LogicUnity.CrossRepo.WideAlternatingSeam (Y Y_case predecessor_append)
open LogicUnity.CrossRepo.WideCompletionWord WideNormalizationTrace WideEmptySpine
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)

theorem bareWarm_shift {u v p a k : ℕ} (uv : u<v) (vp : v+1≤p) (pa : p<a) (d : ℕ) :
    (bareWarm u v p a k).map (mapRow (sh a d))=bareWarm u v p (a+d) k := by
  have fixed (x : ℕ) (h : x<a) : sh a d x=x := if_pos h
  have aff (i : ℕ) : sh a d (a+i)=a+d+i := by
    simp [sh,show ¬a+i<a by omega]
    omega
  have ar : sh a d a=a+d := by simpa only [Nat.add_zero] using aff 0
  unfold bareWarm
  simp only [List.map_append,List.map_singleton]
  rw [ribbonHead_map (c':=a+d+1) (fun i _=>by simpa only [Nat.add_assoc] using aff (1+i))]
  rw [tape_head_map (j':=a+d+3) (fun i _=>by simpa only [Nat.add_assoc] using aff (3+i))]
  rw [pair_head_map (j':=a+d+3+3*k) (fun i _=>by simpa only [Nat.add_assoc] using aff (3+3*k+i))]
  simp only [X_head,mapRow,List.map_cons,List.map_nil,fixed u (by omega),fixed v (by omega),
    fixed (v+1) (by omega),fixed p pa,ar,aff]

structure Chart (k : ℕ) where
  older : Pat
  u : ℕ
  v : ℕ
  parent : ℕ
  owner : ℕ
  head_order : u<v
  parent_gap : v+1<parent
  owner_gap : parent<owner
  owner_at : older.length+1=owner
  stable : Stable older
  predecessor : completionPredecessor older parent=v+1
  base_in_older : base<+:older

def Chart.window {k : ℕ} (C : Chart k) : Pat := bareWarm C.u C.v (C.parent) C.owner k
def Chart.start {k : ℕ} (C : Chart k) : ℕ := C.owner+3*k+5
def Chart.pattern {k : ℕ} (C : Chart k) : Pat :=
  (C.older++C.window)++[nodeRow C.owner C.start]

theorem Chart.window_local {k : ℕ} (C : Chart k) :
    ∀ r∈C.window,suitable r.1=true→Local (C.older++C.window) r := by
  intro r hr hs
  obtain rfl := bareWarm_only_odd _ _ _ _ _ r hr hs
  have bound := C.owner_gap
  have par := C.parent_gap
  have len := C.owner_at
  change (C.parent≤C.v+1) ∨ (C.parent-1<(C.older++C.window).length ∧
    completionPredecessor (C.older++C.window) (C.parent)≤C.v+1)
  rw [predecessor_append _ _ (by omega),C.predecessor]
  exact Or.inr ⟨by simp only [List.length_append]; omega,le_rfl⟩

theorem Chart.bound {k : ℕ} (C : Chart k) :
    ∀ r∈C.window,∀ x∈r.1,x≤C.owner+C.window.length := by
  intro r hr x hx
  have uv := C.head_order
  have vo := C.owner_gap
  have par := C.parent_gap
  have h := bareWarm_entries _ _ _ _ _ r hr x hx
  simp only [Chart.window,bareWarm_length]
  omega

theorem Chart.positive {k : ℕ} (C : Chart k) : 0<C.window.length := by
  simp [Chart.window,bareWarm_length]
def Chart.layout {k : ℕ} (C : Chart k) : Layout :=
  suffixLayout C.owner C.window C.positive C.bound

theorem Chart.stableBlocks {k : ℕ} (C : Chart k) :
    ∀ j, Stable (C.older++C.layout.blocks C.owner j) := by
  intro j
  induction j with
  | zero => simpa only [Layout.blocks,List.append_nil] using C.stable
  | succ j ih =>
    let D := C.layout.blocks C.owner j
    have ln : D.length=C.layout.width*j := C.layout.blocks_len le_rfl j
    rw [Layout.blocks,←List.append_assoc]
    apply stable_append_local ih
    intro r hr hs
    change r∈C.window.map (mapRow (sh C.owner (C.owner+C.layout.width*j-C.owner))) at hr
    rw [show C.owner+C.layout.width*j-C.owner=D.length by rw [ln,Nat.add_sub_cancel_left]] at hr
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hr
    have hl := local_shift (D:=D) C.owner_at (C.window_local s mem (by simpa [mapRow,suitable] using hs))
    change Local ((C.older++D)++C.window.map
      (mapRow (sh C.owner (C.owner+C.layout.width*j-C.owner)))) _
    rwa [show C.owner+C.layout.width*j-C.owner=D.length by rw [ln,Nat.add_sub_cancel_left]]

def Chart.copy {k : ℕ} (C : Chart k) (q : ℕ) : Chart k where
  older := C.older++C.layout.blocks C.owner q
  u := C.u
  v := C.v
  parent := C.parent
  owner := C.owner+C.layout.width*q
  head_order := C.head_order
  parent_gap := C.parent_gap
  owner_gap := C.owner_gap.trans_le (by omega)
  owner_at := by
    have h := C.owner_at
    rw [List.length_append,C.layout.blocks_len (a:=C.owner) (by rfl) q]
    omega
  stable := C.stableBlocks q
  predecessor := by
    rw [predecessor_append _ _ (by have := C.owner_at; have := C.owner_gap; have := C.parent_gap; omega),C.predecessor]
  base_in_older := C.base_in_older.trans (List.prefix_append ..)

theorem Chart.copy_snoc {k : ℕ} (C : Chart k) (q : ℕ) :
    C.older++C.layout.blocks C.owner (q+1)=(C.copy q).older++(C.copy q).window := by
  rw [Layout.blocks,←List.append_assoc]
  change (C.copy q).older ++ (C.window.map (mapRow (sh C.owner
    (C.owner+C.layout.width*q-C.owner))))=_
  rw [Nat.add_sub_cancel_left]
  unfold Chart.window
  rw [bareWarm_shift C.head_order C.parent_gap.le C.owner_gap]
  rfl

theorem Chart.is_limit {k : ℕ} (C : Chart k) : case C.pattern=.limit := by
  obtain ⟨D,eq⟩ := C.base_in_older.trans (List.prefix_append C.older C.window)
  unfold Chart.pattern
  rw [←eq,case_node]
  simp [show C.owner≠0 by have := C.owner_gap; have := C.parent_gap; omega]

def Chart.extra (m : ℕ) := 2^(m+1)-1

theorem Chart.opens {k : ℕ} (C : Chart k) (m : ℕ) :
    E C.pattern (m+1)=some ((C.copy (Chart.extra m)).older++(C.copy (Chart.extra m)).window) := by
  have pos : 3≤C.owner := by have := C.owner_gap; have := C.parent_gap; omega
  have eq := E_suffix C.owner_at pos C.positive C.bound C.start (m+1)
  have count : Chart.extra m+1=2^(m+1) := by
    unfold Chart.extra
    have := Nat.two_pow_pos (m+1)
    omega
  change E C.pattern (m+1)=some (C.older++C.layout.blocks C.owner (2^(m+1))) at eq
  rwa [←count,C.copy_snoc] at eq

def Chart.cut {k : ℕ} (C : Chart k) : Pat :=
  cutY (C.older++[X_head C.u C.v (C.v+1) (C.parent) C.owner])
    C.u C.v [] (C.parent) C.owner (C.owner+1) k

theorem Chart.window_shape {k : ℕ} (C : Chart k) :
    C.older++C.window=C.cut++[Y (C.parent) C.owner (C.owner+1) (C.start-1)] := by
  simp only [Chart.window,bareWarm,Chart.cut,Chart.start,cutY,readY,pair_head,
    List.length_nil,Nat.add_zero,List.append_assoc]
  have e : C.owner+3+3*k+1=C.owner+3*k+5-1 := by omega
  rw [e]
  rfl

theorem Chart.first_Y {k : ℕ} (C : Chart k) :
    Replay 1 (C.older++C.window) (C.cut++ribbonHead [C.u,C.v,C.v+1] [C.parent] (C.owner+1)
      (C.start-1)++tape_head C.u C.v (C.owner+1) (C.start-2) (C.start-1) (C.start+2) k) := by
  let P := C.older++[X_head C.u C.v (C.v+1) (C.parent) C.owner]
  have pre : P.length+1=C.owner+1 := by simp [P,C.owner_at]
  have eq := C.window_shape
  have cut : C.cut=(C.older++C.window).dropLast := by rw [eq,List.dropLast_concat]
  have st : Stable C.cut := by
    have shape : C.cut=C.older++(C.window).dropLast := by
      rw [cut,List.dropLast_append_of_ne_nil (by intro h; have := C.positive; simp [h] at this)]
    rw [shape]
    apply stable_append_local C.stable
    intro r hr fit
    have mem := (List.dropLast_prefix C.window).mem hr
    obtain rfl := bareWarm_only_odd _ _ _ _ _ r mem fit
    have sz := C.owner_at
    have gap := C.owner_gap
    have pg := C.parent_gap
    change (C.parent≤C.v+1) ∨ (C.parent-1<(C.older++C.window.dropLast).length ∧
      completionPredecessor (C.older++C.window.dropLast) (C.parent)≤C.v+1)
    rw [predecessor_append _ _ (by omega),C.predecessor]
    exact Or.inr ⟨by simp only [List.length_append]; omega,le_rfl⟩
  have pp : completionPredecessor C.cut (C.parent)=C.v+1 := by
    unfold Chart.cut cutY
    rw [List.append_assoc C.older,List.append_assoc C.older,predecessor_append _ _
      (by have := C.owner_gap; have := C.owner_at; have := C.parent_gap; omega),C.predecessor]
  have pc : completionPredecessor C.cut (C.owner+1)=C.parent := by
    unfold Chart.cut cutY readY
    rw [←List.append_assoc P,List.append_assoc (P++ribbonHead [C.u,C.v,C.v+1] [] (C.parent) (C.owner+1))]
    exact first_head_predecessor _ _ _ _ _ _ pre
  have go := empty_Y P C.u C.v (C.parent) C.owner (C.owner+1) k pre C.head_order C.parent_gap
    C.owner_gap (by omega) st pp pc
  have L : endY [] (C.owner+1) k=C.start-1 := by simp [endY,Chart.start]; omega
  have cL : C.start-1-1=C.start-2 := by omega
  have dL : C.start-1+3=C.start+2 := by unfold Chart.start; omega
  change M (C.cut++[Y (C.parent) C.owner (C.owner+1) (endY [] (C.owner+1) k)])=
    some (C.cut++ribbonHead [C.u,C.v,C.v+1] [C.parent] (C.owner+1) _++_) at go
  rw [L,cL,dL] at go
  have MCase : case (C.cut++[Y (C.parent) C.owner (C.owner+1) (C.start-1)])=.M := by
    apply Y_case
    · rw [←eq,List.length_append,Chart.window,bareWarm_length]
      omega
    · intro none
      rw [M,none] at go
      cases go
    · have := C.parent_gap; omega
  rw [eq]
  exact .transient MCase go (.done _)

open LogicUnity.CrossRepo.WideNativeWarmReduce WideArchiveStore

def actual {P : Pat} {C : WideReadChart.Chart P} {N : Native C.source C.u C.v C.parent}
    {a : Args} (R : Returned C N a) : Chart (N.index-1) where
  older := restPrefix R.prefixRows C.anchor C.site ((cold C N a.1 a.2.1 a.2.2).owner+1)
    (WideNativeEchoSource.echoLo (cold C N a.1 a.2.1 a.2.2).owner N.index) R.anchor R.caller
  u := R.anchor
  v := R.caller
  parent := R.caller+2
  owner := R.caller+3
  head_order := R.before
  parent_gap := by omega
  owner_gap := by omega
  owner_at := by
    have len := R.addr
    simp only [restPrefix,List.length_append,evens_length,List.length_cons,List.length_nil]
    omega
  stable := stable_even_suffix R.stablePrefix (evens_unsuitable _ _ _ _ rfl)
  predecessor := by
    simpa only [restPrefix,List.append_nil] using prior_even_pred R.prefixRows [] _ _ _ _ _ _ R.addr
  base_in_older := by
    let F := cold C N a.1 a.2.1 a.2.2
    obtain ⟨r,hr⟩ := N.oddIndex
    have form := cold_eq C N a
    rw [hr] at form
    have keep := older_retained F (k:=2*r) form
    rw [←hr] at keep
    exact F.base_in_older.trans (keep.trans (R.retained.trans (List.prefix_append ..)))

theorem actual_pattern {P : Pat} {C : WideReadChart.Chart P} {N : Native C.source C.u C.v C.parent}
    {a : Args} (R : Returned C N a) : (actual R).pattern=R.pattern := by
  unfold actual Chart.pattern Chart.start Chart.window Returned.pattern limit endAddress
  have c : R.caller+3+3*(N.index-1)+5=R.caller+8+3*(N.index-1) := by omega
  simp only [c]

open LogicUnity.CrossRepo.WideWarmRun WideWarmSweep

def Chart.site {k : ℕ} (C : Chart k) : HeadSite k where
  u := C.u
  v := C.v
  head_increases := C.head_order
  preRows := C.older++[X_head C.u C.v (C.v+1) (C.parent) C.owner]
  spine := []
  parent := C.parent
  seam := C.owner
  start := C.owner+1
  start_at := by simp [C.owner_at]
  parent_large := C.parent_gap
  parent_before := C.owner_gap
  seam_before := Nat.lt_succ_self _
  older := by simp
  small := C.parent_gap
  stable := stable_even_suffix C.stable (by simp [X_head,suitable])
  pred := by
    change completionPredecessor (C.older++[_]) (C.parent)=C.v+1
    rw [predecessor_append _ _ (by have := C.owner_at; have := C.owner_gap; have := C.parent_gap; omega),C.predecessor]

theorem Chart.site_pattern {k : ℕ} (C : Chart k) :
    C.site.pattern=C.older++C.window := by
  rw [C.window_shape]
  unfold HeadSite.pattern HeadSite.cut Chart.site
  have h : endY [] (C.owner+1) k=C.start-1 := by simp [endY,Chart.start]; omega
  simp only [h,Chart.cut]

theorem Chart.sweep {r : ℕ} (C : Chart (2*r)) :
    ∃ e P a c, (e=false → a=C.owner+1) ∧ (e=true → C.owner+1<a) ∧
      Stable P ∧ P.length+1=c ∧ a<c ∧ C.site.preRows<+:P ∧
      Replay (7*r+1) (C.older++C.window) (bottom C.site e P a c) := by
  obtain ⟨e,P,a,c,h,st,len,ac,keep,sweep⟩ :=
    even_sweep_to_bottom r C.site (by simp [Chart.site]) (by simp [Chart.site])
  have initial := HeadSite.run (2*r) C.site
  rw [C.site_pattern] at initial
  have all := initial.append sweep
  rw [show 2*(2*r)+1+3*r=7*r+1 by omega] at all
  exact ⟨e,P,a,c,h.1,h.2,st,len,ac,keep,all⟩

theorem Chart.open_sweep {r : ℕ} (C : Chart (2*r)) (m : ℕ) :
    let S := C.copy (Chart.extra m)
    ∃ B e P a c, E C.pattern (m+1)=some B ∧
      (e=false → a=S.owner+1) ∧ (e=true → S.owner+1<a) ∧
      Stable P ∧ P.length+1=c ∧ a<c ∧ S.site.preRows<+:P ∧
      Replay (7*r+1) B (bottom S.site e P a c) := by
  let S := C.copy (Chart.extra m)
  obtain ⟨e,P,a,c,early,late,st,len,ac,keep,run⟩ := S.sweep
  exact ⟨S.older++S.window,e,P,a,c,C.opens m,early,late,st,len,ac,keep,run⟩

end LogicUnity.CrossRepo.WideBareWarmFan

#print axioms LogicUnity.CrossRepo.WideBareWarmFan.Chart.opens
#print axioms LogicUnity.CrossRepo.WideBareWarmFan.Chart.first_Y
#print axioms LogicUnity.CrossRepo.WideBareWarmFan.actual_pattern
#print axioms LogicUnity.CrossRepo.WideBareWarmFan.Chart.open_sweep
