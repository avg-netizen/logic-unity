import LogicUnity.CrossRepo.WideWarmSweep
import LogicUnity.CrossRepo.WideWarmBottomSource
import LogicUnity.CrossRepo.WideMixedLimit

/-! The bottom window crosses from the translated chart into
the archived native tail. We retain the true source and its
first predecessor so that this crossing is checked in Lean. -/
namespace LogicUnity.CrossRepo.WideWarmBottom

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideCompletionWord WideAlternatingSeam WideWarmRun
open LogicUnity.CrossRepo.WideWarmSweep WideWarmBottomSource WideWarmRibbon WideHeadCompletion
open LogicUnity.CrossRepo.WideWarmTall WideWarmEven WideWarmPair WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideCallerRank WideCleanupMiddle WideMixedLimit
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideCompletionRibbon (evenRows evenRow evenRows_length)
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)

def row3 (u v p q : ℕ) : Row×ℕ := evenRow [3,p,q] u v 3

def source (u v p q b : ℕ) (D : Pat) : Slice :=
  ⟨v+3,[row3 u v p q]++D++[retainedHead u v b]⟩

theorem source_in_prefix (P D Q : Pat) (u v p q b : ℕ)
    (addr : P.length+1=v) (owner : (P++evenRows [3,p,q] u v++D).length+1=b)
    (prefix' : (P++evenRows [3,p,q] u v++D)++[retainedHead u v b]<+:Q) :
    (source u v p q b D).Present Q ∧ (source u v p q b D).stop=b+1 := by
  have e : evenRows [3,p,q] u v=evenRows [3,p] u v++[row3 u v p q] := by
    simp [evenRows,List.range_succ,evenRow,LogicUnity.CrossRepo.WideCompletionRibbon.head,row3]
  have start : (P++evenRows [3,p] u v).length+1=v+3 := by
    simp [evenRows_length]
    omega
  constructor
  · have A : (source u v p q b D).Present
        ((P++evenRows [3,p,q] u v++D)++[retainedHead u v b]) := by
      refine ⟨P++evenRows [3,p] u v,[],start,?_⟩
      simp [source,e,List.append_assoc]
    exact A.extend prefix'
  · simp [source,Slice.stop,evenRows_length] at owner ⊢
    omega

def botSpine (v b : ℕ) (e : Bool) : List ℕ :=
  [v+2,v+3]++(if e then [b+1] else [])

theorem bot_of_site {k : ℕ} (C : HeadSite k) (e : Bool) (P : Pat) (a c b : ℕ)
    (w : C.spine=[C.v+2]) (p : C.parent=C.v+3) (q : C.start=b+1) :
    bottom C e P a c=
      (P++evens [C.u,C.v,C.v+1] [C.v+2,C.v+3] a c)++
        [tallRequest C.u C.v (botSpine C.v b e) a c (parityPad e)] := by
  simp [bottom,bottomSpine,botSpine,w,p,q]

theorem bottom_cuts (u v b a c : ℕ) (e : Bool) (atEnd : e=false → a=b+1) :
    let w := botSpine v b e
    let t := tall u v w a c (parityPad e)
    fromEnd t (step w+2)=v+3 ∧ fromEnd t (step w+1)=b+1 ∧ fromEnd t 2=c+3 := by
  cases e with
  | false =>
    dsimp only
    rw [atEnd rfl]
    obtain ⟨l,h⟩ := odd_read_cuts u v [v+2] (v+3) (b+1) c
    have own := at_own u v [v+2,v+3] (b+1) c 0 (by decide)
    exact ⟨l,h,by simpa [botSpine,parityPad,step] using own⟩
  | true =>
    dsimp only
    obtain ⟨l,h⟩ := even_read_cuts u v [v+2] (v+3) (b+1) a c
    have own := at_own u v [v+2,v+3,b+1] a c 1 (by decide)
    exact ⟨l,h,by simpa [botSpine,parityPad,step] using own⟩

theorem bottom_ordered {u v b a c : ℕ} (e : Bool)
    (uv : u<v) (vb : v+3<b) (atEnd : e=false → a=b+1)
    (afterEnd : e=true → b+1<a) (ac : a<c) :
    (tall u v (botSpine v b e) a c (parityPad e)).Pairwise (·<·) := by
  have ab : b+1≤a := by
    cases e
    · rw [atEnd rfl]
    · exact (afterEnd rfl).le
  apply tall_ordered uv _ _ _ (by omega) ac
  · cases e <;> simp [botSpine,show v+2<b+1 by omega,show v+3<b+1 by omega]
  · intro z h
    cases e <;> simp [botSpine] at h <;> omega
  · intro z h
    cases e
    · simp [botSpine] at h
      omega
    · simp [botSpine] at h
      have := afterEnd rfl
      omega

theorem names_source {u v p q b : ℕ} {D : Pat}
    (ulo : 3<u) (uv : u<v) (pq : p<q) (qu : q<u)
    (vb : v+3<b) (tail : Tail u v b D) :
    ∀ r∈(source u v p q b D).rows,∀ x∈r.1,Names u v x ∧ x≤b+1 := by
  intro r hr x hx
  simp only [source,List.mem_append,List.mem_singleton] at hr
  rcases hr with (rfl|d)|rfl
  · simp only [row3,evenRow,LogicUnity.CrossRepo.WideCompletionRibbon.head,List.take_of_length_le
      (by simp : ([3,p,q] : List ℕ).length≤3),List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false,List.mem_range',Nat.one_mul] at hx
    unfold Names
    rcases hx with h|⟨i,hi,rfl⟩
    all_goals omega
  · have ⟨n,l⟩ := tail.entries _ d _ hx
    exact ⟨n,by omega⟩
  · simp only [retainedHead,transferRequest,List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold Names
    omega

theorem source_options {u v p q b a c : ℕ} {D : Pat} (e : Bool)
    (ulo : 3<u) (uv : u<v) (pq : p<q) (qu : q<u) (vb : v+3<b)
    (tail : Tail u v b D) (stop : (source u v p q b D).stop=b+1) :
    ∀ r∈(source u v p q b D).rows,∀ x∈r.1,
      x≤(source u v p q b D).stop ∧
        (u≤x → x<(source u v p q b D).start → x∈tall u v (botSpine v b e) a c (parityPad e)) := by
  intro r hr x hx
  rw [stop]
  obtain ⟨ns,bd⟩ := names_source ulo uv pq qu vb tail r hr x hx
  refine ⟨bd,?_⟩
  intro xu xl
  change x<v+3 at xl
  have named : x=u ∨ x=v ∨ x=v+1 ∨ x=v+2 := by unfold Names at ns; omega
  simp only [tall,head,botSpine,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  tauto

theorem bottom_images {u v b a c : ℕ} (e : Bool)
    (ordered : (tall u v (botSpine v b e) a c (parityPad e)).Pairwise (·<·)) :
    let f := relocate u v (botSpine v b e) a c (parityPad e)
    f u=a ∧ f v=c ∧ f (v+1)=c+1 ∧ f (v+2)=c+2 := by
  have bound : ∀ i≤3,i<step (botSpine v b e)-1-parityPad e := by
    intro i hi
    cases e <;> simp [step,botSpine,parityPad] <;> omega
  have f0 := relocate_head_at (i:=0) (by cases e <;> decide : parityPad e≤1) ordered (bound 0 (by decide))
  have f1 := relocate_head_at (i:=1) (by cases e <;> decide : parityPad e≤1) ordered (bound 1 (by decide))
  have f2 := relocate_head_at (i:=2) (by cases e <;> decide : parityPad e≤1) ordered (bound 2 (by decide))
  have f3 := relocate_head_at (i:=3) (by cases e <;> decide : parityPad e≤1) ordered (bound 3 (by decide))
  change relocate u v (botSpine v b e) a c (parityPad e) u=a at f0
  change relocate u v (botSpine v b e) a c (parityPad e) v=c at f1
  change relocate u v (botSpine v b e) a c (parityPad e) (v+1)=c+2-1 at f2
  change relocate u v (botSpine v b e) a c (parityPad e) (v+2)=c+3-1 at f3
  exact ⟨f0,f1,by rw [f2]; omega,by rw [f3]; omega⟩

theorem row3_predecessor (Q B : Pat) (u v p q : ℕ) (f : ℕ → ℕ) :
    completionPredecessor (Q++[mapRow f (row3 u v p q)]++B) (Q.length+1)=f (v+2) := by
  unfold completionPredecessor
  rw [List.append_assoc Q,List.getD_append_right _ _ _ _ (by omega),
    show Q.length+1-1-Q.length=0 by omega]
  simp [row3,evenRow,LogicUnity.CrossRepo.WideCompletionRibbon.head,mapRow,fromEnd,List.range']

theorem odd_tail_map_local {u v b : ℕ} {D : Pat} (tail : Tail u v b D)
    (Q : Pat) (f : ℕ → ℕ)
    (pre : f (v+3)-1<Q.length) (pred : completionPredecessor Q (f (v+3))=f (v+2)) :
    ∀ r∈D.map (mapRow f), suitable r.1=true → Local Q r := by
  intro r hr hs
  obtain ⟨r0,hr0,rfl⟩ := List.mem_map.mp hr
  have h0 : suitable r0.1=true := by simpa [mapRow,suitable] using hs
  obtain ⟨idx,hi,lo⟩ := tail.odd r0 hr0 h0
  have dlo : r0.2-1<r0.1.length := by omega
  have get (i : ℕ) (il : i<r0.1.length) : (r0.1.map f).getD i 0=f (r0.1.getD i 0) := by
    rw [List.getD_eq_getElem _ _ il,List.getD_eq_getElem _ _ (by simpa using il)]
    simp
  unfold Local
  change _ ∨ (((r0.1.map f).getD r0.2 0)-1<Q.length ∧
       completionPredecessor Q ((r0.1.map f).getD r0.2 0)≤(r0.1.map f).getD (r0.2-1) 0)
  rw [get _ idx,get _ dlo,hi,lo,pred]
  exact Or.inr ⟨pre,le_rfl⟩


theorem source_even_rows {u v p q b : ℕ} (f : ℕ → ℕ) :
    suitable (mapRow f (row3 u v p q)).1=false ∧
      suitable (mapRow f (retainedHead u v b)).1=false := by
  simp [row3,evenRow,LogicUnity.CrossRepo.WideCompletionRibbon.head,mapRow,suitable,
    retainedHead,transferRequest]

theorem odd_tail_map_fields {u v b : ℕ} {D : Pat} (tail : Tail u v b D) (f : ℕ → ℕ) :
    ∀ r∈D.map (mapRow f), suitable r.1=true →
      r.2<r.1.length ∧ r.1.getD r.2 0=f (v+3) ∧ r.1.getD (r.2-1) 0=f (v+2) := by
  intro r hr hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  have ok : suitable q.1=true := by simpa [mapRow,suitable] using hs
  obtain ⟨pos,hi,lo⟩ := tail.odd q hq ok
  have g (i : ℕ) (il : i<q.1.length) : (q.1.map f).getD i 0=f (q.1.getD i 0) := by
    rw [List.getD_eq_getElem _ _ il,List.getD_eq_getElem _ _ (by simpa using il)]
    simp
  change q.2<(q.1.map f).length ∧ (q.1.map f).getD q.2 0=f (v+3) ∧
    (q.1.map f).getD (q.2-1) 0=f (v+2)
  rw [List.length_map,g _ pos,g _ (by omega),hi,lo]
  exact ⟨pos,rfl,rfl⟩

/-- The first mapped native row is the actual owner of this
whole copied window, from which the next ordinary node E reads. -/
structure BottomWindow (G : Pat) (a c : ℕ) where
  older : Pat
  window : Pat
  shape : G=older++window
  owner_at : older.length+1=a
  start_at : a+window.length=c
  nonempty : a<c
  bounded : ∀ r∈window,∀ x∈r.1,x≤c
  stableOlder : Stable older
  localWindow : ∀ r∈window,suitable r.1=true → Local (older++window) r
  low : ℕ
  low_before : low<a
  predecessor : completionPredecessor (older++window) a=low
  anchors : ∀ r∈window,suitable r.1=true →
    r.2<r.1.length ∧ r.1.getD r.2 0=a ∧ r.1.getD (r.2-1) 0=low

/-- Both literal M moves at the bottom return. The long copy
uses the predecessor of its *own first copied row*. -/
theorem bottom_pair (P D : Pat) (u v p q b a c : ℕ) (e : Bool)
    (ulo : 3<u) (uv : u<v) (pq : p<q) (qu : q<u) (vb : v+3<b)
    (be : e=false → a=b+1) (ba : e=true → b+1<a)
    (ac : a<c) (addr : P.length+1=c) (stable : Stable P)
    (tail : Tail u v b D)
    (present : (source u v p q b D).Present P) (stop : (source u v p q b D).stop=b+1) :
    ∃ P' a' c', ∃ K : BottomWindow P' a' c',
      a'=c+3 ∧ c'=c+3+b-(v+3) ∧ K.low=c+2 ∧
      K.window=([row3 u v p q]++D).map (mapRow (relocate u v (botSpine v b e) a c (parityPad e))) ∧
      K.older=P++evens [u,v,v+1] [v+2,v+3] a c ∧
      P<+:K.older ∧ Stable P' ∧ P'.length+1=c' ∧ v+2<a' ∧ a'<c' ∧
      Replay 2 ((P++evens [u,v,v+1] [v+2,v+3] a c)++
        [tallRequest u v (botSpine v b e) a c (parityPad e)])
        (P'++evens [u,v,v+1] [v+2] a' c') := by
  let H := [u,v,v+1]
  let w := botSpine v b e
  let pad := parityPad e
  let t := tallRequest u v w a c pad
  let f := relocate u v w a c pad
  let L := c+3
  let Q := P++evens H [v+2,v+3] a c
  let R := [mapRow f (row3 u v p q)]++D.map (mapRow f)
  let P' := Q++R
  let S := P'.length+1
  let A := source u v p q b D
  have pad1 : pad≤1 := by cases e <;> decide
  have bA : b+1≤a := by
    cases e
    · rw [be rfl]
    · exact (ba rfl).le
  have ord := bottom_ordered e uv vb be ba ac
  obtain ⟨rd,rs,own⟩ := bottom_cuts u v b a c e be
  have fband (x : ℕ) (hx : v+3≤x) : f x=L+x-(v+3) := by
    change (if x<u then x else if x<fromEnd (tall u v w a c pad) (step w+2) then _
      else fromEnd (tall u v w a c pad) 2+x-fromEnd (tall u v w a c pad) (step w+2))=_
    rw [if_neg (by omega : ¬x<u),rd,if_neg (by omega : ¬x<v+3),own]
  have fp : f (v+3)=L := by rw [fband _ le_rfl]; omega
  obtain ⟨fu,fv,fv1,fl⟩ := bottom_images e ord
  change f u=a at fu
  change f v=c at fv
  change f (v+1)=c+1 at fv1
  change f (v+2)=c+2 at fl
  have qLen : Q.length+1=L := by
    simp [Q,evens_length,L]
    omega
  have startL : A.start=v+3 := rfl
  have sLen : S=L+(b-(v+3)) := by
    have h := stop
    change A.stop=b+1 at h
    simp only [A,source,Slice.stop,List.length_append,List.length_singleton] at h
    simp only [S,P',R,List.length_append,List.length_singleton,List.length_map]
    omega
  have fLast : mapRow f (retainedHead u v b)=transferRequest a c 2 L S := by
    have fb : f b=S := by rw [fband _ (by omega),sLen]; omega
    have fb1 : f (b+1)=S+1 := by rw [fband _ (by omega),sLen]; omega
    simp only [retainedHead,transferRequest,mapRow,List.map_cons,List.map_nil,fu,fv,fl,fp,fb,fb1]
  have read : A.Present Q := present.extend (List.prefix_append ..)
  have aRows : A.rows.map (mapRow f)=R++[transferRequest a c 2 L S] := by
    simp only [A,source,List.map_append,List.map_cons,List.map_nil,R,fLast]
  have stQ : Stable Q := stable_even_suffix stable (evens_unsuitable H _ _ _ rfl)
  have ld (B : Pat) :
      ∀ r∈R,suitable r.1=true → Local (P'++B) r := by
    intro r hr fit
    rcases List.mem_append.mp hr with first|rest
    · obtain rfl := List.mem_singleton.mp first
      exact False.elim (Bool.false_ne_true ((source_even_rows (b:=b) f).1.symm.trans fit))
    · apply odd_tail_map_local tail (P'++B) f ?_ ?_ _ rest fit
      · rw [fp,←qLen]
        simp only [P',R,List.length_append,List.length_singleton,List.length_map]
        omega
      · have h := row3_predecessor Q (D.map (mapRow f)++B) u v p q f
        simpa only [P',R,fp,qLen,List.append_assoc] using h
  have stm : Stable P' := stable_append_local stQ (by simpa only [List.append_nil] using ld [])
  have mv1 := tall_slice_M Q A u v w a c pad pad1 ord read (startL.trans rd.symm)
    (stop.trans rs.symm) (by omega) (source_options e ulo uv pq qu vb tail stop) stQ
    (by
      rw [aRows]
      intro r hr fit
      rcases List.mem_append.mp hr with h|h
      · simpa only [P',List.append_assoc] using ld [transferRequest a c 2 L S] _ h fit
      · obtain rfl := List.mem_singleton.mp h
        simp [transferRequest,suitable] at fit)
  change M (Q++[t])=some _ at mv1
  rw [aRows,←List.append_assoc] at mv1
  have sh : P++evens H [v+2] a c<+:P' := by
    have eS : evens H [v+2,v+3] a c=evens H [v+2] a c++[evenHead H [v+2,v+3] a c 2] :=
      evens_extend_public H [v+2] (v+3) a c
    change P++evens H [v+2] a c<+:(P++evens H [v+2,v+3] a c)++R
    rw [eS,←List.append_assoc P (evens H [v+2] a c) [evenHead H [v+2,v+3] a c 2]]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  obtain ⟨T,et⟩ := sh
  have hm := WideWarmTransfer.cleanup_middle_M P T H [v+2] a c L S addr (by omega)
    (by intro x hx; simp [H] at hx; omega) ac (by simp; omega) rfl (et.symm ▸ stm)
  change M ((P++evens H [v+2] a c++T)++[transferRequest a c 2 L S])=
      some ((P++evens H [v+2] a c++T)++evens H [v+2] L S) at hm
  rw [et] at hm
  have tl : (tall u v w a c pad).length≠6 ∧ (tall u v w a c pad).length≠5 := by
    rw [tall_length]
    cases e <;> simp [w,pad,step,botSpine,parityPad]
  have cf {X B : Pat} {tr : Row×ℕ} (h : M (X++[tr])=some B) : copied (X++[tr])≠none := by
    intro e
    rw [M,e] at h
    cases h
  have cOf {X : Pat} {tr : Row×ℕ} (n : X.length≠1) (p : copied (X++[tr])≠none)
      (l : ¬(tr.1.take 3=[0,1,2] ∧ tr.1.length=6 ∧ tr.2=3))
      (s : tr.1.length≠5) :
      case (X++[tr])=.M := by
    cases h : copied (X++[tr]) with
    | none => contradiction
    | some _ => exact case_of_copy n h l s
  have h1 := cOf (by omega : Q.length≠1) (cf mv1) (fun h=>tl.1 h.2.1) tl.2
  have sQ : Q.length≤P'.length := (List.prefix_append Q R).length_le
  have h2 := cOf (by omega : P'.length≠1) (cf hm)
    (by simp [transferRequest,show a≠0 by omega]) (by simp [transferRequest])
  have fBound (x : ℕ) (named : Names u v x) (xb : x≤b) : f x≤S := by
    unfold Names at named
    rcases named with lt|rfl|rfl|rfl|rfl|band
    · have f' : f x=x := if_pos lt
      rw [f',sLen]
      omega
    · rw [fu,sLen]; omega
    · rw [fv,sLen]; omega
    · rw [fv1,sLen]; omega
    · rw [fl,sLen]; omega
    · rw [fband _ band,sLen]; omega
  have boundR : ∀ r∈R,∀ x∈r.1,x≤S := by
    intro r hr x hx
    have eR : R=([row3 u v p q]++D).map (mapRow f) := by simp [R]
    rw [eR] at hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have use : s∈A.rows := List.mem_append_left _ hs
    have n := (names_source ulo uv pq qu vb tail s use z hz).1
    apply fBound _ n
    rcases List.mem_append.mp hs with first|inD
    · obtain rfl := List.mem_singleton.mp first
      simp only [row3,evenRow,LogicUnity.CrossRepo.WideCompletionRibbon.head,
        List.take_of_length_le (by simp : ([3,p,q] : List ℕ).length≤3),
        List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_range',Nat.one_mul] at hz
      rcases hz with h|⟨i,hi,rfl⟩ <;> omega
    · exact (tail.entries _ inD _ hz).2
  let K : BottomWindow P' L S := {
    older := Q
    window := R
    shape := rfl
    owner_at := qLen
    start_at := by simp only [S,P',List.length_append]; omega
    nonempty := by rw [sLen]; omega
    bounded := boundR
    stableOlder := stQ
    localWindow := by simpa only [P',List.append_nil] using ld []
    low := c+2
    low_before := by dsimp [L]; omega
    predecessor := by
      have h := row3_predecessor Q (D.map (mapRow f)) u v p q f
      simpa only [R,List.append_assoc,qLen,fl] using h
    anchors := by
      intro r hr fit
      rcases List.mem_append.mp hr with first|rest
      · obtain rfl := List.mem_singleton.mp first
        exact False.elim (Bool.false_ne_true ((source_even_rows (b:=b) f).1.symm.trans fit))
      · simpa only [fp,fl] using odd_tail_map_fields tail f r rest fit
  }
  refine ⟨P',L,S,K,rfl,?_,rfl,?_,rfl,List.prefix_append ..,stm,rfl,by omega,by rw [sLen]; omega,
    .transient h1 mv1 (.transient h2 hm (.done _))⟩
  · rw [sLen]
    dsimp [L]
    omega
  · change R=_
    simp only [R,f,w,pad,List.map_append,List.map_singleton]

end LogicUnity.CrossRepo.WideWarmBottom

#print axioms LogicUnity.CrossRepo.WideWarmBottom.bottom_pair
