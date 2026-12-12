import LogicUnity.CrossRepo.WideRenewedWarm

/-! Bottom return at a relocated, possibly nonadjacent owner.
The first row and the old suitable-row anchors, not a fresh
native layout, certify the completion of the actual copy. -/
namespace LogicUnity.CrossRepo.WideOffsetBottom

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideCompletionWord WideWarmRibbon WideHeadCompletion
open LogicUnity.CrossRepo.WideWarmTall WideWarmEven WideWarmPair WideWarmExit
open LogicUnity.CrossRepo.WideWarmBottom WideRenewedWarm WideWarmSweep
open LogicUnity.CrossRepo.WideCleanupMiddle WideNormalizationTrace
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideWarmBottomSource (NamedAt)

structure SourceRows (u v p b : ℕ) where
  headRow : Row×ℕ
  rest : Pat
  size : p+rest.length+1=b
  firstPred : fromEnd headRow.1 3=v+2
  names : ∀ r∈headRow::rest,∀ x∈r.1, NamedAt u v p x ∧ x≤b
  anchors : ∀ r∈headRow::rest,suitable r.1=true →
    r.2<r.1.length ∧ r.1.getD r.2 0=p ∧ r.1.getD (r.2-1) 0=v+2

def SourceRows.slice {u v p b : ℕ} (J : SourceRows u v p b) : Slice :=
  ⟨p,(J.headRow::J.rest)++[hook u v p b]⟩

theorem SourceRows.stop_at {u v p b : ℕ} (J : SourceRows u v p b) :
    J.slice.stop=b+1 := by
  simp only [SourceRows.slice,Slice.stop,List.length_append,List.length_cons,List.length_nil]
  have e := J.size
  omega

def headSpine (v p b : ℕ) (e : Bool) : List ℕ :=
  [v+2,p]++(if e then [b+1] else [])

theorem cuts (u v p b a c : ℕ) (e : Bool) (atEnd : e=false → a=b+1) :
    let w := headSpine v p b e
    let t := tall u v w a c (parityPad e)
    fromEnd t (step w+2)=p ∧ fromEnd t (step w+1)=b+1 ∧ fromEnd t 2=c+3 := by
  cases e with
  | false =>
    dsimp only
    rw [atEnd rfl]
    obtain ⟨l,h⟩ := odd_read_cuts u v [v+2] p (b+1) c
    have own := at_own u v [v+2,p] (b+1) c 0 (by decide)
    exact ⟨l,h,by simpa [headSpine,parityPad,step] using own⟩
  | true =>
    dsimp only
    obtain ⟨l,h⟩ := even_read_cuts u v [v+2] p (b+1) a c
    have own := at_own u v [v+2,p,b+1] a c 1 (by decide)
    exact ⟨l,h,by simpa [headSpine,parityPad,step] using own⟩

theorem ordered {u v p b a c : ℕ} (e : Bool)
    (uv : u<v) (vp : v+2<p) (pb : p<b) (atEnd : e=false → a=b+1)
    (afterEnd : e=true → b+1<a) (ac : a<c) :
    (tall u v (headSpine v p b e) a c (parityPad e)).Pairwise (·<·) := by
  have ab : b+1≤a := by
    cases e
    · rw [atEnd rfl]
    · exact (afterEnd rfl).le
  apply tall_ordered uv _ _ _ (by omega) ac
  · cases e <;> simp [headSpine,vp,show v+2<b+1 by omega,show p<b+1 by omega]
  · intro z h
    cases e <;> simp [headSpine] at h <;> omega
  · intro z h
    cases e
    · simp [headSpine] at h
      omega
    · simp [headSpine] at h
      have := afterEnd rfl
      omega

theorem options {u v p b a c : ℕ} (e : Bool) (J : SourceRows u v p b)
    (uv : u<v) (vp : v+2<p) (pb : p<b) :
    ∀ r∈J.slice.rows,∀ x∈r.1,
      x≤J.slice.stop ∧ (u≤x → x<J.slice.start → x∈tall u v (headSpine v p b e) a c (parityPad e)) := by
  intro r hr x hx
  rw [J.stop_at]
  have H : NamedAt u v p x ∧ x≤b+1 := by
    rcases List.mem_append.mp hr with old|last
    · exact ⟨(J.names r old x hx).1,(J.names r old x hx).2.trans (by omega)⟩
    · obtain rfl := List.mem_singleton.mp last
      simp only [hook,transferRequest,List.mem_cons,List.not_mem_nil,or_false] at hx
      unfold NamedAt
      omega
  refine ⟨H.2,?_⟩
  intro xu xl
  change x<p at xl
  have c' : x=u ∨ x=v ∨ x=v+1 ∨ x=v+2 := by
    have := H.1
    unfold NamedAt at this
    omega
  simp only [tall,head,headSpine,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  tauto

theorem images {u v p b a c : ℕ} (e : Bool)
    (ord : (tall u v (headSpine v p b e) a c (parityPad e)).Pairwise (·<·)) :
    let f := relocate u v (headSpine v p b e) a c (parityPad e)
    f u=a ∧ f v=c ∧ f (v+1)=c+1 ∧ f (v+2)=c+2 := by
  have bound : ∀ i≤3,i<step (headSpine v p b e)-1-parityPad e := by
    intro i hi
    cases e <;> simp [step,headSpine,parityPad] <;> omega
  have f0 := relocate_head_at (i:=0) (by cases e <;> decide : parityPad e≤1) ord (bound 0 (by decide))
  have f1 := relocate_head_at (i:=1) (by cases e <;> decide : parityPad e≤1) ord (bound 1 (by decide))
  have f2 := relocate_head_at (i:=2) (by cases e <;> decide : parityPad e≤1) ord (bound 2 (by decide))
  have f3 := relocate_head_at (i:=3) (by cases e <;> decide : parityPad e≤1) ord (bound 3 (by decide))
  change relocate u v (headSpine v p b e) a c (parityPad e) u=a at f0
  change relocate u v (headSpine v p b e) a c (parityPad e) v=c at f1
  change relocate u v (headSpine v p b e) a c (parityPad e) (v+1)=c+2-1 at f2
  change relocate u v (headSpine v p b e) a c (parityPad e) (v+2)=c+3-1 at f3
  exact ⟨f0,f1,by rw [f2]; omega,by rw [f3]; omega⟩

theorem pred_mapped_first (Q D : Pat) (r : Row×ℕ) (f : ℕ → ℕ) (f0 : f 0=0) :
    completionPredecessor (Q++[mapRow f r]++D) (Q.length+1)=f (fromEnd r.1 3) := by
  unfold completionPredecessor
  rw [List.append_assoc Q,List.getD_append_right _ _ _ _ (by omega),
    show Q.length+1-1-Q.length=0 by omega]
  change fromEnd (r.1.map f) 3=_
  simp only [fromEnd,List.length_map]
  conv_lhs => enter [3]; rw [←f0]
  rw [List.getD_map]

theorem mapped_fields {u v p b : ℕ} (J : SourceRows u v p b) (f : ℕ → ℕ) (f0 : f 0=0) :
    ∀ r∈(J.headRow::J.rest).map (mapRow f), suitable r.1=true →
      r.2<r.1.length ∧ r.1.getD r.2 0=f p ∧ r.1.getD (r.2-1) 0=f (v+2) := by
  intro r hr fit
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  have h := J.anchors q hq (by simpa [mapRow,suitable] using fit)
  have e (i : ℕ) : (q.1.map f).getD i 0=f (q.1.getD i 0) := by
    conv_lhs => enter [3]; rw [←f0]
    rw [List.getD_map]
  change q.2<(q.1.map f).length ∧ (q.1.map f).getD q.2 0=f p ∧
    (q.1.map f).getD (q.2-1) 0=f (v+2)
  rw [List.length_map,e,e,h.2.1,h.2.2]
  exact ⟨h.1,rfl,rfl⟩


theorem offset_bottom_pair (P : Pat) (u v p b a c : ℕ) (e : Bool) (J : SourceRows u v p b)
    (ulo : 0<u) (uv : u<v) (vp : v+2<p) (pb : p<b)
    (be : e=false → a=b+1) (ba : e=true → b+1<a)
    (ac : a<c) (addr : P.length+1=c) (stable : Stable P)
    (present : J.slice.Present P) :
    ∃ P' a' c', ∃ K : BottomWindow P' a' c',
      a'=c+3 ∧ c'=c+3+b-p ∧ K.low=c+2 ∧
      K.window=(J.headRow::J.rest).map
        (mapRow (relocate u v (headSpine v p b e) a c (parityPad e))) ∧
      (∀ r∈K.window,∀ x∈r.1,NamedAt a c a' x) ∧ K.older=P++evens [u,v,v+1] [v+2,p] a c ∧ P<+:K.older ∧ Stable P' ∧
      Replay 2 ((P++evens [u,v,v+1] [v+2,p] a c)++
        [tallRequest u v (headSpine v p b e) a c (parityPad e)])
        (P'++evens [u,v,v+1] [v+2] a' c') := by
  let H := [u,v,v+1]
  let w := headSpine v p b e
  let pad := parityPad e
  let t := tallRequest u v w a c pad
  let f := relocate u v w a c pad
  let L := c+3
  let Q := P++evens H [v+2,p] a c
  let R := (J.headRow::J.rest).map (mapRow f)
  let P' := Q++R
  let S := P'.length+1
  let A := J.slice
  have hlen := J.size
  have pad1 : pad≤1 := by cases e <;> decide
  have bA : b+1≤a := by
    cases e
    · rw [be rfl]
    · exact (ba rfl).le
  have ord := ordered e uv vp pb be ba ac
  obtain ⟨rd,rs,own⟩ := cuts u v p b a c e be
  have fband (x : ℕ) (hx : p≤x) : f x=L+x-p := by
    change (if x<u then x else if x<fromEnd (tall u v w a c pad) (step w+2) then _
      else fromEnd (tall u v w a c pad) 2+x-fromEnd (tall u v w a c pad) (step w+2))=_
    rw [if_neg (by omega : ¬x<u),rd,if_neg (by omega : ¬x<p),own]
  have fp : f p=L := by rw [fband _ le_rfl]; omega
  have f0 : f 0=0 := if_pos ulo
  obtain ⟨fu,fv,fv1,fl⟩ := images e ord
  change f u=a at fu
  change f v=c at fv
  change f (v+1)=c+1 at fv1
  change f (v+2)=c+2 at fl
  have qLen : Q.length+1=L := by simp [Q,evens_length,L]; omega
  have sLen : S=L+(b-p) := by
    simp only [S,P',R,List.length_append,List.length_map,List.length_cons]
    omega
  have fa : mapRow f (hook u v p b)=transferRequest a c 2 L S := by
    have fb : f b=S := by rw [fband _ pb.le,sLen]; omega
    have fb1 : f (b+1)=S+1 := by rw [fband _ (by omega),sLen]; omega
    simp only [hook,transferRequest,mapRow,List.map_cons,List.map_nil,fu,fv,fl,fp,fb,fb1]
  have read : A.Present Q := present.extend (List.prefix_append ..)
  have aRows : A.rows.map (mapRow f)=R++[transferRequest a c 2 L S] := by
    simp only [A,SourceRows.slice,List.map_append,List.map_singleton,R,fa]
  have stQ : Stable Q := stable_even_suffix stable (evens_unsuitable H _ _ _ rfl)
  have pred (B : Pat) : completionPredecessor (P'++B) L=c+2 := by
    have h := pred_mapped_first Q (J.rest.map (mapRow f)++B) J.headRow f f0
    simpa only [P',R,List.map_cons,List.cons_append,List.nil_append,List.append_assoc,
      J.firstPred,fl,qLen] using h
  have fields : ∀ r∈R,suitable r.1=true →
      r.2<r.1.length ∧ r.1.getD r.2 0=L ∧ r.1.getD (r.2-1) 0=c+2 := by
    simpa only [fp,fl] using mapped_fields J f f0
  have local' (B : Pat) : ∀ r∈R,suitable r.1=true → Local (P'++B) r := by
    intro r hr fit
    obtain ⟨_,hi,lo⟩ := fields r hr fit
    unfold Local
    change _ ∨ (r.1.getD r.2 0-1<(P'++B).length ∧
      completionPredecessor (P'++B) (r.1.getD r.2 0)≤r.1.getD (r.2-1) 0)
    rw [hi,lo,pred]
    simp only [P',R,List.length_append,List.length_map,List.length_cons]
    exact Or.inr ⟨by omega,le_rfl⟩
  have stm : Stable P' := stable_append_local stQ (by simpa only [List.append_nil] using local' [])
  have mv1 := tall_slice_M Q A u v w a c pad pad1 ord read rd.symm
    (J.stop_at.trans rs.symm) (by omega) (options e J uv vp pb) stQ
    (by
      rw [aRows]
      intro r hr fit
      rcases List.mem_append.mp hr with h|h
      · simpa only [P',List.append_assoc] using local' [transferRequest a c 2 L S] _ h fit
      · obtain rfl := List.mem_singleton.mp h
        simp [transferRequest,suitable] at fit)
  change M (Q++[t])=some _ at mv1
  rw [aRows,←List.append_assoc] at mv1
  have shft : P++evens H [v+2] a c<+:P' := by
    have ext : evens H [v+2,p] a c=evens H [v+2] a c++[evenHead H [v+2,p] a c 2] :=
      evens_extend_public H [v+2] p a c
    change P++evens H [v+2] a c<+:(P++evens H [v+2,p] a c)++R
    rw [ext,←List.append_assoc P (evens H [v+2] a c)]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  obtain ⟨T,et⟩ := shft
  have mv2 := WideWarmTransfer.cleanup_middle_M P T H [v+2] a c L S addr (by omega)
    (by intro x hx; simp [H] at hx; omega) ac (by simp; omega) rfl (et.symm ▸ stm)
  change M ((P++evens H [v+2] a c++T)++[transferRequest a c 2 L S])=
      some ((P++evens H [v+2] a c++T)++evens H [v+2] L S) at mv2
  rw [et] at mv2
  have tl : (tall u v w a c pad).length≠6 ∧ (tall u v w a c pad).length≠5 := by
    rw [tall_length]
    cases e <;> simp [w,pad,step,headSpine,parityPad]
  have definedCase {X B : Pat} {tr : Row×ℕ} (n : X.length≠1)
      (h : M (X++[tr])=some B)
      (l : ¬(tr.1.take 3=[0,1,2] ∧ tr.1.length=6 ∧ tr.2=3)) (s : tr.1.length≠5) :
      case (X++[tr])=.M := by
    cases he : copied (X++[tr]) with
    | none => rw [M,he] at h; cases h
    | some _ => exact case_of_copy n he l s
  have h1 := definedCase (by omega : Q.length≠1) mv1 (fun h=>tl.1 h.2.1) tl.2
  have sQ : Q.length≤P'.length := (List.prefix_append Q R).length_le
  have h2 := definedCase (by omega : P'.length≠1) mv2
    (by simp [transferRequest,show a≠0 by omega]) (by simp [transferRequest])
  have mapBounds (x : ℕ) (h : NamedAt u v p x) (xB : x≤b) :
      NamedAt a c L (f x) ∧ f x≤S := by
    unfold NamedAt at h ⊢
    rcases h with low|rfl|rfl|rfl|rfl|high
    · have z : f x=x := if_pos low
      rw [z,sLen]
      omega
    · rw [fu,sLen]; omega
    · rw [fv,sLen]; omega
    · rw [fv1,sLen]; omega
    · rw [fl,sLen]; omega
    · rw [fband _ high,sLen]; omega
  have Rbounds (r : Row×ℕ) (hr : r∈R) (x : ℕ) (hx : x∈r.1) :
      NamedAt a c L x ∧ x≤S := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact mapBounds z (J.names s hs _ hz).1 (J.names s hs _ hz).2
  let K : BottomWindow P' L S := {
    older := Q
    window := R
    shape := rfl
    owner_at := qLen
    start_at := by simp only [S,P',List.length_append]; omega
    nonempty := by rw [sLen]; omega
    bounded := fun r hr x hx=>(Rbounds r hr x hx).2
    stableOlder := stQ
    localWindow := by simpa only [P',List.append_nil] using local' []
    low := c+2
    low_before := by dsimp [L]; omega
    predecessor := by simpa only [P',List.append_nil] using pred []
    anchors := fields
  }
  exact ⟨P',L,S,K,rfl,by rw [sLen]; dsimp [L]; omega,rfl,rfl,
    fun r hr x hx=>(Rbounds r hr x hx).1,rfl,List.prefix_append ..,stm,
    .transient h1 mv1 (.transient h2 mv2 (.done _))⟩

end LogicUnity.CrossRepo.WideOffsetBottom

#print axioms LogicUnity.CrossRepo.WideOffsetBottom.offset_bottom_pair
