import LogicUnity.CrossRepo.WideCleanupLong

/-! Exact source obligations for the first long cleanup move.
There is one suitable row in the archived even slice. Its
relocated predecessor is the only new completion test. -/

namespace LogicUnity.CrossRepo.WideArchiveEven

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionRibbon WideAlternatingSeam WideAlternatingRun
open LogicUnity.CrossRepo.WideArchive WideCleanupLong

theorem evenSlice_entries {k : ℕ} (C : Site (k+1)) :
    ∀ r∈(evenSlice C).rows, ∀ x∈r.1, x≤(evenSlice C).stop ∧
      (x<C.middleSeam →
        x=0 ∨ x=1 ∨ x=2 ∨ x∈C.spine ∨ x=C.parent ∨ x=C.start) := by
  let w := C.middleSpine
  let p := C.start
  let b := C.middleSeam
  let c := b+1
  let d := c+w.length+2
  let L := C.endZ
  have e : L=d+3*k+2 := rfl
  have stop : (evenSlice C).stop=L+1 := even_stop C
  have bP : p<b := C.parent_before'
  have lp : 2<p := C.parent_large'
  have lowEq : low w=C.parent := low_snoc _ _
  have old : ∀ x∈w,x∈C.spine ∨ x=C.parent := by
    intro x h
    simpa only [w,Site.middleSpine,List.mem_append,List.mem_singleton] using h
  have older (x : ℕ) (h : x∈w) : x<p := C.middle_older x h
  intro r hr x hx
  change r∈[X (low w) p b]++ribbon w p c++tape p b c d k++
    lastPair p b c (d+3*k)++[X (low w) b L] at hr
  rw [stop]
  simp only [List.mem_append,List.mem_singleton] at hr
  rcases hr with (((rfl|rr)|tt)|pp)|rfl
  · simp [X,lowEq] at hx
    have lq := C.parent_before
    have lqw := C.seam_before
    dsimp [d,c,b,p] at e bP lp ⊢
    omega
  · rcases ribbon_entries w p c r rr x hx with rfl|rfl|rfl|hw|rfl|⟨lo',hi'⟩
    · omega
    · omega
    · omega
    · have h := older _ hw
      rcases old _ hw with hs|eq
      · exact ⟨by dsimp [d,c] at e; omega,fun _=>Or.inr (Or.inr (Or.inr (Or.inl hs)))⟩
      · exact ⟨by dsimp [d,c] at e; omega,fun _=>Or.inr (Or.inr (Or.inr (Or.inr (Or.inl eq))))⟩
    · dsimp [d,c,p] at e bP lp ⊢
      omega
    · dsimp [d,c,b] at *
      omega
  · rcases tape_entries p b c d k r tt x hx with rfl|rfl|rfl|rfl|rfl|⟨lo',hi'⟩
    all_goals (dsimp [d,c,b,p] at *; omega)
  · rcases lastPair_entries p b c (d+3*k) r pp x hx with rfl|rfl|rfl|rfl|rfl|⟨lo',hi'⟩
    all_goals (dsimp [d,c,b,p] at *; omega)
  · simp [X,lowEq] at hx
    have q := C.parent_before
    have qq := C.seam_before
    dsimp [d,c,b,p] at e bP lp ⊢
    omega

theorem evenSlice_only_odd {k : ℕ} (C : Site (k+1)) :
    ∀ r∈(evenSlice C).rows, suitable r.1=true →
      r=oddRow C.middleSpine C.start (C.middleSeam+1) := by
  intro r hr hs
  change r∈[X (low C.middleSpine) C.start C.middleSeam]++
    ribbon C.middleSpine C.start (C.middleSeam+1)++
      tape C.start C.middleSeam (C.middleSeam+1) (C.middleSeam+1+C.middleSpine.length+2) k++
      lastPair C.start C.middleSeam (C.middleSeam+1) (C.middleSeam+1+C.middleSpine.length+2+3*k)++
      [X (low C.middleSpine) C.middleSeam C.endZ] at hr
  simp only [List.mem_append,List.mem_singleton] at hr
  rcases hr with (((rfl|rib)|tab)|pai)|rfl
  · simp [X,suitable] at hs
  · rcases List.mem_append.mp rib with even|odd
    · rw [evenRows_unsuitable _ _ _ _ even] at hs
      cases hs
    · exact List.mem_singleton.mp odd
  · rw [tape_unsuitable _ _ _ _ _ _ tab] at hs
    cases hs
  · rw [lastPair_unsuitable _ _ _ _ _ pai] at hs
    cases hs
  · simp [X,suitable] at hs

private theorem getD_map_valid (r : Row) (f : ℕ → ℕ) (i : ℕ)
    (lt : i<r.length) : (r.map f).getD i 0=f (r.getD i 0) := by
  rw [List.getD_eq_getElem _ _ lt,List.getD_eq_getElem _ _ (by simpa using lt)]
  simp

theorem evenSlice_local_over {k : ℕ} (C : Site (k+1)) (Q B : Pat) (f : ℕ → ℕ)
    (pre : (f C.start)-1<Q.length)
    (pred : completionPredecessor Q (f C.start)≤f C.parent) :
    ∀ r∈(evenSlice C).rows.map (mapRow f), suitable r.1=true →
      Local (Q++B) r := by
  intro r hr hs
  obtain ⟨r0,hr0,rfl⟩ := List.mem_map.mp hr
  have h0 : suitable r0.1=true := by simpa [suitable,mapRow] using hs
  obtain rfl := evenSlice_only_odd C r0 hr0 h0
  let e := oddRow C.middleSpine C.start (C.middleSeam+1)
  have hi : e.2<e.1.length := by simp [e,oddRow,head]
  have lo : e.2-1<e.1.length := by omega
  change Local (Q++B) (mapRow f e)
  unfold Local
  change ((e.1.map f).getD e.2 0 ≤ (e.1.map f).getD (e.2-1) 0) ∨
    ((e.1.map f).getD e.2 0-1 < (Q++_).length ∧
      completionPredecessor (Q++_) ((e.1.map f).getD e.2 0)≤
      (e.1.map f).getD (e.2-1) 0)
  rw [getD_map_valid _ _ _ hi,getD_map_valid _ _ _ lo,getD_odd_hi,getD_odd_lo,Site.middleSpine,low_snoc]
  right
  rw [predecessor_append _ _ pre]
  simp only [List.length_append]
  exact ⟨by omega,pred⟩

theorem evenSlice_local {k : ℕ} (C : Site (k+1)) (Q : Pat) (f : ℕ → ℕ)
    (pre : (f C.start)-1<Q.length)
    (pred : completionPredecessor Q (f C.start)≤f C.parent) :
    ∀ r∈(evenSlice C).rows.map (mapRow f), suitable r.1=true →
      Local (Q++(evenSlice C).rows.map (mapRow f)) r :=
  evenSlice_local_over C Q _ f pre pred

theorem literal_even_archive_M {k : ℕ} (C : Site (k+1))
    (Q : Pat) (w : List ℕ) (a c pad : ℕ)
    (small : pad≤1) (ordered : (tall w a c pad).Pairwise (·<·))
    (present : (evenSlice C).Present Q)
    (lo : C.middleSeam=fromEnd (tall w a c pad) (step w+2))
    (hi : C.next.start=fromEnd (tall w a c pad) (step w+1))
    (size : Q.length≠1) (st : Stable Q)
    (named : ∀ x, x=0 ∨ x=1 ∨ x=2 ∨ x∈C.spine ∨ x=C.parent ∨ x=C.start →
      x∈tall w a c pad)
    (pre : (relocate w a c pad C.start)-1<Q.length)
    (pred : completionPredecessor Q (relocate w a c pad C.start)≤
      relocate w a c pad C.parent) :
    M (Q++[tallRequest w a c pad])=
      some (Q++(evenSlice C).rows.map (mapRow (relocate w a c pad))) := by
  exact tall_slice_M Q (evenSlice C) w a c pad small ordered present lo
    ((even_stop C).trans hi) size
    (fun r hr x hx=>⟨(evenSlice_entries C _ hr _ hx).1,
      fun h=>named x ((evenSlice_entries C _ hr _ hx).2 h)⟩)
    st (evenSlice_local C Q _ pre pred)

theorem even_row_predecessor (w : List ℕ) (a c i : ℕ) (positive : 0 < i) :
    fromEnd (evenRow w a c i).1 3=c+i-1 := by
  let H := head (w.take i)++[a]
  have len : (List.range' c (i+2)).length=i+2 := by simp
  change fromEnd (H++List.range' c (i+2)) 3=c+i-1
  rw [fromEnd,List.length_append,len,List.getD_append_right _ _ _ _ (by omega),
    show H.length+(i+2)-3-H.length=i-1 by omega]
  have lt : i-1<(List.range' c (i+2)).length := by simp; omega
  rw [List.getD_eq_getElem _ _ lt,List.getElem_range']
  omega

theorem even_predecessor (P D : Pat) (w : List ℕ) (a c i : ℕ)
    (begin : P.length+1=c) (positive : 0 < i) (le : i ≤ w.length) :
    completionPredecessor (P++evenRows w a c++D) (c+i)=c+i-1 := by
  unfold completionPredecessor
  rw [List.append_assoc P,List.getD_append_right _ _ _ _ (by omega),
    show c+i-1-P.length=i by omega,List.getD_append _ _ _ _ (by rw [evenRows_length]; omega)]
  have get : (evenRows w a c).getD i ([],0)=evenRow w a c i := by
    have il : i<(evenRows w a c).length := by rw [evenRows_length]; omega
    rw [List.getD_eq_getElem _ _ il]
    simp [evenRows]
  rw [get,even_row_predecessor _ _ _ _ positive]

def selectedSpine {k : ℕ} (C : Site (k+1)) (even : Bool) : List ℕ :=
  C.spine++[C.parent,C.start,C.middleSeam]++(if even then [C.next.start] else [])

def parityPad (even : Bool) : ℕ := if even then 1 else 0

theorem selected_cuts {k : ℕ} (C : Site (k+1)) (even : Bool) (a c : ℕ)
    (anchor : even=false → a=C.next.start) :
    fromEnd (tall (selectedSpine C even) a c (parityPad even)) (step (selectedSpine C even)+2)=C.middleSeam ∧
    fromEnd (tall (selectedSpine C even) a c (parityPad even)) (step (selectedSpine C even)+1)=C.next.start := by
  cases even with
  | false =>
    rw [anchor rfl]
    have eq : selectedSpine C false=(C.spine++[C.parent,C.start])++[C.middleSeam] := by
      simp [selectedSpine,List.append_assoc]
    simpa only [eq,parityPad,if_false,Bool.false_eq_true] using
      odd_read_cuts (C.spine++[C.parent,C.start]) C.middleSeam C.next.start c
  | true =>
    have eq : selectedSpine C true=(C.spine++[C.parent,C.start])++[C.middleSeam,C.next.start] := by
      simp [selectedSpine,List.append_assoc]
    simpa only [eq,parityPad,if_true] using
      even_read_cuts (C.spine++[C.parent,C.start]) C.middleSeam C.next.start a c

theorem selected_images {k : ℕ} (C : Site (k+1)) (even : Bool) (a c : ℕ)
    (ordered : (tall (selectedSpine C even) a c (parityPad even)).Pairwise (·<·)) :
    let f := relocate (selectedSpine C even) a c (parityPad even)
    f C.parent=c+C.spine.length+2 ∧ f C.start=c+C.spine.length+3 := by
  let w := selectedSpine C even
  let l := step C.spine
  let pad := parityPad even
  have pad1 : pad≤1 := by cases even <;> decide
  have h : head w=(head C.spine)++[C.parent,C.start,C.middleSeam]++
        (if even then [C.next.start] else []) := by simp [w,head,selectedSpine,List.append_assoc]
  have h₁ : (head w).getD l 0=C.parent := by
    dsimp only [l]
    rw [h,←head_length C.spine]
    simp [List.append_assoc]
  have h₂ : (head w).getD (l+1) 0=C.start := by
    dsimp only [l]
    rw [h,←head_length C.spine,List.append_assoc (head C.spine),
      List.getD_append_right _ _ _ _ (by omega),
      show (head C.spine).length+1-(head C.spine).length=1 by omega]
    rfl
  have big : l+1<step w-1-pad := by
    cases even <;> simp [w,selectedSpine,step,l,pad,parityPad]
  have x₁ := relocate_head_at (i:=l) pad1 ordered (by omega : l<step w-1-pad)
  have x₂ := relocate_head_at (i:=l+1) pad1 ordered big
  rw [h₁] at x₁
  rw [h₂] at x₂
  simp [l,step] at x₁ x₂
  exact ⟨by simpa [Nat.add_assoc] using x₁,by simpa [Nat.add_assoc] using x₂⟩

/-- The archived even window makes precisely the first long
cleanup M when the current caller's even prefix is present.
The identity of the one copied odd predecessor is checked
from that prefix; it is not a separate rank assumption. -/
theorem long_even_M_at_ribbon {k : ℕ} (C : Site (k+1)) (even : Bool)
    (P D : Pat) (r : List ℕ) (a c : ℕ)
    (begin : P.length+1=c)
    (wide : C.spine.length+3≤r.length)
    (anchor : even=false → a=C.next.start)
    (ordered : (tall (selectedSpine C even) a c (parityPad even)).Pairwise (·<·))
    (present : (evenSlice C).Present (P++evenRows r a c++D))
    (stable : Stable (P++evenRows r a c++D)) :
    let Q := P++evenRows r a c++D
    let w := selectedSpine C even
    let pad := parityPad even
    M (Q++[tallRequest w a c pad])=
      some (Q++(evenSlice C).rows.map (mapRow (relocate w a c pad))) := by
  let Q := P++evenRows r a c++D
  let w := selectedSpine C even
  let pad := parityPad even
  let f := relocate w a c pad
  have pad1 : pad≤1 := by cases even <;> decide
  have named (x : ℕ) (h : x=0 ∨ x=1 ∨ x=2 ∨ x∈C.spine ∨ x=C.parent ∨ x=C.start) :
      x∈tall w a c pad := by
    simp only [tall,head,w,selectedSpine,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  obtain ⟨lo,hi⟩ := selected_cuts C even a c anchor
  obtain ⟨f1,f2⟩ := selected_images C even a c ordered
  have p1 : f C.parent=c+C.spine.length+2 := f1
  have p2 : f C.start=c+C.spine.length+3 := f2
  have pQ : Q.length=P.length+r.length+1+D.length := by simp [Q,evenRows_length,Nat.add_assoc]
  have pre : (f C.start)-1<Q.length := by omega
  have pred : completionPredecessor Q (f C.start)≤f C.parent := by
    rw [p1,p2,show c+C.spine.length+3=c+(C.spine.length+3) by omega]
    change completionPredecessor (P++evenRows r a c++D) (c+(C.spine.length+3))≤_
    rw [even_predecessor _ _ _ _ _ _ begin (by omega) wide]
    omega
  exact literal_even_archive_M C Q w a c pad pad1 ordered present lo.symm hi.symm
    (by omega) stable named pre pred

end LogicUnity.CrossRepo.WideArchiveEven

#print axioms LogicUnity.CrossRepo.WideArchiveEven.long_even_M_at_ribbon

#print axioms LogicUnity.CrossRepo.WideArchiveEven.even_predecessor

#print axioms LogicUnity.CrossRepo.WideArchiveEven.literal_even_archive_M
