import LogicUnity.CrossRepo.WideArchiveEven

/-! Compose the two actual M moves in a long cleanup cycle.
The result is a new even prefix, with the original archive
still intact. -/
namespace LogicUnity.CrossRepo.WideCleanupPair

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon WideAlternatingSeam
open LogicUnity.CrossRepo.WideAlternatingRun WideArchive WideCleanupLong WideArchiveEven
open LogicUnity.CrossRepo.WideCleanupMiddle WideNormalizationTrace

private theorem Local.triv {Q : Pat} {r : Row×ℕ} (h : Local Q r) : Triv Q r := by
  let hi := r.1.getD r.2 0
  let lo := r.1.getD (r.2-1) 0
  change hi≤lo ∨ (hi-1<Q.length ∧ completionPredecessor Q hi≤lo) at h
  change ((chainXs Q lo hi hi).drop 1).dropLast=[]
  rcases h with le|⟨_,edge⟩
  · rw [chainXs_stop _ (not_lt.mpr le)]
    rfl
  · by_cases o : hi≤lo
    · rw [chainXs_stop _ (not_lt.mpr o)]
      rfl
    · have chain : chainXs Q lo hi hi=[hi,completionPredecessor Q hi] := by
        conv_lhs => arg 3; rw [show hi=hi-1+1 by omega]
        rw [chainXs_follow_gap _ (by omega : lo<hi) rfl,chainXs_stop _ (not_lt.mpr edge)]
      rw [chain]
      rfl

theorem stable_append_local {P B : Pat} (h : Stable P)
    (loc : ∀ r∈B, suitable r.1=true → Local (P++B) r) :
    Stable (P++B) := by
  intro T r hr suit
  rcases List.mem_append.mp hr with old|new
  · simpa only [List.append_assoc] using h (B++T) _ old suit
  · exact Local.triv (local_append (loc _ new suit) T)

def currentRows {k : ℕ} (C : Site (k+1)) (P : Pat) (a c : ℕ) : Pat :=
  P++evenRows (selectedSpine C false) a c

def current {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ) : Pat :=
  currentRows C P a c++[tallRequest (selectedSpine C even) a c (parityPad even)]

def shiftedPrefix {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ) : Pat :=
  currentRows C P a c ++
    (readZ C.middleSpine C.start C.middleSeam k).map
      (mapRow (relocate (selectedSpine C even) a c (parityPad even)))

def secondAddress {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ) : ℕ :=
  (shiftedPrefix C even P a c).length+1

def middle {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ) : Pat :=
  shiftedPrefix C even P a c++
    [transferRequest a c (C.spine.length+2) ((currentRows C P a c).length+1)
      (secondAddress C even P a c)]

def afterPair {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ) : Pat :=
  shiftedPrefix C even P a c ++ evenRows (C.spine++[C.parent])
    ((currentRows C P a c).length+1) (secondAddress C even P a c)

theorem current_own {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ)
    (begin : P.length+1=c) :
    fromEnd (tall (selectedSpine C even) a c (parityPad even)) 2=
      (currentRows C P a c).length+1 := by
  cases even <;>
    rw [at_own _ _ _ _ (by decide)] <;>
    simp [step,selectedSpine,parityPad,currentRows,evenRows_length] <;> omega

theorem current_count {k : ℕ} (C : Site (k+1)) (P : Pat) (a c : ℕ) :
    (currentRows C P a c).length=P.length+C.spine.length+4 := by
  simp [currentRows,evenRows_length,selectedSpine,Nat.add_assoc]

theorem second_length {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ) :
    (shiftedPrefix C even P a c).length+1 =
      (currentRows C P a c).length+(evenSlice C).rows.length := by
  simp [shiftedPrefix,evenSlice,List.length_append,Nat.add_assoc]

private theorem relocated_end {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ)
    (begin : P.length+1=c)
    (anchor : even=false → a=C.next.start)
    (ordered : (tall (selectedSpine C even) a c (parityPad even)).Pairwise (·<·)) :
    mapRow (relocate (selectedSpine C even) a c (parityPad even))
      (X (low C.middleSpine) C.middleSeam C.endZ) =
      transferRequest a c (C.spine.length+2) ((currentRows C P a c).length+1)
        (secondAddress C even P a c) := by
  let w := selectedSpine C even
  let pad := parityPad even
  let f := relocate w a c pad
  let L := (currentRows C P a c).length+1
  let S := secondAddress C even P a c
  have pad1 : pad≤1 := by cases even <;> decide
  have iwo : 0<step w-1-pad := by cases even <;> simp [w,pad,step,selectedSpine,parityPad]
  have io : 1<step w-1-pad := by cases even <;> simp [w,pad,step,selectedSpine,parityPad]
  have z := relocate_head_at (i:=0) pad1 ordered iwo
  have o := relocate_head_at (i:=1) pad1 ordered io
  change f 0=a at z
  change f 1=c+1-1 at o
  have one : f 1=c := by simpa using o
  obtain ⟨old,now⟩ := selected_images C even a c ordered
  obtain ⟨left,right⟩ := selected_cuts C even a c anchor
  have own : fromEnd (tall w a c pad) 2=L := current_own C even P a c begin
  have high (x : ℕ) (h : C.middleSeam≤x) : f x=L+x-C.middleSeam := by
    change (if x<fromEnd (tall w a c pad) (step w+2) then _ else _)=_
    rw [left,if_neg (not_lt.mpr h),own]
  have bb : f C.middleSeam=L := by rw [high _ le_rfl]; omega
  have ln := second_length C even P a c
  have len : S+1=C.endZ+L+1-C.middleSeam := by
    change (shiftedPrefix C even P a c).length+1+1=_
    rw [ln]
    have h := even_stop C
    change C.middleSeam+(evenSlice C).rows.length=C.endZ+1 at h
    omega
  have bo : C.middleSeam≤C.endZ := by simp [Site.endZ,atZ]; omega
  have rr : f C.endZ=S := by rw [high _ bo]; omega
  have rr' : f (C.endZ+1)=S+1 := by rw [high _ (by omega)]; omega
  change mapRow f (X (low C.middleSpine) C.middleSeam C.endZ)=_
  rw [Site.middleSpine,low_snoc]
  change ([(f 0),(f 1),f C.parent,f C.middleSeam,f C.endZ,f (C.endZ+1)],3)=_
  have old' : f C.parent=c+C.spine.length+2 := old
  rw [z,one,old',bb,rr,rr']
  rfl

theorem pair_step_one {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ)
    (begin : P.length+1=c) (anchor : even=false → a=C.next.start)
    (ordered : (tall (selectedSpine C even) a c (parityPad even)).Pairwise (·<·))
    (carry : (evenSlice C).Present P) (stable : Stable P) :
    M (current C even P a c)=some (middle C even P a c) := by
  let r := selectedSpine C false
  have wide : C.spine.length+3≤r.length := by simp [r,selectedSpine]
  have carry' := carry.extend (List.prefix_append P (evenRows r a c))
  have stable' := stable_even_suffix stable (evenRows_unsuitable r a c)
  have long := long_even_M_at_ribbon C even P [] r a c begin wide anchor ordered
    (by simpa only [List.append_nil] using carry') (by simpa only [List.append_nil] using stable')
  simp only [List.append_nil] at long
  change M (current C even P a c)=_ at long
  rw [long]
  congr 1
  simp only [evenSlice,List.map_append,List.map_cons,List.map_nil,←List.append_assoc,
    relocated_end C even P a c begin anchor ordered,middle,shiftedPrefix]
  rfl

theorem shifted_stable {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ)
    (begin : P.length+1=c)
    (ordered : (tall (selectedSpine C even) a c (parityPad even)).Pairwise (·<·))
    (stable : Stable P) : Stable (shiftedPrefix C even P a c) := by
  let Q := currentRows C P a c
  let f := relocate (selectedSpine C even) a c (parityPad even)
  have size := current_count C P a c
  have E : C.spine.length+3≤(selectedSpine C false).length := by simp [selectedSpine]
  obtain ⟨f1,f2⟩ := selected_images C even a c ordered
  have e1 : f C.parent=c+C.spine.length+2 := f1
  have e2 : f C.start=c+C.spine.length+3 := f2
  have pre : (f C.start)-1<Q.length := by rw [e2]; change _<(currentRows C P a c).length; omega
  have pred : completionPredecessor Q (f C.start)≤f C.parent := by
    rw [e1,e2,show c+C.spine.length+3=c+(C.spine.length+3) by omega]
    have h := even_predecessor P [] (selectedSpine C false) a c (C.spine.length+3)
      begin (by omega) E
    simp only [List.append_nil] at h
    change completionPredecessor (P++evenRows (selectedSpine C false) a c) (c+(C.spine.length+3))≤_
    rw [h]
    omega
  change Stable (Q++(readZ C.middleSpine C.start C.middleSeam k).map (mapRow f))
  apply stable_append_local (stable_even_suffix stable (evenRows_unsuitable _ _ _))
  intro r hr hs
  have inc : r∈(evenSlice C).rows.map (mapRow f) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact List.mem_map.mpr ⟨x,List.mem_append_left _ hx,rfl⟩
  exact evenSlice_local_over C Q _ f pre pred _ inc hs

theorem current_contains_short {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ) :
    P++evenRows (C.spine++[C.parent]) a c <+: shiftedPrefix C even P a c := by
  have expand : selectedSpine C false=((C.spine++[C.parent])++[C.start])++[C.middleSeam] := by
    simp [selectedSpine,List.append_assoc]
  have extend1 (w : List ℕ) (z : ℕ) :
      evenRows w a c<+:evenRows (w++[z]) a c := by
    rw [evenRows_extend]
    exact List.prefix_append ..
  have ext : evenRows (C.spine++[C.parent]) a c<+:evenRows (selectedSpine C false) a c := by
    rw [expand]
    exact (extend1 _ _).trans (extend1 _ _)
  obtain ⟨T,hT⟩ := ext
  refine ⟨T++(readZ C.middleSpine C.start C.middleSeam k).map
    (mapRow (relocate (selectedSpine C even) a c (parityPad even))),?_⟩
  simp [shiftedPrefix,currentRows,←hT,List.append_assoc]

theorem pair_step_two {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ)
    (begin : P.length+1=c) (alo : 2<a) (ac : a<c)
    (ordered : (tall (selectedSpine C even) a c (parityPad even)).Pairwise (·<·))
    (stable : Stable P) :
    M (middle C even P a c)=some (afterPair C even P a c) := by
  let W := C.spine++[C.parent]
  let Q := shiftedPrefix C even P a c
  let l := (currentRows C P a c).length+1
  let s := secondAddress C even P a c
  have older : ∀ x∈W,x<a := by
    have h := List.pairwise_append.mp (show
      ((head (selectedSpine C even)++[a])++List.range' c
        (step (selectedSpine C even)-parityPad even)).Pairwise (·<·) from ordered)
    have h' := (List.pairwise_append.mp h.1).2.2
    intro x hx
    apply h' _ _ a (by simp)
    simp only [head,selectedSpine,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    simp only [W,List.mem_append,List.mem_singleton] at hx
    tauto
  have st := shifted_stable C even P a c begin ordered stable
  obtain ⟨D,eq⟩ := current_contains_short C even P a c
  have wlen : W.length+1=C.spine.length+2 := by simp [W]
  have E := cleanup_middle_M P D W a c l s begin alo ac older (eq.symm ▸ st)
  dsimp only at E
  rw [eq,wlen] at E
  exact E

theorem pair_replay {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (a c : ℕ)
    (begin : P.length+1=c) (alo : 2<a) (ac : a<c)
    (anchor : even=false → a=C.next.start)
    (ordered : (tall (selectedSpine C even) a c (parityPad even)).Pairwise (·<·))
    (carry : (evenSlice C).Present P) (stable : Stable P) :
    Replay 2 (current C even P a c) (afterPair C even P a c) := by
  have e1 := pair_step_one C even P a c begin anchor ordered carry stable
  have e2 := pair_step_two C even P a c begin alo ac ordered stable
  have defined (A B : Pat) (h : M A=some B) : copied A≠none := by
    intro err
    rw [M,err] at h
    cases h
  have n₁ : (current C even P a c).length≠2 := by
    simp only [current,List.length_append,List.length_singleton,current_count]
    omega
  have n₂ : (middle C even P a c).length≠2 := by
    simp only [middle,List.length_append,List.length_singleton,second_length,current_count]
    omega
  have k₁ : case (current C even P a c)=.M := by
    rw [case,if_neg n₁,if_neg (defined _ _ e1),kind,if_neg n₁,current,List.getLast?_append,List.getLast?_singleton]
    have h : 6<(tall (selectedSpine C even) a c (parityPad even)).length := by
      rw [tall_length]
      cases even <;> (simp [selectedSpine,step,parityPad]; omega)
    simp [tallRequest,show (tall (selectedSpine C even) a c (parityPad even)).length≠6 by omega,
      show (tall (selectedSpine C even) a c (parityPad even)).length≠5 by omega]
  have k₂ : case (middle C even P a c)=.M := by
    rw [case,if_neg n₂,if_neg (defined _ _ e2),kind,if_neg n₂,middle,List.getLast?_append,List.getLast?_singleton]
    simp [transferRequest,show a≠0 by omega]
  exact .transient k₁ e1 (.transient k₂ e2 (.done _))

end LogicUnity.CrossRepo.WideCleanupPair

#print axioms LogicUnity.CrossRepo.WideCleanupPair.pair_replay
