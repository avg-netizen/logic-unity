import LogicUnity.Lanes.AstraA6.RawReplayFastPath

/-! An array implementation of the certified raw-replay path.
No whole-prefix list conversion is needed for a singleton move
without completion; only a nonempty completion allocates a list. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

abbrev RawArray := Array (Row × ℕ)

private theorem getD_array_agrees (P : RawArray) (i : ℕ) :
    P.getD i ([],0)=P.toList.getD i ([],0) := by
  rw [List.getD_eq_getElem?_getD,Array.getElem?_toList]
  unfold Array.getD
  split <;> simp [*]

private def replayWindow (P : RawArray) (t : Row × ℕ) (a b : ℕ) : RawArray :=
  if b≤P.size then P.extract a b else
  if a≤P.size then (P.extract a).push t else #[]

private theorem replay_window_agrees (P : RawArray) (t : Row × ℕ) (a b : ℕ) :
    (replayWindow P t a b).toList=(P.toList++[t]).extract a b := by
  rw [←Array.toList_push,←Array.toList_extract,Array.extract_push]
  rfl

private def copiedArraySuffix (P : RawArray) (t : Row × ℕ) : Option RawArray :=
  if P.size+1=2 then none else
  if t.1.length<t.2+2 ∨ fromEnd t.1 (t.2+2)<1 then none else
    let lo := fromEnd t.1 (t.2+2)
    let hi := fromEnd t.1 (t.2+1)
    (replayWindow P t (lo-1) ((lo-1)+(hi-lo))).mapM
      (fun r=>(ap r.1 t.1 t.2).map (fun s=>(s,r.2)))

private theorem mapM_eq_optMap {α β : Type} (f : α→Option β) (xs : List α) :
    List.mapM f xs=optMap f xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,optMap]
    cases h : f x <;> simp [h,ih]
    cases optMap f xs <;> rfl

private theorem copied_array_suffix_agrees (P : RawArray) (t : Row × ℕ) :
    (copiedArraySuffix P t).map Array.toList=replayCopiedSuffix P.toList t := by
  unfold copiedArraySuffix replayCopiedSuffix
  simp only [Array.length_toList]
  split
  · rfl
  · split
    · rfl
    · let lo := fromEnd t.1 (t.2+2)
      let hi := fromEnd t.1 (t.2+1)
      let src := replayWindow P t (lo-1) ((lo-1)+(hi-lo))
      let f : Row × ℕ → Option (Row × ℕ) :=
        fun r=>(ap r.1 t.1 t.2).map (fun s=>(s,r.2))
      have H := Array.toList_mapM (m:=Option) (f:=f) (xs:=src)
      change (Array.mapM f src).map Array.toList=List.mapM f src.toList at H
      change (Array.mapM f src).map Array.toList=optMap f _
      rw [H,mapM_eq_optMap]
      simp [src,replay_window_agrees,List.extract,lo,hi]

def chainXsArray (P : RawArray) (lo : ℕ) : ℕ→ℕ→List ℕ
  | 0,x=>[x]
  | fuel+1,x=>
    if lo<x then x::chainXsArray P lo fuel (fromEnd (P.getD (x-1) ([],0)).1 3) else [x]

theorem chainXs_array_agrees (P : RawArray) (lo fuel x : ℕ) :
    chainXsArray P lo fuel x=chainXs P.toList lo fuel x := by
  induction fuel generalizing x with
  | zero=>rfl
  | succ n ih=>simp only [chainXsArray,chainXs,getD_array_agrees,ih]

def fullcompArray (P : RawArray) (i : ℕ) : RawArray :=
  match P[i]? with
  | none=>P
  | some (s,l)=>
    let entries := ((chainXsArray P (s.getD (l-1) 0) (s.getD l 0) (s.getD l 0)).drop 1).dropLast
    if entries.isEmpty then P else (comp P.toList (i+1) entries).toArray

theorem fullcomp_array_agrees (P : RawArray) (i : ℕ) :
    (fullcompArray P i).toList=fullcomp P.toList (i+1) := by
  simp only [fullcompArray,fullcomp,Nat.add_sub_cancel,Array.getElem?_toList,chainXs_array_agrees]
  rcases h : P[i]? with _|⟨s,l⟩
  · rfl
  · simp only
    split
    · rename_i hE
      have eq := List.isEmpty_iff.mp hE
      simp only [eq,comp,List.insertionSort_nil,List.length_nil,if_true]
    · rfl

def completeSuffixArray (P B : RawArray) : RawArray :=
  ((List.range B.size).reverse.filter (fun k=>suitable (B.getD k ([],0)).1)).foldl
    (fun q k=>fullcompArray q (P.size+k)) (P++B)

theorem complete_suffix_array_agrees (P B : RawArray) :
    (completeSuffixArray P B).toList=replayCompleteSuffix P.toList B.toList := by
  have H (l : List ℕ) (q : RawArray) :
      (l.foldl (fun q k=>fullcompArray q (P.size+k)) q).toList =
        l.foldl (fun q k=>fullcomp q (P.size+k+1)) q.toList := by
    induction l generalizing q with
    | nil=>rfl
    | cons k ks ih =>
      simp only [List.foldl_cons,ih,fullcomp_array_agrees]
  unfold completeSuffixArray replayCompleteSuffix newPositions
  simpa only [Array.length_toList,getD_array_agrees,Array.toList_append] using H _ (P++B)

def replayStableMoveArray (P : RawArray) (t : Row × ℕ) : Option RawArray :=
  (copiedArraySuffix P t).map (completeSuffixArray P)

theorem replay_stable_move_array_agrees (P : RawArray) (t : Row × ℕ) (hP : Stable P.toList) :
    (replayStableMoveArray P t).map Array.toList=M (P.toList++[t]) := by
  rw [←replay_stable_move_agrees _ _ hP,replayStableMove,replayStableMoveArray,
    ←copied_array_suffix_agrees]
  cases H : copiedArraySuffix P t with
  | none=>rfl
  | some B=>simp only [Option.map_some,complete_suffix_array_agrees]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.replay_stable_move_array_agrees
