import LogicUnity.CrossRepo.WideNativeSecondComplete

/-! The six-entry request has one completion, at the
third newly copied row. Besides the two new promoted
rows, its result is a shifted residual whole-word tape. -/
namespace LogicUnity.CrossRepo.WideNativeSecondReplay

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeEchoSource WideNativeEchoReplay
open LogicUnity.CrossRepo.WideNativeTransferReplay WideNativeEchoComplete
open LogicUnity.CrossRepo.WideNativeSecondSource WideNativeSecondCopy WideNativeSecondComplete
open LogicUnity.CrossRepo.WideCompletionWord WideXDrain WideWarmExit WideNormalizationTrace

def secondOut {u v : ℕ} (F : XFrame u v 0) (n : ℕ) : Pat :=
  ((echoOut F n).dropLast++secondFront u v F.owner n++secondPromoted u v F.owner n)++
    (secondRest u v F.owner n).map (mapRow (bump (T0 F.owner n+2)))

theorem echo_length {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) :
    (echoOut F n).length=T0 F.owner n := by
  have t := corrected_length F form
  change ((corrected F n).dropLast++echoFront u v F.owner n++echoPromoted u v F.owner n++
    (echoed u v F.owner n).map (mapRow (bump (echoHi F.owner n+2)))).length=_
  simp [echoFront,echoPromoted,echoed_len,T0,secondHi,t]
  have h : 0<echoHi F.owner n := by unfold echoHi; omega
  omega

theorem second_rest_even (u v a n : ℕ) :
    ∀ r∈secondRest u v a n,suitable r.1=false := by
  intro r hr
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp hr
  have left : (echoShift u v a n).dropLast.dropLast<+:echoShift u v a n :=
    ((echoShift u v a n).dropLast.dropLast_prefix).trans (echoShift u v a n).dropLast_prefix
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp (left.mem mem)
  simpa [mapRow,suitable] using echoed_even u v a n x h

theorem second_positions (u v a n : ℕ) :
    newPositions ((secondFront u v a n++[secondOdd u v a n])++secondRest u v a n)=[2] := by
  let B := secondFront u v a n++[secondOdd u v a n]
  let D := secondRest u v a n
  change newPositions (B++D)=[2]
  unfold newPositions
  rw [List.length_append,List.range_add,List.reverse_append,List.filter_append,
    ←List.map_reverse,List.filter_map]
  have no : ((List.range D.length).reverse.filter
      ((fun k => suitable ((B++D).getD k ([],0)).1) ∘ (fun x => B.length+x))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    have lt : k<D.length := List.mem_range.mp (List.mem_reverse.mp hk)
    simp only [Function.comp_apply,List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ lt]
    rw [second_rest_even _ _ _ _ _ (List.getElem_mem lt)]
    simp
  rw [no]
  simp [B,secondFront,secondOdd,firstRow,WideWarmRibbon.X_head,suitable,List.range_succ]

theorem second_fullcomp {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) :
    fullcomp ((echoOut F n).dropLast++secondImage F n) (T0 F.owner n+2)=secondOut F n := by
  let Q := (echoOut F n).dropLast++secondFront u v F.owner n
  let R := secondOdd u v F.owner n
  let D := secondRest u v F.owner n
  let A := (Q++[R])++D
  let i := T0 F.owner n+2
  have shape : (echoOut F n).dropLast++secondImage F n=A := by
    rw [second_image_split F]
    simp only [A,Q,R,D,List.append_assoc]
  have place : Q.length+1=i := by
    have length := echo_length F form positive
    have high : 0<T0 F.owner n := by unfold T0 secondHi echoHi; omega
    change ((echoOut F n).dropLast++secondFront u v F.owner n).length+1=_
    simp only [List.length_append,List.length_dropLast,length,secondFront,List.length_cons,List.length_nil]
    dsimp [i]
    omega
  have get : A[i-1]?=some R := by
    rw [show i-1=Q.length by omega]
    simp [A,List.append_assoc]
  have chain : chainXs A (F.owner+1) (echoHi F.owner n+1) (echoHi F.owner n+1)=
      [echoHi F.owner n+1,echoLo F.owner n,F.owner+1] := by
    simpa [A,Q,List.append_assoc] using
      second_chain F form positive (secondFront u v F.owner n++[R]++D)
  rw [shape,fullcomp,get]
  change comp A i ((chainXs A (F.owner+1) (echoHi F.owner n+1) (echoHi F.owner n+1)).drop 1).dropLast=_
  rw [chain]
  change comp A i [echoLo F.owner n]=_
  simp only [comp,get,List.insertionSort]
  have take : A.take (i-1)=Q := by
    rw [←place,Nat.add_sub_cancel]
    simp [A,List.append_assoc]
  have drop : A.drop i=D := by
    rw [←place]
    simpa only [A,List.length_append,List.length_singleton] using
      (List.drop_left : ((Q++[R])++D).drop (Q++[R]).length = D)
  rw [take,drop]
  simp [secondOut,secondPromoted,secondOdd,Q,R,D,i,List.range',mapRow,bump,List.append_assoc,Nat.add_assoc]

theorem second_M {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) :
    M (echoOut F n)=some (secondOut F n) := by
  have pos : newPositions (secondImage F n)=[2] := by
    rw [second_image_split F]
    exact second_positions u v F.owner n
  have slot : (echoOut F n).dropLast.length+2+1=T0 F.owner n+2 := by
    rw [List.length_dropLast,echo_length F form positive]
    have h : 0<T0 F.owner n := by unfold T0 secondHi echoHi; omega
    omega
  unfold M
  rw [second_copied F form positive,Option.map_some,replay_complete_suffix_agrees _ _ (echoOut_stable F form positive),
    replayCompleteSuffix,pos,List.foldl_cons,List.foldl_nil,slot,second_fullcomp F form positive]

end LogicUnity.CrossRepo.WideNativeSecondReplay

#print axioms LogicUnity.CrossRepo.WideNativeSecondReplay.second_M
