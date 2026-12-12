import LogicUnity.CrossRepo.WideNativeEchoComplete

/-! The echo's actual M performs its one certified
completion and returns the precise next prefix. -/
namespace LogicUnity.CrossRepo.WideNativeEchoReplay

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeTransferComplete WideNativeTransferReplay
open LogicUnity.CrossRepo.WideNativeEchoSource WideNativeEchoCopy WideNativeEchoComplete
open LogicUnity.CrossRepo.WideNativeTransfer WideCompletionWord WideXDrain
open LogicUnity.CrossRepo.WideWarmExit WideNormalizationTrace

def echoOut {u v : ℕ} (F : XFrame u v 0) (n : ℕ) : Pat :=
  ((corrected F n).dropLast++echoFront u v F.owner n++echoPromoted u v F.owner n)++
    (echoed u v F.owner n).map (mapRow (bump (echoHi F.owner n+2)))

theorem echoed_even (u v a n : ℕ) :
    ∀ r∈echoed u v a n,suitable r.1=false := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ((bumped u v a n).dropLast_prefix.mem hs)
  simpa only [mapRow,suitable,List.length_map] using rest_even u v a n t ht

theorem echo_positions (u v a n : ℕ) :
    newPositions ((echoFront u v a n++[echoOdd u v a n])++echoed u v a n)=[2] := by
  let B := echoFront u v a n++[echoOdd u v a n]
  let D := echoed u v a n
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
    rw [echoed_even _ _ _ _ _ (List.getElem_mem lt)]
    simp
  rw [no]
  simp [B,echoFront,echoOdd,firstRow,WideWarmRibbon.X_head,suitable,List.range_succ]

theorem corrected_length {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) :
    (corrected F n).length=echoHi F.owner n := by
  have q := F_head_location F form
  rw [List.length_dropLast] at q
  change (F.prefixRows.dropLast++promotedTransfer u v F.owner n++bumped u v F.owner n).length=_
  simp [promotedTransfer,bumped_len,echoHi]
  omega

theorem echo_chain {u v : ℕ} (F : XFrame u v 0) {n : ℕ} (form : F.window=bodyAt u v F.owner n)
    (positive : 0<n) (extra : Pat) :
    chainXs ((corrected F n).dropLast++extra) (v+1) (echoLo F.owner n) (echoLo F.owner n)=
      [echoLo F.owner n,F.owner+1,v+1] := by
  let Q := (corrected F n).dropLast++extra
  have a : completionPredecessor Q (echoLo F.owner n)=F.owner+1 := echo_low_pred F form positive extra
  have b : completionPredecessor Q (F.owner+1)=v+1 := by
    unfold Q
    rw [corrected_drop F positive,List.append_assoc,List.append_assoc]
    exact copied_pred F form _
  have va : v+1<F.owner+1 := by have := F.owner_lo; omega
  have low : v+1<echoLo F.owner n := by have := F.owner_lo; unfold echoLo; omega
  have H : echoLo F.owner n-1+1=echoLo F.owner n := by unfold echoLo; omega
  have f : (echoLo F.owner n-2)+1=echoLo F.owner n-1 := by unfold echoLo; omega
  have next := chainXs_follow_gap Q (fuel:=echoLo F.owner n-2) va b
  rw [f,chainXs_stop Q (lo:=v+1) (x:=v+1) (Nat.lt_irrefl _)] at next
  have first := chainXs_follow_gap Q (fuel:=echoLo F.owner n-1) low a
  rw [H,next] at first
  exact first

theorem echo_fullcomp {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) :
    fullcomp ((corrected F n).dropLast++echoImage F n) (echoHi F.owner n+2)=echoOut F n := by
  let Q := (corrected F n).dropLast++echoFront u v F.owner n
  let R := echoOdd u v F.owner n
  let D := echoed u v F.owner n
  let A := (Q++[R])++D
  let i := echoHi F.owner n+2
  have shape : (corrected F n).dropLast++echoImage F n=A := by
    rw [echo_image_split F positive]
    simp only [A,Q,R,D,List.append_assoc]
  have place : Q.length+1=i := by
    have length := corrected_length F form
    have high : 0<echoHi F.owner n := by unfold echoHi; omega
    change ((corrected F n).dropLast++echoFront u v F.owner n).length+1=_
    simp only [List.length_append,List.length_dropLast,length,echoFront,List.length_cons,List.length_nil]
    dsimp [i]
    omega
  have get : A[i-1]?=some R := by
    rw [show i-1=Q.length by omega]
    simp [A,List.append_assoc]
  have chain : chainXs A (v+1) (echoLo F.owner n) (echoLo F.owner n)=
      [echoLo F.owner n,F.owner+1,v+1] := by
    simpa [A,Q,List.append_assoc] using
      echo_chain F form positive (echoFront u v F.owner n++[R]++D)
  rw [shape,fullcomp,get]
  change comp A i ((chainXs A (v+1) (echoLo F.owner n) (echoLo F.owner n)).drop 1).dropLast=_
  rw [chain]
  change comp A i [F.owner+1]=_
  simp only [comp,get,List.insertionSort]
  have take : A.take (i-1)=Q := by
    rw [←place,Nat.add_sub_cancel]
    simp [A,List.append_assoc]
  have drop : A.drop i=D := by
    rw [←place]
    simpa only [A,List.length_append,List.length_singleton] using
      (List.drop_left : ((Q++[R])++D).drop (Q++[R]).length=D)
  rw [take,drop]
  simp [echoOut,echoPromoted,echoOdd,Q,R,D,i,List.range',mapRow,bump,List.append_assoc,Nat.add_assoc]

theorem echo_M {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) :
    M (corrected F n)=some (echoOut F n) := by
  have pos : newPositions (echoImage F n)=[2] := by
    rw [echo_image_split F positive]
    exact echo_positions u v F.owner n
  have slot : (corrected F n).dropLast.length+2+1=echoHi F.owner n+2 := by
    rw [List.length_dropLast,corrected_length F form]
    have h : 0<echoHi F.owner n := by unfold echoHi; omega
    omega
  unfold M
  rw [echo_copied F form positive,Option.map_some,replay_complete_suffix_agrees _ _ (corrected_stable F form positive),
    replayCompleteSuffix,pos,List.foldl_cons,List.foldl_nil,slot,echo_fullcomp F form positive]

end LogicUnity.CrossRepo.WideNativeEchoReplay

#print axioms LogicUnity.CrossRepo.WideNativeEchoReplay.echo_M
