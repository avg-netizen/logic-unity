import LogicUnity.CrossRepo.WideNativeTransfer

/-! The first root copied by the transferred native
caller inserts exactly one completion coordinate.
The other copied rows are all even. -/
namespace LogicUnity.CrossRepo.WideNativeTransferComplete

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeTransfer WideNativeRequest
open LogicUnity.CrossRepo.WideXDrain WideHeadHistory WideCompletionWord WideArchive
open LogicUnity.CrossRepo.WideWarmExit WideCleanupPair WideAlternatingSeam WideNormalizationTrace

def lifted (u v a n : ℕ) : Row×ℕ := ([u,v,a+1,a+3+3*n,a+4+3*n],2)

def promotedTransfer (u v a n : ℕ) : Pat :=
  [([u,v,v+1,a+1,a+3+3*n,a+4+3*n],3),
   ([u,v,v+1,a+1,a+3+3*n,a+4+3*n,a+5+3*n],3)]

def rest (u v a n : ℕ) : Pat :=
  (repeatWord n).map (mapRow (nativeAt u v a)) |>.map (mapRow (relocate v a n))

theorem translated_split {u v a n : ℕ} (uv : u<v) (va : v+1<a) :
    translated u v a n=[lifted u v a n]++rest u v a n := by
  unfold translated source rest lifted
  simp only [List.map_append,List.map_singleton]
  rw [first_mapped_root u v a n uv va]

theorem rest_even (u v a n : ℕ) :
    ∀ r∈rest u v a n,suitable r.1=false := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  simpa [mapRow,suitable] using repeatWord_even n t ht

theorem F_head_location {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) :
    F.prefixRows.dropLast.length+1=F.owner+3+3*n := by
  have len := F.owner_at
  rw [XFrame.prefixRows,form,List.length_dropLast,List.length_append,bodyAt_length]
  omega

theorem copied_pred {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (extra : Pat) :
    completionPredecessor (F.prefixRows.dropLast++extra) (F.owner+1)=v+1 := by
  let a := F.owner
  let r := mapRow (nativeAt u v a) (nodeRow 0 4)
  have part := transfer_source F form
  have rows : source u v a n=[r]++(repeatWord n).map (mapRow (nativeAt u v a)) := by
    simp [source,r]
  obtain ⟨Q,D,idx,shape⟩ := part
  change Q.length+1=a+1 at idx
  change F.prefixRows.dropLast=Q++source u v a n++D at shape
  have read : (⟨a+1,[r]⟩ : Slice).Present (F.prefixRows.dropLast++extra) := by
    refine ⟨Q,(repeatWord n).map (mapRow (nativeAt u v a))++D++extra,idx,?_⟩
    rw [shape,rows]
    simp only [List.append_assoc]
  rw [one_pred read]
  have small : nativeAt u v a 2=v+1 := by simp [nativeAt]
  change fromEnd ([nativeAt u v a 0,nativeAt u v a 1,nativeAt u v a 2,
      nativeAt u v a 4,nativeAt u v a 5] : Row) 3=v+1
  rw [fromEnd]
  change nativeAt u v a 2=v+1
  exact small

theorem head_in_copied {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (extra : Pat) :
    completionPredecessor (F.prefixRows.dropLast++extra) (v+1)=v := by
  have endAt := F_head_location F form
  have prefixKeeps : F.older<+:F.prefixRows.dropLast := by
    rw [XFrame.prefixRows,form,bodyAt_split,←List.append_assoc,List.dropLast_concat]
    exact List.prefix_append ..
  exact head_pred (F.history.extend (prefixKeeps.trans (List.prefix_append ..)))

theorem exact_chain {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (extra : Pat) :
    chainXs (F.prefixRows.dropLast++extra) v (F.owner+1) (F.owner+1)=[F.owner+1,v+1,v] := by
  let Q := F.prefixRows.dropLast++extra
  have lo : v<F.owner+1 := by have := F.owner_lo; omega
  have h₁ := chainXs_follow_gap Q (fuel:=F.owner) lo (copied_pred F form extra)
  have h₂ := chainXs_follow_gap Q (fuel:=F.owner-1) (Nat.lt_succ_self v) (head_in_copied F form extra)
  have own : F.owner-1+1=F.owner := by have := F.owner_lo; omega
  rw [own,chainXs_stop Q (lo:=v) (x:=v) (Nat.lt_irrefl v)] at h₂
  rw [h₂] at h₁
  exact h₁

theorem transfer_fullcomp {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) :
    fullcomp (F.prefixRows.dropLast++translated u v F.owner n) (F.owner+3+3*n) =
      (F.prefixRows.dropLast++promotedTransfer u v F.owner n)++
        (rest u v F.owner n).map (mapRow (bump (F.owner+3+3*n))) := by
  let Q := F.prefixRows.dropLast
  let i := F.owner+3+3*n
  let D := rest u v F.owner n
  let r := lifted u v F.owner n
  let A := (Q++[r])++D
  have shape : (F.prefixRows.dropLast++translated u v F.owner n)=A := by
    rw [translated_split F.head_order F.owner_lo]
    simp [A,Q,r,D,List.append_assoc]
  have place : Q.length+1=i := F_head_location F form
  have get : A[i-1]?=some r := by
    rw [show i-1=Q.length by omega]
    simp [A,List.append_assoc]
  have chain : chainXs A v (F.owner+1) (F.owner+1)=[F.owner+1,v+1,v] := by
    simpa [A,Q,List.append_assoc] using exact_chain F form ([r]++D)
  rw [shape,fullcomp,get]
  change comp A i ((chainXs A v (F.owner+1) (F.owner+1)).drop 1).dropLast=_
  rw [chain]
  change comp A i [v+1]=_
  simp only [comp,get,List.insertionSort]
  have take : A.take (i-1)=Q := by
    rw [←place,Nat.add_sub_cancel]
    simp [A,List.append_assoc]
  have drop : A.drop i=D := by
    rw [←place]
    simpa only [A,List.length_append,List.length_singleton] using
      (List.drop_left : ((Q++[r])++D).drop (Q++[r]).length=D)
  rw [take,drop]
  have a₁ : F.owner+3+3*n+1=F.owner+4+3*n := by omega
  have a₂ : F.owner+4+3*n+1=F.owner+5+3*n := by omega
  simp [promotedTransfer,lifted,r,i,Q,D,List.range',mapRow,bump,List.append_assoc,a₁,a₂]

end LogicUnity.CrossRepo.WideNativeTransferComplete

#print axioms LogicUnity.CrossRepo.WideNativeTransferComplete.exact_chain
#print axioms LogicUnity.CrossRepo.WideNativeTransferComplete.transfer_fullcomp
