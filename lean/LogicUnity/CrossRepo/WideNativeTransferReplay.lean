import LogicUnity.CrossRepo.WideNativeTransferComplete

/-! The exact native transfer is one M whose only
nonempty completion is the lifted second root. -/
namespace LogicUnity.CrossRepo.WideNativeTransferReplay

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeTransfer WideNativeTransferComplete
open LogicUnity.CrossRepo.WideXDrain WideCompletionWord WideHeadHistory WideNativeRequest
open LogicUnity.CrossRepo.WideCleanupPair WideWarmExit WideNormalizationTrace

theorem cut_stable {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) : Stable F.prefixRows.dropLast := by
  let B := ([nodeRow 0 3,nodeRow 0 4]++repeatWord n++[nodeRow 4 (5+3*n)]).map
    (mapRow (nativeAt u v F.owner))
  have eq : F.prefixRows.dropLast=F.older++B := by
    rw [XFrame.prefixRows,form,bodyAt_split,←List.append_assoc,List.dropLast_concat]
    simp [B,front,List.map_append,List.append_assoc]
  rw [eq]
  apply stable_append_local F.stableOlder
  intro r mem suit
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  have fits : suitable s.1=true := by simpa [mapRow,suitable] using suit
  have predecessor : completionPredecessor (F.older++B) (v+1)=v :=
    head_pred (F.history.extend (List.prefix_append ..))
  have actual (j : ℕ) (low : 3 ≤ j) :
      Local (F.older++B) (mapRow (nativeAt u v F.owner) (nodeRow 0 j)) := by
    have tiny : nativeAt u v F.owner 1=v ∧ nativeAt u v F.owner 2=v+1 := by simp [nativeAt]
    change nativeAt u v F.owner 2≤nativeAt u v F.owner 1 ∨
      (nativeAt u v F.owner 2-1<(F.older++B).length ∧
        completionPredecessor (F.older++B) (nativeAt u v F.owner 2)≤nativeAt u v F.owner 1)
    rw [tiny.1,tiny.2,predecessor]
    have h := F.owner_at
    have large := F.owner_lo
    exact Or.inr ⟨by simp only [List.length_append]; omega,le_rfl⟩
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with ((rfl|rfl)|old)|rfl
  · exact actual 3 (by decide)
  · exact actual 4 (by decide)
  · rw [repeatWord_even _ s old] at fits
    contradiction
  · simp [nodeRow,suitable] at fits

theorem newPositions_one {r : Row×ℕ} {D : Pat} (suit : suitable r.1=true)
    (even : ∀ t∈D,suitable t.1=false) : newPositions ([r]++D)=[0] := by
  unfold newPositions
  rw [List.length_append,List.range_add,List.reverse_append,List.filter_append,
    ←List.map_reverse,List.filter_map]
  have empty : ((List.range D.length).reverse.filter
      ((fun k => suitable (([r]++D).getD k ([],0)).1) ∘
        (fun x => [r].length+x))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    have lt : k<D.length := List.mem_range.mp (List.mem_reverse.mp hk)
    simp only [Function.comp_apply,List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ lt]
    rw [even _ (List.getElem_mem lt)]
    simp
  rw [empty]
  simp [suit]

def corrected {u v : ℕ} (F : XFrame u v 0) (n : ℕ) : Pat :=
  (F.prefixRows.dropLast++promotedTransfer u v F.owner n)++
    (rest u v F.owner n).map (mapRow (bump (F.owner+3+3*n)))

theorem native_transfer_M {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) :
    M F.prefixRows=some (corrected F n) := by
  let Q := F.prefixRows.dropLast
  let B := translated u v F.owner n
  let R := rest u v F.owner n
  let r := lifted u v F.owner n
  have cp := native_transfer_copy F form
  have stable := cut_stable F form
  have positions : newPositions B=[0] := by
    unfold B
    rw [translated_split F.head_order F.owner_lo]
    exact newPositions_one (by simp [lifted,suitable]) (rest_even u v F.owner n)
  unfold M
  rw [cp,Option.map_some,replay_complete_suffix_agrees _ _ stable]
  change some (replayCompleteSuffix Q B)=_
  rw [replayCompleteSuffix,positions,List.foldl_cons,List.foldl_nil,Nat.add_zero,F_head_location F form]
  exact congrArg some (transfer_fullcomp F form)

theorem transfer_replay {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) : Replay 1 F.prefixRows (corrected F n) := by
  have shaped : F.prefixRows=F.prefixRows.dropLast++[transfer v F.owner n] := by
    rw [XFrame.prefixRows,form,bodyAt_split,←List.append_assoc,List.dropLast_concat]
  have large : F.prefixRows.dropLast.length≠1 := by
    have h := F_head_location F form
    have := F.owner_lo
    omega
  have cp := native_transfer_copy F form
  have e : copied (F.prefixRows.dropLast++[transfer v F.owner n])=
      some (F.prefixRows.dropLast++translated u v F.owner n) := by
    exact Eq.mp (congrArg (fun P=>copied P=some (F.prefixRows.dropLast++translated u v F.owner n)) shaped) cp
  have c := case_of_copy large e (by simp [transfer]) (by simp [transfer])
  have casesM : case F.prefixRows=.M := (congrArg case shaped).trans c
  exact .transient casesM (native_transfer_M F form) (.done _)

end LogicUnity.CrossRepo.WideNativeTransferReplay

#print axioms LogicUnity.CrossRepo.WideNativeTransferReplay.transfer_replay
