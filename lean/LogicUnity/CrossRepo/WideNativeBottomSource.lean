import LogicUnity.CrossRepo.WideNativeAlternating

/-! At the bottom of the native echo sweep, both parities
reread the same archived interval. It has a zero-extra-spine
warm body and one final even hook. -/
namespace LogicUnity.CrossRepo.WideNativeBottomSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeTransferComplete WideNativeTransferReplay
open LogicUnity.CrossRepo.WideNativeEchoSource WideNativeAlternating WideXDrain
open LogicUnity.CrossRepo.WideCompletionWord WideWarmRibbon WideWarmRun WideWarmExit
open LogicUnity.CrossRepo.WideHeadCompletion
open LogicUnity.CrossRepo.WideHeadEven (tape_head_entries ribbon_head_entries tape_head_unsuitable tape_head_length)
open LogicUnity.CrossRepo.WideHeadOdd (pair_entries pair_unsuitable)
open LogicUnity.CrossRepo.WideAlternatingSeam (Y Z)

def bareWarm (u v q a k : ℕ) : Pat :=
  [X_head u v (v+1) q a]++ribbonHead [u,v,v+1] [] q (a+1)++
  tape_head u v q a (a+1) (a+3) k++pair_head u v q a (a+1) (a+3+3*k)

theorem bareWarm_length (u v q a k : ℕ) : (bareWarm u v q a k).length=3*k+5 := by
  simp [bareWarm,ribbonHead_length,tape_head_length,pair_head]
  omega

theorem bareWarm_entries (u v q a k : ℕ) :
    ∀ r∈bareWarm u v q a k, ∀ x∈r.1,
      x=u ∨ x=v ∨ x=v+1 ∨ x=q ∨ (a≤x ∧ x≤a+3*k+5) := by
  intro r hr x hx
  simp only [bareWarm,List.mem_append,List.mem_singleton] at hr
  rcases hr with ((rfl|rib)|tape)|pair
  · simp only [X_head,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · rcases ribbon_head_entries _ _ _ _ r rib x hx with h|h|h|⟨lo,hi⟩
    · simp at h; omega
    · simp at h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · simp at hi; omega
  · rcases tape_head_entries u v q a (a+1) (a+3) k r tape x hx with h|h|h|h|h|⟨lo,hi⟩
    all_goals omega
  · rcases pair_entries u v q a (a+1) (a+3+3*k) r pair x hx with h|h|h|h|h|⟨lo,hi⟩
    all_goals omega

theorem bareWarm_only_odd (u v q a k : ℕ) :
    ∀ r∈bareWarm u v q a k,suitable r.1=true → r=oddHead [u,v,v+1] [] q (a+1) := by
  intro r hr fit
  simp only [bareWarm,List.mem_append,List.mem_singleton] at hr
  rcases hr with ((rfl|rib)|tape)|pair
  · simp [X_head,suitable] at fit
  · rcases List.mem_append.mp rib with even|odd
    · rw [evens_unsuitable _ _ _ _ rfl _ even] at fit
      cases fit
    · exact List.mem_singleton.mp odd
  · rw [tape_head_unsuitable _ _ _ _ _ _ _ _ tape] at fit
    cases fit
  · rw [pair_unsuitable _ _ _ _ _ _ _ pair] at fit
    cases fit

theorem source_bareWarm {u v : ℕ} (F : XFrame u v 0) (k : ℕ) :
    echoSource F (k+1)=bareWarm u v (F.owner+1) (echoLo F.owner (k+1)) k := by
  let a := F.owner
  let n := k+1
  let H := echoLo a n
  have e : a+3+3*n=H+1 := by unfold H echoLo; omega
  have d : a+5+3*n=H+3 := by unfold H echoLo; omega
  have x : nativeAt u v a (5+3*n)=H := by
    simp [nativeAt,H,echoLo,show 5+3*n≠0 by omega,show 5+3*n≠1 by omega,show 5+3*n≠2 by omega]; omega
  have y : nativeAt u v a (5+3*n+1)=H+1 := by
    simp [nativeAt,H,echoLo,show 5+3*n+1≠0 by omega,show 5+3*n+1≠1 by omega,
      show 5+3*n+1≠2 by omega]; omega
  have root : mapRow (nativeAt u v a) (nodeRow 4 (5+3*n))=X_head u v (v+1) (a+1) H := by
    simp only [mapRow,nodeRow,X_head,List.map_cons,List.map_nil,show (4:ℕ)≠0 by decide,if_false,x,y]
    simp [nativeAt]
  have pro : promotedTransfer u v a n=ribbonHead [u,v,v+1] [] (a+1) (H+1) := by
    have e1 : a+4+3*n=H+1+1 := by unfold H echoLo; omega
    have e2 : a+5+3*n=H+1+2 := by unfold H echoLo; omega
    simp [promotedTransfer,ribbonHead,evens,evenHead,oddHead,e,e1,e2,List.range_succ,List.range']
  change [mapRow (nativeAt u v a) (nodeRow 4 (5+3*n))]++promotedTransfer u v a n++
      (bumped u v a n).dropLast=_
  rw [root,pro,bumped_tape F.head_order F.owner_lo,e,d,tape_head,word_head]
  rw [List.dropLast_append_of_ne_nil (by simp : [_,_,_]≠[])]
  simp only [bareWarm,pair_head,List.append_assoc]
  rfl

def source {u v : ℕ} (F : XFrame u v 0) (k : ℕ) : Slice :=
  ⟨echoLo F.owner (k+1),bareWarm u v (F.owner+1) (echoLo F.owner (k+1)) k++
    [firstRow u v (echoLo F.owner (k+1)) (echoHi F.owner (k+1))]⟩

theorem source_stop {u v : ℕ} (F : XFrame u v 0) (k : ℕ) :
    (source F k).stop=echoHi F.owner (k+1)+1 := by
  simp [source,Slice.stop,bareWarm_length,echoLo,echoHi]
  omega

theorem source_present {u v : ℕ} (F : XFrame u v 0) {k : ℕ}
    (form : F.window=bodyAt u v F.owner (k+1)) :
    (source F k).Present (preRows F (k+1)) := by
  let P := F.older++front u v F.owner (k+1)
  have H : P.length+1=echoLo F.owner (k+1) := by
    have len := F.owner_at
    simp [P,front,repeatWord_length,echoLo]
    omega
  refine ⟨P,[],H,?_⟩
  unfold preRows
  rw [echo_shape F form (show 0<k+1 by omega),List.dropLast_concat,source_bareWarm]
  simp [source,P,List.append_assoc]

theorem source_entries {u v : ℕ} (F : XFrame u v 0) (k : ℕ) :
    ∀ r∈(source F k).rows,∀ x∈r.1,
      x≤(source F k).stop ∧
        (x<F.owner+1 ∨ x=F.owner+1 ∨ (echoLo F.owner (k+1)≤x)) ∧
        (x<echoLo F.owner (k+1) → x=u ∨ x=v ∨ x=v+1 ∨ x=F.owner+1) := by
  intro r hr x hx
  rw [source_stop]
  simp only [source,List.mem_append,List.mem_singleton] at hr
  rcases hr with old|rfl
  · rcases bareWarm_entries _ _ _ _ _ r old x hx with h|h|h|h|⟨lo,hi⟩
    all_goals have := F.head_order; have := F.owner_lo; unfold echoLo echoHi at *; omega
  · simp only [firstRow,X_head,List.mem_cons,List.not_mem_nil,or_false] at hx
    have := F.head_order
    have := F.owner_lo
    unfold echoLo echoHi at *
    omega

end LogicUnity.CrossRepo.WideNativeBottomSource

#print axioms LogicUnity.CrossRepo.WideNativeBottomSource.source_present
#print axioms LogicUnity.CrossRepo.WideNativeBottomSource.source_entries
