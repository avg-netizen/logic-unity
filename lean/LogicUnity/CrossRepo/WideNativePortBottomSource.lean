import LogicUnity.CrossRepo.WideNativeMovedRun

/-! The bottom read remains positional when the old third
port is separated. The new head itself returns to adjacent
addresses, but its retained old request remembers the gap. -/
namespace LogicUnity.CrossRepo.WideNativePortBottomSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideNativeThirdTransfer (Frame)
open LogicUnity.CrossRepo.WideNativeThirdComplete (out paired)
open LogicUnity.CrossRepo.WideNativeMovedEchoSource (src tailRoot start start_at out_shape)
open LogicUnity.CrossRepo.WideNativeMovedRun (preRows)
open LogicUnity.CrossRepo.WideNativeEchoSource (echoLo echoHi)
open LogicUnity.CrossRepo.WideNativeAlternating (bumped_tape)
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion
open LogicUnity.CrossRepo.WideHeadEven (tape_head_entries ribbon_head_entries tape_head_unsuitable tape_head_length)
open LogicUnity.CrossRepo.WideHeadOdd (pair_entries pair_unsuitable)

def bareWarm3 (u v q₀ q a k : ℕ) : Pat :=
  [X_head u v (q₀) q a]++ribbonHead [u,v,q₀] [] q (a+1)++
  tape_head u v q a (a+1) (a+3) k++pair_head u v q a (a+1) (a+3+3*k)

theorem bareWarm3_length (u v q₀ q a k : ℕ) : (bareWarm3 u v q₀ q a k).length=3*k+5 := by
  simp [bareWarm3,ribbonHead_length,tape_head_length,pair_head]
  omega

theorem bareWarm3_entries (u v q₀ q a k : ℕ) :
    ∀ r∈bareWarm3 u v q₀ q a k, ∀ x∈r.1,
      x=u ∨ x=v ∨ x=q₀ ∨ x=q ∨ (a≤x ∧ x≤a+3*k+5) := by
  intro r hr x hx
  simp only [bareWarm3,List.mem_append,List.mem_singleton] at hr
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

theorem bareWarm3_only_odd (u v q₀ q a k : ℕ) :
    ∀ r∈bareWarm3 u v q₀ q a k,suitable r.1=true → r=oddHead [u,v,q₀] [] q (a+1) := by
  intro r hr fit
  simp only [bareWarm3,List.mem_append,List.mem_singleton] at hr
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

theorem source_bareWarm3 (F : Frame) (k : ℕ) :
    src F (k+1)=bareWarm3 F.u F.v F.w (F.owner+1) (echoLo F.owner (k+1)) k := by
  let a := F.owner
  let n := k+1
  let H := echoLo a n
  have va : F.v+1<F.owner := by have := F.vw; have := F.wa; omega
  have e : a+3+3*n=H+1 := by unfold H echoLo; omega
  have d : a+5+3*n=H+3 := by unfold H echoLo; omega
  have root : tailRoot F n=X_head F.u F.v F.w (a+1) H := rfl
  have pro : WideNativeThirdComplete.paired F n=ribbonHead [F.u,F.v,F.w] [] (a+1) (H+1) := by
    have e1 : a+4+3*n=H+1+1 := by unfold H echoLo; omega
    have e2 : a+5+3*n=H+1+2 := by unfold H echoLo; omega
    change WideNativeThirdComplete.paired F n=_
    simp only [WideNativeThirdComplete.paired,←show a=F.owner from rfl]
    simp [ribbonHead,evens,evenHead,oddHead,e,e1,e2,List.range_succ,List.range']
  change [tailRoot F n]++WideNativeThirdComplete.paired F n++
    (WideNativeEchoSource.bumped F.u F.v a n).dropLast=_
  rw [root,pro,bumped_tape F.uv va,e,d,tape_head,word_head]
  rw [List.dropLast_append_of_ne_nil (by simp : [_,_,_]≠[])]
  simp only [bareWarm3,pair_head,List.append_assoc]
  rfl

def firstRow3 (u v q p c : ℕ) : Row×ℕ := ([u,v,q,p,c,c+1],3)

def source (F : Frame) (k : ℕ) : Slice :=
  ⟨echoLo F.owner (k+1),bareWarm3 F.u F.v F.w (F.owner+1) (echoLo F.owner (k+1)) k++
    [firstRow3 F.u F.v F.w (echoLo F.owner (k+1)) (echoHi F.owner (k+1))]⟩

theorem source_stop (F : Frame) (k : ℕ) :
    (source F k).stop=echoHi F.owner (k+1)+1 := by
  simp [source,Slice.stop,bareWarm3_length,echoLo,echoHi]
  omega

theorem source_present (F : Frame) (k : ℕ) : (source F k).Present (preRows F (k+1)) := by
  refine ⟨start F (k+1),[],start_at F (k+1),?_⟩
  unfold preRows
  rw [out_shape F (show 0<k+1 by omega),List.dropLast_concat,source_bareWarm3]
  simp [source,firstRow3,List.append_assoc]

theorem source_entries (F : Frame) (k : ℕ) :
    ∀ r∈(source F k).rows,∀ x∈r.1,
      x≤(source F k).stop ∧
        (x<F.owner+1 ∨ x=F.owner+1 ∨ (echoLo F.owner (k+1)≤x)) ∧
        (x<echoLo F.owner (k+1) → x=F.u ∨ x=F.v ∨ x=F.w ∨ x=F.owner+1) := by
  intro r hr x hx
  have uv := F.uv
  have vw := F.vw
  have wa := F.wa
  rw [source_stop]
  simp only [source,List.mem_append,List.mem_singleton] at hr
  rcases hr with old|rfl
  · rcases bareWarm3_entries _ _ _ _ _ _ r old x hx with h|h|h|h|⟨lo,hi⟩
    all_goals unfold echoLo echoHi at *; omega
  · simp only [firstRow3,List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold echoLo echoHi at *
    omega

end LogicUnity.CrossRepo.WideNativePortBottomSource

#print axioms LogicUnity.CrossRepo.WideNativePortBottomSource.source_present
