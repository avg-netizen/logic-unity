import LogicUnity.Lanes.AstraA6.OlderZeroArchiveCopies

/-! A literal archive frame for any active mixed word and stem
count. Bounds are checked at the end of each frame, not at a
later enlarged chart. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

private theorem stem_rows_bound (d a v k : ℕ) (da : d+2≤a) (av : a≤v) :
    ∀ z∈fixedStemRows [d,d+1,d+2,a] 3 v k, ∀ x∈z.1,x≤v+k := by
  induction k with
  | zero => simp [fixedStemRows]
  | succ k ih =>
    intro z hz x hx
    rw [fixedStemRows] at hz
    rcases List.mem_append.mp hz with old|last
    · exact (ih z old x hx).trans (by omega)
    · obtain rfl := List.mem_singleton.mp last
      simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem pair_rows_bound (d h v r : ℕ) (dh : d+2≤h) (hv : h≤v) :
    ∀ z∈pairLinkRows d h v r, ∀ x∈z.1,x≤v+(2+r) := by
  intro z hz x hx
  rw [pairLinkRows] at hz
  rcases List.mem_append.mp hz with a|b
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl
    · simp only [escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · simp only [escapeAnchor,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
  · have W := stem_rows_bound d v (v+2) r (dh.trans hv) (by omega) z b x hx
    omega

theorem mixedPairRows_length (d h v : ℕ) (w : List ℕ) :
    (mixedPairRows d h v w).length=pairWordWidth w := by
  induction w generalizing v with
  | nil => rfl
  | cons r w ih =>
    simp only [mixedPairRows,pairWordWidth,List.length_append,pairLinkRows_length,ih,List.map_cons,List.sum_cons]

private theorem mixed_rows_bound (d h v : ℕ) (dh : d+2≤h) (hv : h≤v) (w : List ℕ) :
    ∀ z∈mixedPairRows d h v w, ∀ x∈z.1,x≤v+pairWordWidth w := by
  induction w generalizing v with
  | nil=>simp [mixedPairRows]
  | cons r w ih=>
    intro z hz x hx
    rw [mixedPairRows] at hz
    rcases List.mem_append.mp hz with early|late
    · exact (pair_rows_bound d h v r dh hv z early x hx).trans (by simp [pairWordWidth,Nat.add_assoc])
    · simpa only [pairWordWidth,List.map_cons,List.sum_cons,Nat.add_assoc] using ih (v+(2+r)) (by omega) z late x hx

def mixedArchiveBlock (d h v a : ℕ) (w : List ℕ) (k : ℕ) : Pat :=
  [escapeAnchor h v a]++mixedPairRows d a (a+1) w++
    fixedStemRows [d,d+1,d+2,a] 3 (a+1+pairWordWidth w) k

@[simp] theorem mixedArchiveBlock_length (d h v a : ℕ) (w : List ℕ) (k : ℕ) :
    (mixedArchiveBlock d h v a w k).length=1+pairWordWidth w+k := by
  simp only [mixedArchiveBlock,List.length_append,List.length_singleton,mixedPairRows_length,
    fixedStemRows_length]

theorem mixedArchiveBlock_bound {d h v a : ℕ} (dh : d+2<h) (hv : h<v) (va : v<a)
    (w : List ℕ) (k : ℕ) :
    ∀ z∈mixedArchiveBlock d h v a w k, ∀ x∈z.1,x≤a+(1+pairWordWidth w+k) := by
  intro z hz x hx
  rcases List.mem_append.mp hz with pre|last
  · rcases List.mem_append.mp pre with anc|mix
    · obtain rfl := List.mem_singleton.mp anc
      simp only [escapeAnchor,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    · have M := mixed_rows_bound d a (a+1) (by omega) (by omega) w z mix x hx
      omega
  · have M := stem_rows_bound d a (a+1+pairWordWidth w) k (by omega) (by omega) z last x hx
    omega

theorem mixedArchiveBlock_even {d h v a : ℕ} (dh : d+2<h) (hv : h<v) (va : v<a)
    (w : List ℕ) (k : ℕ) : WidthAnchorEven h v (mixedArchiveBlock d h v a w k) := by
  apply WidthAnchorEven.append (V:=fixedStemRows [d,d+1,d+2,a] 3 (a+1+pairWordWidth w) k)
  · apply WidthAnchorEven.append (V:=mixedPairRows d a (a+1) w)
    · intro z hz
      obtain rfl := List.mem_singleton.mp hz
      refine ⟨by simp [escapeAnchor,suitable],?_⟩
      intro x hx
      simp only [escapeAnchor,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    · intro z hz
      obtain ⟨par,cap⟩ := TerminalTail.mixedPair d a (a+1) (by omega) w z hz
      exact ⟨par,fun x hx=>(cap x hx).elim (fun lo=>Or.inl (by omega)) (fun hi=>Or.inr (by omega))⟩
  · intro z hz
    obtain ⟨par,cap⟩ := TerminalTail.stems d a a (a+1+pairWordWidth w) k le_rfl (by omega) z hz
    exact ⟨par,fun x hx=>(cap x hx).elim (fun lo=>Or.inl (by omega)) (fun hi=>Or.inr (by omega))⟩

namespace WidthAnchorRun
variable {d n : ℕ}

def appendMixedArchive (C : WidthAnchorRun d n) (m : ArchiveMark) : WidthAnchorRun d n where
  site := C.site
  tail := C.tail++mixedArchiveBlock d C.site.h C.site.v C.cut m.word m.stems
  even := C.even.append (mixedArchiveBlock_even C.site.dh C.site.hv (by unfold cut; omega) m.word m.stems)
  legal := by
    have cv : C.site.v<C.cut := by unfold cut; omega
    let Z := mixedArchiveBlock d C.site.h C.site.v C.cut m.word m.stems
    have E : C.site.v+(C.tail++Z).length+3=C.cut+(1+pairWordWidth m.word+m.stems) := by
      simp only [Z,List.length_append,mixedArchiveBlock_length,cut]
      omega
    rw [E]
    change EscapeAdmissible C.site.h C.site.v (C.cut+(1+pairWordWidth m.word+m.stems))
      (C.site.widthAnchorBody (C.tail++Z))
    rw [show C.site.widthAnchorBody (C.tail++Z)=C.site.widthAnchorBody C.tail++Z by
      simp [EscapeSite.widthAnchorBody,List.append_assoc]]
    intro r mem x h
    rcases List.mem_append.mp mem with a|b
    · exact (C.legal r a x h).elim Or.inl (fun R=>Or.inr ⟨R.1,R.2.trans le_self_add⟩)
    · rcases (mixedArchiveBlock_even C.site.dh C.site.hv cv m.word m.stems r b).2 x h with small|large
      · exact Or.inl small
      · exact Or.inr ⟨large,mixedArchiveBlock_bound C.site.dh C.site.hv cv m.word m.stems r b x h⟩

theorem appendMixedArchive_cut (C : WidthAnchorRun d n) (m : ArchiveMark) :
    (C.appendMixedArchive m).cut=C.cut+(1+pairWordWidth m.word+m.stems) := by
  simp only [cut,appendMixedArchive,List.length_append,mixedArchiveBlock_length]
  omega

theorem appendMixedArchive_input_zero (C : WidthAnchorRun d n) (w : List ℕ) (k : ℕ) :
    (C.appendMixedArchive ⟨w,k⟩).input 0=(C.anchorSite.walkPairWord w).olderStems k := by
  rw [EscapeSite.olderStems,EscapeSite.walkPairWord_rows,EscapeSite.walkPairWord_owner,EscapeSite.walkPairWord_span]
  change (C.appendMixedArchive ⟨w,k⟩).input 0=
    C.input (0+1)++mixedPairRows d C.cut (C.cut+1) w++
      fixedStemRows [d,d+1,d+2,C.cut] 3 (C.cut+1+pairWordWidth w) k
  rw [C.input_succ]
  simp only [appendMixedArchive,mixedArchiveBlock,input,body,anchors,templateBlocks,
    EscapeSite.widthAnchorBody,List.append_nil,List.append_assoc,Nat.add_zero]

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.appendMixedArchive_input_zero
