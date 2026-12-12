import LogicUnity.Lanes.AstraA6.OlderZeroArchive

/-! Zero-pair archive entries may be appended to a width chart
without forgetting the tight address bound of the earlier chart. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem zeroArchiveBlock_even {d h v a : ℕ} (dh : d+2<h) (hv : h<v) (av : v<a) :
    WidthAnchorEven h v (zeroArchiveBlock d h v a) := by
  intro z hz
  simp only [zeroArchiveBlock,pairLinkRows_zero_explicit,List.singleton_append,List.mem_cons,
    List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  all_goals
    refine ⟨by simp [escapeAnchor,escapeLink,suitable],?_⟩
    intro i hi
    simp only [escapeAnchor,escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem zeroArchiveBlock_bound {d h v a : ℕ} (dh : d+2<h) (hv : h<v) (av : v<a) :
    ∀ z∈zeroArchiveBlock d h v a, ∀ i∈z.1,i≤a+3 := by
  intro z hz i hi
  simp only [zeroArchiveBlock,pairLinkRows_zero_explicit,List.singleton_append,List.mem_cons,
    List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  all_goals
    simp only [escapeAnchor,escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

namespace WidthAnchorRun
variable {d n : ℕ}

def appendZeroArchive (C : WidthAnchorRun d n) : WidthAnchorRun d n where
  site := C.site
  tail := C.zeroArchiveTail
  even := C.even.append (zeroArchiveBlock_even C.site.dh C.site.hv (by unfold cut; omega))
  legal := by
    have vc : C.site.v<C.cut := by unfold cut; omega
    let Z := zeroArchiveBlock d C.site.h C.site.v C.cut
    have E : C.site.v+(C.zeroArchiveTail).length+3=C.cut+3 := by
      simp only [zeroArchiveTail,List.length_append,zeroArchiveBlock_length,cut]
      omega
    rw [E]
    change EscapeAdmissible C.site.h C.site.v (C.cut+3) (C.site.widthAnchorBody (C.tail++Z))
    rw [show C.site.widthAnchorBody (C.tail++Z)=C.site.widthAnchorBody C.tail++Z by
      simp [EscapeSite.widthAnchorBody,List.append_assoc]]
    intro r mem x h
    rcases List.mem_append.mp mem with a|b
    · exact (C.legal r a x h).elim Or.inl (fun R=>Or.inr ⟨R.1,R.2.trans le_self_add⟩)
    · rcases (zeroArchiveBlock_even C.site.dh C.site.hv vc r b).2 x h with small|large
      · exact Or.inl small
      · exact Or.inr ⟨large,zeroArchiveBlock_bound C.site.dh C.site.hv vc r b x h⟩

theorem appendZeroArchive_cut (C : WidthAnchorRun d n) :
    C.appendZeroArchive.cut=C.cut+3 := by
  simp only [appendZeroArchive,cut,zeroArchiveTail,List.length_append,zeroArchiveBlock_length]
  omega

theorem StemBaseShift.appendZeroArchive {C D : WidthAnchorRun d n} (H : C.StemBaseShift D) :
    D.appendZeroArchive.tail=C.appendZeroArchive.tail.map (escapeRollRow C.site.h C.site.v C.site.v D.site.v) := by
  obtain ⟨hh,W,lo,hv,dt⟩ := H
  have cs : C.site.v≤C.cut := by unfold cut; omega
  have Wc := cs.trans lo
  have shift : D.cut=C.cut+(W-C.site.v) := by
    change D.site.v+D.tail.length+3=_
    rw [hv,dt,List.length_map]
    unfold cut
    omega
  change D.tail++zeroArchiveBlock d D.site.h D.site.v D.cut=
    (C.tail++zeroArchiveBlock d C.site.h C.site.v C.cut).map _
  rw [hh,hv,shift,dt,List.map_append,zeroArchiveBlock_roll C.site.dh C.site.hv cs (cs.trans lo)]

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.appendZeroArchive_cut
