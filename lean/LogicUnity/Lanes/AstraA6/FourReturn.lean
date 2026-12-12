import LogicUnity.Lanes.AstraA6.FourCopies

/-! Literal normalization of the two four-row blocks at their preceding site. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode

variable {d n : ℕ}

namespace EscapeSite

theorem four_pure_normalizes (u : EscapeSite d n) :
    moves (2+n+1) (u.advanceAnchor 3).pre =
      some (FossilPacketMode.anchors.continuation (FossilPacketMode.anchors.cap u)) :=
  u.moves_anchor_normalized 2

theorem four_shifted_five_normalizes (u : EscapeSite d n) :
    moves (1+(n+1)) ((WidthAnchorRun.emptyChart u).advancedSite 1).pre =
      some (FossilPacketMode.gapThree.continuation (FossilPacketMode.gapThree.cap u)) := by
  let C := WidthAnchorRun.emptyChart u
  have rolled := C.moves_after 1
  have final := (C.after 1).empty_archive_normalizes (by rfl)
  exact moves_append_checked rolled final

theorem FourFrom.bareExit {s t z : EscapeSite d n} {five : Bool} (F : s.FourFrom t five)
    (B : EntriesBounded t.pre) (exit : t.BareExit z) :
    EntriesBounded z.pre ∧ s.FourFrom z five ∧ t.pre <+: z.pre ∧ t.h ≤ z.h := by
  let I (x : EscapeSite d n) :=
    EntriesBounded x.pre ∧ s.FourFrom x five ∧ t.pre <+: x.pre ∧ t.h ≤ x.h
  have copy : CopyInvariant I := by
    intro x h bx T st bd m
    obtain ⟨y,v,by',_,hv,kept,rfl,hy,vy,e⟩ := h.2.1.copy bx T st bd m
    obtain ⟨k,hk,_⟩ := h.2.1
    have vs : v.v=s.v+(k+((x.pre++T).length-(x.h-1))*(2^(m+1)-1)) := by
      rw [←v.fourCap_h five, hy, hk]
      omega
    have carried : t.pre <+: (v.fourCap five).pre := by
      rw [v.fourCap_pre]
      exact h.2.2.1.trans ((List.prefix_append x.pre T).trans (kept.trans (List.prefix_append ..)))
    have owner : t.h ≤ (v.fourCap five).h := by
      rw [hy]
      exact h.2.2.2.trans (Nat.le_add_right ..)
    have shape : s.FourFrom (v.fourCap five) five :=
      ⟨_,(v.fourCap_h five).trans vs,(v.fourCap_active five).trans
        (s.fourRows_shift v five _ hv vs).symm⟩
    exact ⟨v.fourCap five,by',⟨by',shape,carried,owner⟩,hy,vy,e⟩
  exact exit.preserves B copy ⟨B,F,by simp,le_rfl⟩

/-- The final positive choice carries the whole bare prefix into the new
predecessor, retaining its external owner. The cap uses the translated
owner of the final copy. -/
theorem FourFrom.bare_child {s z : EscapeSite d n} {five : Bool} (F : s.FourFrom z five)
    (B : EntriesBounded z.pre) (m : ℕ) :
    let g := if five then FossilPacketMode.gapThree else FossilPacketMode.anchors
    let fuel := if five then 1+(n+1) else 2+n+1
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ v.h = s.h ∧ z.pre <+: v.pre ∧
      (g.cap v).h = z.h+4*(2^(m+1)-1) ∧
      E (z.olderStemCut 0) (m+1) = some (v.fourCap five).pre ∧
      moves fuel (v.fourCap five).pre = some (g.continuation (g.cap v)) := by
  obtain ⟨t,v,_,bv,hv,kept,rfl,ht,_,E⟩ :=
    F.copy B [] (by simpa using z.stable) (by simpa using B) m
  have width : z.pre.length-(z.h-1) = 4 := by
    obtain ⟨_,_,a⟩ := F
    rw [←List.length_drop, ←activeRows,a,List.length_map]
    cases five <;> rfl
  dsimp only
  refine ⟨v,bv,hv,by simpa only [List.append_nil] using kept,?_,?_,?_⟩
  · rw [FossilPacketMode.cap_h]
    simpa only [List.append_nil,width,v.fourCap_h five] using ht
  · simpa only [olderStemCut,olderStems,fixedStemRows,List.append_nil,List.map_nil] using E
  · cases five
    · exact v.four_pure_normalizes
    · exact v.four_shifted_five_normalizes

theorem FourFrom.rank_iff_bare_children {s t : EscapeSite d n} {five : Bool}
    (F : s.FourFrom t five) (B : EntriesBounded t.pre) :
    let g := if five then FossilPacketMode.gapThree else FossilPacketMode.anchors
    let fuel := if five then 1+(n+1) else 2+n+1
    FossilPacketMode.anchors.Ranked t ↔
      ∀ z, t.BareExit z → ∀ m, ∃ v : EscapeSite d n,
        EntriesBounded v.pre ∧ v.h = s.h ∧ z.pre <+: v.pre ∧
        (g.cap v).h = z.h+4*(2^(m+1)-1) ∧
        (E (z.olderStemCut 0) (m+1)).bind (moves fuel) = some (g.continuation (g.cap v)) ∧
        g.Ranked (g.cap v) := by
  classical
  dsimp only
  rw [FossilPacketMode.Ranked,t.anchor_continuation_rank_iff_bareExit B]
  constructor
  · intro all z exit m
    obtain ⟨bz,Fz,_,_⟩ := F.bareExit B exit
    obtain ⟨v,bv,hv,kept,owner,cp,mv⟩ := Fz.bare_child bz m
    obtain ⟨a,r⟩ := all z exit
    obtain ⟨b,_,child⟩ := below_E m (z.olderStemCut_case 0) cp r
    exact ⟨v,bv,hv,kept,owner,by rw [cp,Option.bind_some,mv],
      b,(moves_rank_iff mv).mp child⟩
  · intro all z exit
    have H (m : ℕ) : ∃ p a, E (z.olderStemCut 0) (m+1) = some p ∧ HasRankRaw p a := by
      obtain ⟨v,_,_,_,_,e,a,r⟩ := all z exit m
      obtain ⟨p,cp,mv⟩ := Option.bind_eq_some_iff.mp e
      exact ⟨p,a,cp,(moves_rank_iff mv).mpr r⟩
    choose p a K using H
    exact ⟨_,HasRankRaw.lim a p (z.olderStemCut_case 0) (fun m => (K m).1) (fun m => (K m).2)⟩

end EscapeSite

namespace FossilPacketMode

theorem cap_unexposed (g : FossilPacketMode) (u : EscapeSite d n) : ¬ Exposed (g.cap u) := by
  rintro ⟨f,w,_,E⟩
  have owner := congrArg EscapeSite.h E
  have endPos := congrArg EscapeSite.v E
  rw [g.cap_h, f.push_h] at owner
  change (g.push u).v = (f.push w).v at endPos
  rw [g.push_v, f.push_v] at endPos
  have := w.hv
  omega

private theorem cap_activeRows (g : FossilPacketMode) (u : EscapeSite d n) :
    (g.cap u).activeRows = g.front d u.h u.v := by
  rw [EscapeSite.activeRows,g.cap_pre,g.cap_h,←u.size,Nat.add_sub_cancel,List.drop_left,u.size]

theorem four_pure_choiceMeasure (u : EscapeSite d n) :
    choiceMeasure (.anchors,u.advanceAnchor 3) = (0,4) ∧
      choiceMeasure (.anchors,anchors.cap u) = (0,3) := by
  let t := u.fourCap false
  have v : t.v = u.v+4 := by rfl
  have h : t.h = u.v := rfl
  constructor
  · change choiceMeasure (.anchors,t) = (0,4)
    simp [choiceMeasure,EscapeSite.activeSuitable,show t.activeRows=u.fourRows false from
      u.fourCap_active false,EscapeSite.fourRows,EscapeSite.pureAnchorSpine,
      escapeLink,escapeAnchor,suitable,budget,v,h]
  · simp [choiceMeasure,EscapeSite.activeSuitable,cap_activeRows,front,anchorOnlyBlock,
      templateBlocks,templateBlock,templateRows,escapeLink,suitable,budget]

theorem four_shifted_five_choiceMeasure (u : EscapeSite d n) :
    choiceMeasure (.anchors,(WidthAnchorRun.emptyChart u).advancedSite 1) = (1,4) ∧
      choiceMeasure (.gapThree,gapThree.cap u) = (2,3) := by
  let t := u.fourCap true
  have v : t.v = u.v+4 := by rfl
  have h : t.h = u.v := rfl
  constructor
  · change choiceMeasure (.anchors,t) = (1,4)
    simp [choiceMeasure,EscapeSite.activeSuitable,show t.activeRows=u.fourRows true from
      u.fourCap_active true,EscapeSite.fourRows,EscapeSite.shiftedFiveSpine,
      escapeLink,escapeAnchor,escapeRollFive,suitable,budget,v,h]
  · simp [choiceMeasure,EscapeSite.activeSuitable,cap_activeRows,front,
      escapeLink,escapeAnchor,escapeRollFive,suitable,budget]

end FossilPacketMode
end LogicUnity.Lanes.AstraA6
