import LogicUnity.Lanes.AstraA6.SevenRows

/-! A rank-free indexing of the remaining anchor questions for BO.
All three sources of obligations end in one of two seven-row suffixes. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode

variable {d n : ℕ}

namespace EscapeSite

/-- A bounded empty width state reached from an actual normalized BO
child and presented as the anchor of an empty chart. -/
def BOEntry (s : EscapeSite d n) : Prop :=
  EntriesBounded s.pre ∧
  (∃ C : WidthAnchorRun d n, C.tail=[] ∧ s=C.anchorSite) ∧
  ∃ (m : ℕ) (c : WindowChoices (windowWidthIndex m)) (j : ℕ) (X : WidthState d n),
    firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
    WidthPath X (s,[])

/-- The minimal child of an entry. Take a positive pair-link return,
the whole mixed archive reduction, then a positive chart restart.
Only the four-row ceiling is demanded before the final two rolls. -/
def Restart (s t : EscapeSite d n) : Prop :=
  ∃ (C : WidthAnchorRun d n) (j : ℕ) (w : List ℕ) (k : ℕ)
    (Y : MixedArchiveState d n) (m : ℕ),
    C.tail=[] ∧ s=C.anchorSite ∧
    (s.walkPairWord w).olderStemCut k ∈ s.pairLinkReturns (2^(j+1)-1) ∧
    (MixedArchiveState.mk C ⟨[],⟨w,k⟩⟩).Reach Y ∧ Y.Empty ∧ Y.base.site.FourBound ∧
    t=(Y.base.after (2^(m+1))).site

theorem Restart.shape {s t : EscapeSite d n} (r : s.Restart t) :
    ∃ u : EscapeSite d n, u.FourBound ∧ t=u.seven true := by
  obtain ⟨C,_,_,_,Y,m,empty,_,_,reach,_,b,rfl⟩ := r
  have len := reach.base_orbit.tail_length
  change Y.base.tail.length=C.tail.length at len
  rw [empty,List.length_nil] at len
  have pow : 2 ≤ (2:ℕ)^(m+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  obtain ⟨u,e,h⟩ := Y.base.restart_seven (List.length_eq_zero_iff.mp len) (2^(m+1)-2)
  rw [Nat.sub_add_cancel pow] at e
  exact ⟨u,h b,e⟩

theorem Restart.bounded {s t : EscapeSite d n} (r : s.Restart t) : EntriesBounded t.pre := by
  obtain ⟨u,b,rfl⟩ := r.shape
  exact (u.seven_shape true).2.2.2 b

theorem anchor_iff_restart (s : EscapeSite d n) (B : EntriesBounded s.pre)
    (chart : ∃ C : WidthAnchorRun d n, C.tail=[] ∧ s=C.anchorSite) :
    anchors.Ranked s ↔ ∀ t, s.Restart t → gapThree.Ranked t := by
  classical
  constructor
  · rintro ⟨_,h⟩ _ ⟨C,j,w,k,Y,m,empty,rfl,mem,reach,done,_,rfl⟩
    obtain ⟨f,r,_⟩ := (C.anchorSite.advanceAnchor 1).linkReturn_rank.mp h
    have a := r j
    rw [advanceAnchor_one_linkReturn] at a
    have p := (C.anchorSite.pairLink_rank_iff_older_returns _).mp ⟨_,a⟩ _ mem
    let X := MixedArchiveState.mk C ⟨[],⟨w,k⟩⟩
    exact (X.ranked_iff_restarted_templates (by simp [X,MixedArchiveState.Proper]) empty).mp
      p Y reach done m
  · intro all
    obtain ⟨C,empty,rfl⟩ := chart
    have b := (C.anchor_bound_iff empty).mp B
    have runs (j : ℕ) :
        ∃ a, HasRankRaw ((C.anchorSite.advanceAnchor 1).linkReturn (j+1)) a := by
      rw [advanceAnchor_one_linkReturn]
      apply (C.anchorSite.pairLink_rank_iff_older_returns _).mpr
      intro p mem
      obtain ⟨w,k,_,rfl⟩ := C.anchorSite.pairLinkReturns_word _ mem
      let X := MixedArchiveState.mk C ⟨[],⟨w,k⟩⟩
      apply (X.ranked_iff_reachable_empty_of_invariant
        (by simp [X,MixedArchiveState.Proper]) (I:=FourBound) b WidthAnchorRun.after_fourBound).mpr
      intro Y reach done by'
      have len := reach.base_orbit.tail_length
      change Y.base.tail.length=C.tail.length at len
      rw [empty,List.length_nil] at len
      rw [MixedArchiveState.Ranked,Y.empty_pattern done]
      apply (Y.base.empty_chart_rank_iff (List.length_eq_zero_iff.mp len)).mpr
      intro m
      exact all _ ⟨C,j,w,k,Y,m,empty,rfl,mem,reach,done,by',rfl⟩
    choose f h using runs
    exact ⟨_,(C.anchorSite.advanceAnchor 1).linkReturn_rank.mpr ⟨f,h,rfl⟩⟩

/-- No rank judgement occurs in this family. -/
inductive SevenRequest : Bool → EscapeSite d n → Prop
  | side {s : EscapeSite d n} (root : s.BOEntry) (j : ℕ) :
      SevenRequest false (s.beforeLastThree (2^(j+2)-4))
  | roll {s u : EscapeSite d n} (root : s.BOEntry) (b : u.FourBound)
      (r : s.Restart (u.seven true)) : SevenRequest true u
  | later {s t : EscapeSite d n} (root : s.BOEntry) (r : s.Restart t) (j : ℕ) :
      SevenRequest false (t.beforeLastThree (2^(j+2)-4))

theorem SevenRequest.bound {five : Bool} {u : EscapeSite d n} (q : SevenRequest five u) :
    u.FourBound ∧ EntriesBounded (u.seven five).pre := by
  suffices h : u.FourBound from ⟨h,(u.seven_shape five).2.2.2 h⟩
  cases q with
  | side root _ => exact fourBound_of_bound (beforeLastThree_bounded _ root.1 _)
  | roll _ b _ => exact b
  | later _ r _ => exact fourBound_of_bound (beforeLastThree_bounded _ r.bounded _)

end EscapeSite

theorem bo_rank_iff_entries :
    (∃ a, HasRankRaw Named.bo a) ↔
      ∀ {d n : ℕ} (s : EscapeSite d n), s.BOEntry → gapThree.Ranked s := by
  rw [bo_rank_iff_normalized_escape_children]
  constructor
  · rintro all d n s ⟨_,_,m,c,j,X,e,path⟩
    obtain ⟨a,r⟩ := all n m c j
    have h : WidthRanked X := ⟨a,e ▸ r⟩
    exact (width_rank_iff_reachable_empty X).mp h _ path rfl
  · intro all n m c j
    obtain ⟨d,X,e,b,charts⟩ := firstLimitNormalizedEscapeChild_minimal_whole_archive n m c j
    have h : WidthRanked X := by
      apply (width_rank_iff_reachable_empty X).mpr
      rintro ⟨s,w⟩ path empty
      change w=[] at empty
      subst w
      obtain ⟨C,ce,h,_⟩ := charts _ path rfl
      exact all s ⟨path.endBound b,⟨C,ce,h⟩,m,c,j,X,e,path⟩
    obtain ⟨a,r⟩ := h
    exact ⟨a,e.symm ▸ r⟩

/-- An exact terminal interface for BO. Only anchor mode remains.
The same bit selects both fronts, so no crossed pair occurs. -/
theorem bo_rank_iff_seven :
    (∃ a, HasRankRaw Named.bo a) ↔ ∀ {d n : ℕ} {five : Bool} (u : EscapeSite d n),
      EscapeSite.SevenRequest five u → anchors.Ranked (u.seven five) := by
  rw [bo_rank_iff_entries]
  constructor
  · intro all d n five u q
    have parts {s : EscapeSite d n} (root : s.BOEntry) :=
      (ranked_split gapThree s).mp (all s root)
    have rest {s t : EscapeSite d n} (root : s.BOEntry) (r : s.Restart t) :=
      (ranked_split gapThree t).mp
        ((s.anchor_iff_restart root.1 root.2.1).mp (parts root).2 t r)
    cases q with
    | side root j => exact (EscapeSite.side_iff_seven _).mp (parts root).1 j
    | roll root _ r => exact (rest root r).2
    | later root r j => exact (EscapeSite.side_iff_seven _).mp (rest root r).1 j
  · intro all d n s root
    apply (ranked_split gapThree s).mpr
    refine ⟨s.side_iff_seven.mpr (fun j => all _ (.side root j)),?_⟩
    apply (s.anchor_iff_restart root.1 root.2.1).mpr
    intro t r
    apply (ranked_split gapThree t).mpr
    refine ⟨t.side_iff_seven.mpr (fun j => all _ (.later root r j)),?_⟩
    obtain ⟨u,b,rfl⟩ := r.shape
    exact all _ (.roll root b r)

end LogicUnity.Lanes.AstraA6
