import LogicUnity.Lanes.AstraA6.SevenTape

/-! Reopen the last marked packet of an actual terminal site. The
external owner is retained while the entire old site goes below the cut.
This decreases the mixed archive index, including on the shifted route. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}

namespace EscapeSite

def liveCut (five : Bool) (v : EscapeSite d n) (xs : List ArchiveMark)
    (w : List ℕ) (k : ℕ) : Pat :=
  let g := fourMode five
  ((g.cap (g.archiveTape (v.fourCap five) xs)).walkPairWord w).olderStemCut k

/-- Exact E and M normalization of every positive choice at every
bare exit. This also bounds the cut before the new four-row block. -/
theorem StemTape.activate {t v z : EscapeSite d n} {five : Bool}
    {xs : List ArchiveMark} {w : List ℕ} {k : ℕ}
    (h : t.StemTape five v xs w k) (exit : t.BareExit z) (j : ℕ) :
    ∃ a : EscapeSite d n, EntriesBounded a.pre ∧ a.h = v.h ∧
      t.pre <+: a.pre ∧ z.pre <+: a.pre ∧
      (E (z.olderStemCut 0) (j+1)).bind (moves n) = some (liveCut five a xs w k) ∧
      (MixedArchiveIndex.mk xs ⟨w,k⟩).measure <
        (MixedArchiveIndex.mk (xs++[⟨w,k+1⟩]) ⟨[],0⟩).measure := by
  let g := fourMode five
  let ms := xs ++ [ArchiveMark.mk w (k+1)]
  have ct := fourCap_copyInvariant (d:=d) (n:=n) five v.h v.pre
  have copy := g.frame.tape_copy ms ct
  have bt := h.terminal.1
  have start := (v.four_bound_iff five).mpr (fourBound_of_bound h.1)
  have hi := exit.preserves bt copy
    ⟨v.fourCap five,start,⟨v,h.1,rfl,List.prefix_refl _,rfl⟩,h.2.2⟩
  obtain ⟨bz,prior⟩ := exit.carried bt
  have st : Stable (z.pre++[]) := by simpa using z.stable
  have bd : EntriesBounded (z.pre++[]) := by simpa using bz
  obtain ⟨q,_,⟨s,_,⟨a,ba,ha,_,rfl⟩,eq⟩,hq,_,e⟩ := copy z hi bz [] st bd j
  have p := (positive_copy_cut (t:=z) (z:=q) (m:=j) st bd hq e).2.2
  change q = g.archiveTape (a.fourCap five) ms at eq
  have pre : a.pre <+: q.pre := by
    rw [eq]
    apply List.IsPrefix.trans _ (g.archiveTape_prefix _ _)
    rw [fourCap_pre]
    exact List.prefix_append ..
  have cut : q.pre.take (q.h-1) = a.pre := by
    have hq' : q.h=a.v := by rw [eq,archiveTape_h,fourCap_h]
    rw [hq',←a.size,Nat.add_sub_cancel]
    exact (List.prefix_iff_eq_take.mp pre).symm
  rw [List.append_nil,cut] at p
  refine ⟨a,ba,ha,prior.trans p,p,?_,MixedArchiveIndex.below_lt (.popStem xs w k)⟩
  have cp : E (z.olderStemCut 0) (j+1) = some q.pre := by
    simpa only [olderStemCut,olderStems,fixedStemRows,List.append_nil,List.map_nil] using e
  rw [cp,eq,Option.bind_some]
  unfold ms
  rw [archiveTape_snoc]
  exact ((g.cap (g.archiveTape (a.fourCap five) xs)).walkPairWord w).older_stems_moves k

/-- A rank-free index for the live cuts. The final two equalities of
the source are encoded by StemTape and the actual raw transition. -/
def Activated (five : Bool) (a : EscapeSite d n) (xs : List ArchiveMark)
    (w : List ℕ) (k : ℕ) : Prop :=
  ∃ (t v z : EscapeSite d n) (j : ℕ), t.SevenEnd ∧ t.StemTape five v xs w k ∧
    t.BareExit z ∧ EntriesBounded a.pre ∧ a.h=v.h ∧ t.pre <+: a.pre ∧ z.pre <+: a.pre ∧
    (E (z.olderStemCut 0) (j+1)).bind (moves n) = some (liveCut five a xs w k)

theorem Activated.proper {five : Bool} {a : EscapeSite d n}
    {xs : List ArchiveMark} {w : List ℕ} {k : ℕ} (h : Activated five a xs w k) :
    (∀ m ∈ xs, m.Proper) ∧ EntriesBounded a.pre ∧
    (MixedArchiveIndex.mk xs ⟨w,k⟩).measure <
      (MixedArchiveIndex.mk (xs++[⟨w,k+1⟩]) ⟨[],0⟩).measure := by
  obtain ⟨_,_,_,_,_,h,_,b,_⟩ := h
  exact ⟨fun m hm=>h.2.1 m (List.mem_append_left _ hm),b,
    MixedArchiveIndex.below_lt (.popStem xs w k)⟩

end EscapeSite

open EscapeSite in
theorem bo_rank_iff_reopened :
    (∃ a, HasRankRaw Named.bo a) ↔
      ∀ {d n : ℕ} {five : Bool} (a : EscapeSite d n) (xs : List ArchiveMark),
        Activated five a xs [] 0 → ∃ b, HasRankRaw (liveCut five a xs [] 0) b := by
  classical
  rw [bo_rank_iff_seven_ends]
  constructor
  · rintro all d n five a xs ⟨t,v,z,j,reach,h,ex,_,_,_,_,step⟩
    obtain ⟨_,rz⟩ := (t.anchor_continuation_rank_iff_bareExit h.terminal.1).mp (all _ reach) z ex
    obtain ⟨q,e,mv⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨b,_,r⟩ := below_E j (z.olderStemCut_case 0) e rz
    exact ⟨b,(moves_rank_iff mv).mp r⟩
  · intro all d n t reach
    obtain ⟨five,v,xs,h⟩ := reach.stemTape
    apply (t.anchor_continuation_rank_iff_bareExit h.terminal.1).mpr
    intro z ex
    have children (j : ℕ) : ∃ q b, E (z.olderStemCut 0) (j+1) = some q ∧ HasRankRaw q b := by
      obtain ⟨a,ba,ha,pt,pz,step,_⟩ := h.activate ex j
      obtain ⟨b,r⟩ := all (five:=five) a xs ⟨t,v,z,j,reach,h,ex,ba,ha,pt,pz,step⟩
      obtain ⟨q,e,mv⟩ := Option.bind_eq_some_iff.mp step
      exact ⟨q,b,e,(moves_rank_iff mv).mpr r⟩
    choose q f H using children
    exact ⟨_,HasRankRaw.lim f q (z.olderStemCut_case 0) (fun j=>(H j).1) (fun j=>(H j).2)⟩

end LogicUnity.Lanes.AstraA6
