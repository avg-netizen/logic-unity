import LogicUnity.Lanes.AstraA6.BlankRun

/-! Mixed archives at a four-row front. At an empty live mark,
the intervening blank copies are handled by BlankRun, including
the side choices of the three-row cap reached after normalization. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}

namespace EscapeSite

inductive FourDrain (five : Bool) (I : EscapeSite d n → Prop) :
    EscapeSite d n → MixedArchiveIndex → Bool → EscapeSite d n → Prop
  | push {u v : EscapeSite d n} {x y : MixedArchiveIndex} {side t}
      (lt : y.Below x) (e : Fall d n ((fourFrame five).cutAt u x) ((fourFrame five).cutAt v y))
      (b : EntriesBounded v.pre) (a : I v) (tail : FourDrain five I v y side t) :
      FourDrain five I u x side t
  | pop {u v s : EscapeSite d n} {xs : List ArchiveMark} {y : MixedArchiveIndex} {side t}
      (path : BlankRun five ((fourFrame five).archiveTape u xs) false s)
      {z : EscapeSite d n} (ex : s.BareExit z)
      (lt : y.Below ⟨xs,⟨[],0⟩⟩) (e : Fall d n (z.olderStemCut 0) ((fourFrame five).cutAt v y))
      (b : EntriesBounded v.pre) (a : I v) (tail : FourDrain five I v y side t) :
      FourDrain five I u ⟨xs,⟨[],0⟩⟩ side t
  | finish {u v : EscapeSite d n} (path : BlankRun five u false v) :
      FourDrain five I u ⟨[],⟨[],0⟩⟩ false v
  | gap {u v : EscapeSite d n} {xs : List ArchiveMark}
      (path : BlankRun five ((fourFrame five).archiveTape u xs) true v) :
      FourDrain five I u ⟨xs,⟨[],0⟩⟩ true v

variable {u t : EscapeSite d n} {five side : Bool} {I : EscapeSite d n → Prop}
    {x : MixedArchiveIndex}

theorem FourDrain.leaf (h : FourDrain five I u x side t) (b : EntriesBounded u.pre)
    (C : CopyInvariant I) (a : I u) :
    EntriesBounded t.pre ∧ (if side then five = true else I t) := by
  induction h with
  | push _ _ bv av _ ih | pop _ _ _ _ bv av _ ih => exact ih bv av
  | finish path =>
    obtain ⟨bv,h⟩ := path.leaf b
    change Kept _ _ at h
    exact ⟨bv,h.2.2 I C a⟩
  | gap path => exact path.leaf ((fourFrame five).archiveTape_bound _ _ b)

theorem FourDrain.forward (h : FourDrain five I u x side t) (b : EntriesBounded u.pre)
    (r : ∃ a, HasRankRaw ((fourFrame five).cutAt u x) a) : LeafRank side t := by
  induction h with
  | push _ e bv _ _ ih => exact ih bv (e.forward (olderStemCut_case _ _) r)
  | pop path ex _ e bv _ _ ih =>
    have a := (blank_iff five _ ((fourFrame five).archiveTape_bound _ _ b)).mp r _ _ path
    have bs := (path.leaf ((fourFrame five).archiveTape_bound _ _ b)).1
    have cut := (anchor_continuation_rank_iff_bareExit _ bs).mp a _ ex
    exact ih bv (e.forward (olderStemCut_case _ _) cut)
  | finish path => exact (blank_iff five _ b).mp r _ _ path
  | gap path => exact (blank_iff five _ ((fourFrame five).archiveTape_bound _ _ b)).mp r _ _ path

theorem fourDrain_iff (five : Bool) (C : CopyInvariant I) (b : EntriesBounded u.pre)
    (a : I u) (p : ∀ m ∈ x.stored, m.Proper) :
    (∃ r, HasRankRaw ((fourFrame five).cutAt u x) r) ↔
      ∀ side t, FourDrain five I u x side t → LeafRank side t := by
  refine ⟨fun r _ _ h => h.forward b r,fun all => ?_⟩
  refine solve_marked (fourFrame five) (fun u x => ∀ s v, FourDrain five I u x s v → LeafRank s v)
    (fun u t => BlankRun five u false t) C
    (fun h lt e bv av _ _ tail => h _ _ (.push lt e bv av tail))
    (fun h path ex lt e bv av _ _ tail => h _ _ (.pop path ex lt e bv av tail))
    (fun _ _ _ _ h path => h _ _ (.finish path)) ?_ b a p all
  intro u xs b a h full
  have bt := (fourFrame five).archiveTape_bound u xs b
  apply (blank_iff five _ bt).mpr
  rintro (_|_) v path
  · obtain ⟨bv,keep⟩ := path.leaf bt
    change Kept _ _ at keep
    exact full v path bv (keep.2.2 _ ((fourFrame five).tape_copy xs C) ⟨u,b,a,rfl⟩)
  · exact h _ _ (.gap path)

end EscapeSite
end LogicUnity.Lanes.AstraA6
