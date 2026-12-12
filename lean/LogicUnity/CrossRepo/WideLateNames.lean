import LogicUnity.CrossRepo.WideLateArchiveBand

/-! A missing name in the added gap must come from the
fixed labels of the outer stem. It cannot come from any
affine copy of the warm body or a fresh suffix address. -/
namespace LogicUnity.CrossRepo.WideLateNames

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideWarmRun WideWarmRibbon WideWarmSweep
open LogicUnity.CrossRepo.WideWarmBareLate WideWarmSourceCopies WideWarmYShift
open LogicUnity.CrossRepo.WideOuterHeadTail WideOuterHeadBody WideWarmPair
open LogicUnity.CrossRepo.WidePackedBottom WideLateTransfer
open LogicUnity.CrossRepo.WideAlternatingSeam (Y Z)

theorem body_names {k : ℕ} (L : HeadSite k) (pack : Packed L) (ne : L.spine≠[]) :
    ∀ r∈[leadX L]++tail L++[y L],∀ x∈r.1,bottomNames L.u L.v x := by
  have vp := L.parent_large
  have ps := L.parent_before
  have ss := L.seam_before
  have spine : ∀ x∈L.spine,L.v≤x := by
    intro x hx
    rw [pack.1] at hx
    obtain ⟨n,_,atX⟩ := List.mem_range'.mp hx
    omega
  intro r hr x hx
  unfold bottomNames
  simp only [tail,WideHeadEven.readY,List.mem_append,List.mem_singleton] at hr
  rcases hr with (rfl|((rib|tape)|rfl))|rfl
  · simp only [leadX,X_head,packed_last L pack ne,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · rcases WideHeadEven.ribbon_head_entries _ _ _ _ r rib x hx with h|h|rfl|upper
    · simp at h
      omega
    · exact Or.inr (spine _ h)
    · omega
    · omega
  · have names := WideHeadEven.tape_head_entries _ _ _ _ _ _ _ r tape x hx
    omega
  · simp only [X_head,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · simp only [y,Y,WideHeadEven.endY,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega

theorem missing_from_fixed {h d k : ℕ} {B D : Body h d} {F : Pat}
    (S : HeadSite (k+1)) (e : Bool) (J : Frame F) (R : Ready F S) (ok : AnchorOK S e J.anchor)
    (src : B.prefix=shiftedPrefix S e J.preRows J.anchor J.start)
    (atBody : B.H.a=place S J) (move : B.reads D)
    {G : Pat} (g : D.pre=currentRows S J.preRows J.anchor J.start++G) :
    ∀ r∈G,∀ x∈r.1,J.anchor<x→x<J.start→x∈B.H.fixed := by
  let L := lateSite S e J R ok
  let A := currentRows S J.preRows J.anchor J.start
  have fields := late_prefix_fields S e J R ok
  have shape : B.prefix=A++([leadX L]++tail L++[y L]) := by
    rw [src,←late_site_pattern S e J R ok,pattern_tail,fields.1]
    simp only [A,L,List.append_assoc]
  obtain ⟨pre,body⟩ := split_body B shape atBody.symm
  obtain ⟨_,_,_,_,_,arch⟩ := move
  have gap : D.pre.drop B.pre.length=G := by rw [pre,g,List.drop_left]
  have cap : J.start<B.H.a := by
    rw [atBody]
    change J.start<(currentRows S J.preRows J.anchor J.start).length+1
    rw [prefix_length S J]
    omega
  intro r hr x hx u v
  have named := arch r (gap.symm ▸ hr) x hx
  rcases named with (fixed|fresh)|⟨q,hq,atX⟩
  · exact fixed
  · omega
  · rw [body] at hq
    have ne : L.spine≠[] := by
      change S.middleSpine.map (rename S e J)≠[]
      simp [HeadSite.middleSpine]
    have name := body_names L (WideLateCanonicalBand.late_packed S e J R ok) ne q hq x atX
    change x≤J.anchor ∨ J.start≤x at name
    omega

end LogicUnity.CrossRepo.WideLateNames
