import LogicUnity.Lanes.AstraA6.BOGapThreePredecessor

/-! The actual gap-three restart has a stable provenance under
positive copying at its old link. This is a different cap from
the gap-one anchor and anchor-only families. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def EscapeSite.GapThreeCappedAt {d n : ℕ} (s : EscapeSite d n) (a : ℕ) : Prop :=
  ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h=a ∧ s=(WidthAnchorRun.emptyChart u).advancedSite 0

private theorem gap_three_body_shift {d n : ℕ} (u v : EscapeSite d n) {off : ℕ}
    (h : v.h=u.h) (V : v.v=u.v+off) :
    (u.widthAnchorBody []).map (mapRow (sh u.v off))=v.widthAnchorBody [] := by
  have dh := u.dh
  have hv := u.hv
  have L (i : ℕ) (hi : i<u.v) : sh u.v off i=i := if_pos hi
  have H (i : ℕ) (hi : u.v ≤ i) : sh u.v off i=i+off := if_neg (by omega)
  simp only [EscapeSite.widthAnchorBody,List.append_nil,templateBlock,templateRows,templateRow,
    escapeRollFive,escapeLink,mapRow,List.singleton_append,List.map_cons,List.map_nil,h,V,
    L u.h hv,L d (by omega),L (d+1) (by omega),L (d+2) (by omega)]
  rw [H u.v le_rfl,H (u.v+1) (by omega),H (u.v+1+1) (by omega),H (u.v+1+1+1) (by omega)]
  simp only [show u.v+1+off=u.v+off+1 by omega,
    show u.v+1+1+off=u.v+off+1+1 by omega,
    show u.v+1+1+1+off=u.v+off+1+1+1 by omega]

theorem EscapeSite.replicate_gap_three_tail {d n : ℕ} (s : EscapeSite d n) {a : ℕ}
    (cap : s.GapThreeCappedAt a) (T : Pat)
    (pt : Stable (s.pre++T)) (bt : EntriesBounded (s.pre++T)) (m : ℕ) :
    let width := (s.pre++T).length-(s.h-1)
    let off := width*(2^(m+1)-1)
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.GapThreeCappedAt a ∧ t.h=s.h+off ∧ t.v=s.v+off ∧
      E ((s.pre++T)++[nodeRow s.h ((s.pre++T).length+1)]) (m+1)=
        some (t.pre++T.map (mapRow (sh s.h off))) := by
  obtain ⟨u,bu,uh,rfl⟩ := cap
  let A := u.widthAnchorBody []
  let S := A++T
  let P := u.pre++S
  let r := (2:ℕ)^(m+1)-1
  let off := S.length*r
  have U := u.size
  have hlow := u.dh
  have hv := u.hv
  have ak : ((WidthAnchorRun.emptyChart u).advancedSite 0).pre=u.pre++A := by
    simp only [WidthAnchorRun.advancedSite,WidthAnchorRun.input,WidthAnchorRun.body,WidthAnchorRun.anchors,WidthAnchorRun.emptyChart,templateBlocks,List.append_nil,A]
  have pEq : ((WidthAnchorRun.emptyChart u).advancedSite 0).pre++T=P := by rw [ak]; simp only [P,S,List.append_assoc]
  have wt : P.length-(u.v-1)=S.length := by simp only [P,List.length_append]; omega
  have st : Stable P := pEq ▸ pt
  have bd : EntriesBounded P := pEq ▸ bt
  have pn : 0<S.length := by simp [S,A,u.widthAnchorBody_length]
  have SB : ∀ z∈S, ∀ x∈z.1, x≤u.v+S.length := by
    intro z hz x hx
    have B := bd z (List.mem_append_right _ hz) x hx
    simp only [P,List.length_append] at B
    omega
  let L := suffixLayout u.v S pn SB
  let D := L.blocks u.v r
  let Q := u.pre++D
  have DL : D.length=off := L.blocks_len le_rfl _
  have pStart : ∃ R, P=([0,1,2],1)::R := by
    obtain ⟨R,e⟩ := u.starts
    exact ⟨R++S,by simp only [P,e,List.cons_append]⟩
  have pow : 2≤(2:ℕ)^(m+1) := by
    rw [pow_succ]
    have : 0<(2:ℕ)^m := by positivity
    omega
  have rp : 0<r := by dsimp [r]; omega
  have re : r+1=2^(m+1) := by dsimp [r]; omega
  obtain ⟨j,rj⟩ : ∃ j, r=j+1 := ⟨r-1,by omega⟩
  have qStable : Stable Q := by
    apply stable_of_local
    change LocallyStable (u.pre++L.blocks u.v r)
    rw [rj]
    exact positive_blocks_local U pn SB (locally_of_stable_first st pStart) _
  have qBound : EntriesBounded Q := by
    change EntriesBounded (u.pre++L.blocks u.v r)
    rw [rj]
    exact positive_blocks_entries pn SB bd _
  have qLen : Q.length+1=u.v+off := by simp only [Q,List.length_append,DL]; omega
  have preQ : u.pre<+:Q := List.prefix_append ..
  obtain ⟨B,be⟩ := preQ
  have qChain : TerminalOwnerChain Q d n := be.symm ▸ u.chain.append _
  have qStart : ∃ R, Q=([0,1,2],1)::R := by
    obtain ⟨R,e⟩ := u.starts
    exact ⟨R++B,by rw [←be,e]; rfl⟩
  let v : EscapeSite d n := ⟨Q,u.h,u.v+off,hlow,by omega,qLen,qStable,qChain,qStart⟩
  let t := (WidthAnchorRun.emptyChart v).advancedSite 0
  have tBound : EntriesBounded t.pre := (WidthAnchorRun.emptyChart v).advanced_site_bound qBound 0
  have shA : A.map (mapRow (sh u.v off))=v.widthAnchorBody [] := gap_three_body_shift u v rfl rfl
  have tShape : Q++v.widthAnchorBody []=t.pre := by
    simp only [t,WidthAnchorRun.advancedSite,WidthAnchorRun.input,WidthAnchorRun.body,WidthAnchorRun.anchors,
      WidthAnchorRun.emptyChart,templateBlocks,List.append_nil,v]
  have C := E_suffix U (by omega : 3≤u.v) pn SB (P.length+1) (m+1)
  change E (P++[nodeRow u.v (P.length+1)]) (m+1)=
    some (u.pre++L.blocks u.v (2^(m+1))) at C
  rw [←re,Layout.blocks,←List.append_assoc] at C
  change E (P++[nodeRow u.v (P.length+1)]) (m+1)=
    some (Q++S.map (mapRow (sh u.v (u.v+S.length*r-u.v)))) at C
  rw [Nat.add_sub_cancel_left,show S.length*r=off from rfl,
    show S.map (mapRow (sh u.v off))=A.map (mapRow (sh u.v off))++T.map (mapRow (sh u.v off)) from List.map_append,
    ←List.append_assoc,shA,tShape] at C
  dsimp only
  rw [pEq,show ((WidthAnchorRun.emptyChart u).advancedSite 0).h=u.v from rfl,wt]
  exact ⟨t,tBound,⟨v,qBound,uh,rfl⟩,rfl,by
    change u.v+off+3+0=u.v+3+0+off
    omega,C⟩

theorem gapThreeCapped_controlledCopyInvariant {d n : ℕ} (a : ℕ) :
    ControlledCopyInvariant (fun s : EscapeSite d n=>s.GapThreeCappedAt a) := by
  intro s cap _ T _ st bd m
  exact s.replicate_gap_three_tail cap T st bd m

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.gapThreeCapped_controlledCopyInvariant
