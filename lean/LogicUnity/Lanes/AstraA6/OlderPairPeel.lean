import LogicUnity.Lanes.AstraA6.OlderStemDescent

/-! Retain an arbitrary stable suffix tail as a named object in the
last copy. In particular a terminal link/anchor pair survives
translation and can be normalized without an invented rank rule. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem EscapeSite.replicate_older_tail {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (T : Pat)
    (pt : Stable (s.pre++T)) (bt : EntriesBounded (s.pre++T)) (m : ℕ) :
    let P := s.pre++T
    let width := P.length-(s.h-1)
    let off := width*(2^(m+1)-1)
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=s.h+off ∧ t.v=s.v+off ∧
      E (P++[nodeRow s.h (P.length+1)]) (m+1)=some (t.pre++T.map (mapRow (sh s.h off))) := by
  let P := s.pre++T
  let U := P.take (s.h-1)
  let C := s.pre.drop (s.h-1)
  let S := P.drop (s.h-1)
  let W := S.length
  let r := (2:ℕ)^(m+1)-1
  let off := W*r
  have dh := s.dh
  have hv := s.hv
  have len := s.size
  have low : 2≤(2:ℕ)^(m+1) := by
    rw [pow_succ]
    have : 0<(2:ℕ)^m := by positivity
    omega
  have rp : 0<r := by dsimp [r]; omega
  have re : r+1=2^(m+1) := by dsimp [r]; omega
  have hp : s.h-1≤s.pre.length := by omega
  have Pn : s.h≤P.length := by simp [P]; omega
  have Ulen : U.length+1=s.h := by simp [U,min_eq_left (by omega : s.h-1≤P.length)]; omega
  have uC : U++C=s.pre := by
    change P.take (s.h-1)++C=s.pre
    rw [show P.take (s.h-1)=s.pre.take (s.h-1) from List.take_append_of_le_length hp]
    exact List.take_append_drop _ _
  have uS : U++S=P := List.take_append_drop _ _
  have sC : S=C++T := List.drop_append_of_le_length hp
  have bn : 0<S.length := by simp [S]; omega
  have bd : ∀ z∈S, ∀ x∈z.1, x≤s.h+S.length := by
    intro z hz x hx
    have H := bt z (List.mem_of_mem_drop hz) x hx
    change x≤P.length+1 at H
    have L := congrArg List.length uS
    simp only [List.length_append] at L
    omega
  let L := suffixLayout s.h S bn bd
  let D := L.blocks s.h r
  let Q := (U++D)++C.map (mapRow (sh s.h off))
  have dLen : D.length=off := L.blocks_len le_rfl _
  have P0 : ∃ R, P=([0,1,2],1)::R := by
    obtain ⟨R,e⟩ := s.starts
    exact ⟨R++T,by rw [show P=s.pre++T from rfl,e]; rfl⟩
  obtain ⟨i,ri⟩ : ∃ i, r=i+1 := ⟨r-1,by omega⟩
  have loc : LocallyStable (U++D) := by
    change LocallyStable (U++L.blocks s.h r)
    rw [ri]
    exact positive_blocks_local Ulen bn bd (uS.symm ▸ locally_of_stable_first pt P0) _
  have bounds : EntriesBounded (U++D) := by
    change EntriesBounded (U++L.blocks s.h r)
    rw [ri]
    exact positive_blocks_entries bn bd (uS.symm ▸ bt) _
  have Qs : Stable Q := by
    apply stable_of_local
    change LocallyStable ((U++D)++C.map (mapRow (sh s.h off)))
    rw [←dLen]
    exact certify_shift_append Ulen loc (uC.symm ▸ locally_of_stable_first s.stable s.starts)
  have Qb : EntriesBounded Q := by
    change EntriesBounded ((U++D)++C.map (mapRow (sh s.h off)))
    rw [←dLen]
    exact entries_shift_append bounds (uC.symm ▸ B)
  have Qlen : Q.length+1=s.v+off := by
    have e := congrArg List.length uC
    simp only [List.length_append] at e
    simp only [Q,List.length_append,List.length_map,dLen]
    omega
  have preP : P<+:U++D := by
    change P<+:U++L.blocks s.h r
    rw [ri,←uS]
    exact copied_stem_first_block _ _ _
  have keeps : s.pre<+:Q :=
    ((List.prefix_append s.pre T).trans preP).trans (List.prefix_append ..)
  obtain ⟨rest,e⟩ := keeps
  have ch : TerminalOwnerChain Q d n := e.symm ▸ s.chain.append rest
  have starts : ∃ R, Q=([0,1,2],1)::R := by
    obtain ⟨R,E⟩ := s.starts
    exact ⟨R++rest,by rw [←e,E]; rfl⟩
  let t : EscapeSite d n := ⟨Q,s.h+off,s.v+off,by omega,by omega,Qlen,Qs,ch,starts⟩
  have shift : U++L.blocks s.h (2^(m+1))=Q++T.map (mapRow (sh s.h off)) := by
    rw [←re,Layout.blocks,←List.append_assoc]
    change (U++D)++S.map (mapRow (sh s.h (s.h+S.length*r-s.h)))=_
    rw [Nat.add_sub_cancel_left]
    change (U++D)++S.map (mapRow (sh s.h off))=_
    rw [sC,List.map_append,←List.append_assoc]
  have E := E_suffix Ulen (by omega : 3≤s.h) bn bd (P.length+1) (m+1)
  rw [uS,shift] at E
  have Woff : off=(P.length-(s.h-1))*(2^(m+1)-1) := by simp [off,W,S,r]
  dsimp only
  rw [←show P=s.pre++T from rfl,←Woff]
  exact ⟨t,Qb,rfl,rfl,E⟩

private theorem anchorInput_zero_literal {d n : ℕ} (s : EscapeSite d n) :
    s.anchorInput 0=s.pre++[escapeLink d s.h s.v,escapeAnchor s.h s.v (s.v+1)] := by
  rw [s.anchorInput_split]
  simp [EscapeSite.anchorPrefix,templateBlocks,templateBlock,templateRows,List.append_assoc]

theorem pair_tail_shift {d n : ℕ} (s : EscapeSite d n) (off : ℕ) :
    ([escapeLink d s.h s.v,escapeAnchor s.h s.v (s.v+1)] : Pat).map
      (mapRow (sh s.h off)) =
      [escapeLink d (s.h+off) (s.v+off),escapeAnchor (s.h+off) (s.v+off) (s.v+off+1)] := by
  have dh := s.dh
  have hv := s.hv
  simp only [escapeLink,escapeAnchor,List.map_cons,List.map_nil,mapRow,sh,lt_irrefl,if_false,
    if_pos (by omega : d<s.h),if_pos (by omega : d+1<s.h),if_pos (by omega : d+2<s.h),
    if_neg (by omega : ¬s.v<s.h),if_neg (by omega : ¬s.v+1<s.h),
    if_neg (by omega : ¬s.v+1+1<s.h),
    show s.v+1+off=s.v+off+1 by omega,show s.v+1+1+off=s.v+off+1+1 by omega]

/-- When the zero-stem core ends in a literal link/anchor pair,
its next positive older copy is the anchor input at a translated site. -/
theorem EscapeSite.older_pair_copy {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (m : ℕ) :
    let P := s.anchorInput 0
    let off := (P.length-(s.h-1))*(2^(m+1)-1)
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=s.h+off ∧ t.v=s.v+off ∧
      E (P++[nodeRow s.h (P.length+1)]) (m+1)=some (t.anchorInput 0) := by
  have E := anchorInput_zero_literal s
  let T := [escapeLink d s.h s.v,escapeAnchor s.h s.v (s.v+1)]
  have P : s.anchorInput 0=s.pre++T := E
  have S : Stable (s.anchorInput 0) := by
    change Stable (s.anchorPrefix 1)
    exact s.anchorPrefix_stable 1
  have H := s.replicate_older_tail B T (P ▸ S) ?_ m
  · rw [P]
    obtain ⟨t,bt,ht,vt,e⟩ := H
    refine ⟨t,bt,ht,vt,?_⟩
    rw [anchorInput_zero_literal t,ht,vt]
    simpa only [T,pair_tail_shift] using e
  · have B' : EntriesBounded (s.advanceAnchor 1).pre := s.advanceAnchor_endBound 1 B
    change EntriesBounded (s.anchorInput 0) at B'
    exact P ▸ B'

theorem EscapeSite.older_pair_return_case {d n : ℕ} (s : EscapeSite d n) :
    Raw.case (s.anchorInput 0++[nodeRow s.h ((s.anchorInput 0).length+1)])=.limit := by
  have T := (s.pairLinkAdvance 0 1).olderStemCut_case 0
  have E : (s.pairLinkAdvance 0 1).pre=s.anchorInput 0 := by
    rw [anchorInput_zero_literal]
    rfl
  simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,
    show (s.pairLinkAdvance 0 1).h=s.h from rfl,E] using T

/-- At a zero-stem core ending in a pair, the intermediate anchor
normalization and its following owner-root limit can also be removed
from the ranking obligation. -/
theorem EscapeSite.older_pair_rank_iff_link_returns {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) :
    let P := s.anchorInput 0
    let p := P++[nodeRow s.h (P.length+1)]
    (∃ α, HasRankRaw p α) ↔
      ∀ m : ℕ, ∃ t : EscapeSite d n, EntriesBounded t.pre ∧
        E p (m+1)=some (t.anchorInput 0) ∧
        ∀ j : ℕ, ∃ α, HasRankRaw (t.linkReturn (j+1)) α := by
  dsimp only
  have cas := s.older_pair_return_case
  have normal (t : EscapeSite d n) :
      moves (n+1) (t.anchorInput 0)=some t.anchorTerminal := by
    simpa only [Nat.zero_add,EscapeSite.afterAnchor] using t.moves_anchor_normalized 0
  constructor
  · rintro ⟨a,r⟩ m
    obtain ⟨t,bt,_,_,E⟩ := s.older_pair_copy B m
    obtain ⟨β,_,rβ⟩ := below_E m cas E r
    obtain ⟨f,rs,_⟩ := t.linkReturn_rank.mp ((moves_rank_iff (normal t)).mp rβ)
    exact ⟨t,bt,E,fun j=>⟨f j,rs j⟩⟩
  · intro H
    have K (m : ℕ) : ∃ t : EscapeSite d n, ∃ a,
        E (s.anchorInput 0++[nodeRow s.h ((s.anchorInput 0).length+1)]) (m+1)=
          some (t.anchorInput 0) ∧ HasRankRaw (t.anchorInput 0) a := by
      obtain ⟨t,_,E,rs⟩ := H m
      choose f rf using rs
      exact ⟨t,_,E,(moves_rank_iff (normal t)).mpr
        (t.linkReturn_rank.mpr ⟨f,rf,rfl⟩)⟩
    choose t f K using K
    exact ⟨_,HasRankRaw.lim f _ cas (fun m=>(K m).1) (fun m=>(K m).2)⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.older_pair_copy
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.older_pair_rank_iff_link_returns
