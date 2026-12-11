import LogicUnity.Lanes.AstraA6.OlderPairStack

/-! When the older suffix ends in a whole pair plus internal stems,
normalizing the copied last row moves to the internal pivot of the
final block. The existing pair/link reduction then resumes there. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem pairLinkRows_shift_at_older_owner {d n : ℕ} (s : EscapeSite d n) (off r : ℕ) :
    (pairLinkRows d s.h s.v r).map (mapRow (sh s.h off))=
      pairLinkRows d (s.h+off) (s.v+off) r := by
  have P := pair_tail_shift s off
  have dh := s.dh
  have hv := s.hv
  have S : (fixedStemRows [d,d+1,d+2,s.v] 3 (s.v+2) r).map (mapRow (sh s.h off))=
      fixedStemRows [d,d+1,d+2,s.v+off] 3 (s.v+off+2) r := by
    induction r with
    | zero=>rfl
    | succ r ih=>
      simp only [fixedStemRows,List.map_append,List.map_singleton,ih,mapRow,List.map_cons,List.map_nil,
        sh,if_pos (by omega : d<s.h),if_pos (by omega : d+1<s.h),if_pos (by omega : d+2<s.h),
        if_neg (by omega : ¬s.v<s.h),if_neg (by omega : ¬s.v+2+r<s.h),
        if_neg (by omega : ¬s.v+2+r+1<s.h),
        show s.v+2+r+off=s.v+off+2+r by omega,show s.v+2+r+1+off=s.v+off+2+r+1 by omega]
  simp only [pairLinkRows,List.map_append,P,S]

theorem EscapeSite.single_pairLinkAdvance_pre {d n : ℕ} (s : EscapeSite d n) (r : ℕ) :
    (s.pairLinkAdvance r 1).pre=s.pre++pairLinkRows d s.h s.v r := rfl

theorem EscapeSite.mixed_pair_stem_moves {d n : ℕ} (s : EscapeSite d n) (r : ℕ) :
    moves n (s.pre++pairLinkRows d s.h s.v (r+1))=some (s.pairLinkCut r) := by
  let P := s.pre++pairLinkRows d s.h s.v r
  have PS : Stable P := (s.pairLinkAdvance r 1).stable
  have ch : TerminalOwnerChain P d n := s.chain.append _
  have n0 : s.v≠0 := by have := s.hv; omega
  have M := ch.normalize (a:=s.v) (j:=s.v+2+r) PS
  simpa only [pairLinkRows,fixedStemRows,List.append_assoc,List.cons_append,List.nil_append,
    EscapeSite.pairLinkCut,P,nodeRow,if_neg n0] using M

def EscapeSite.olderMixedCut {d n : ℕ} (s : EscapeSite d n) (r : ℕ) : Pat :=
  let P := s.pre++pairLinkRows d s.h s.v r
  P++[nodeRow s.h (P.length+1)]

theorem EscapeSite.olderMixedCut_case {d n : ℕ} (s : EscapeSite d n) (r : ℕ) :
    Raw.case (s.olderMixedCut r)=.limit := by
  simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,
    s.single_pairLinkAdvance_pre r,show (s.pairLinkAdvance r 1).h=s.h by rfl,EscapeSite.olderMixedCut]
    using (s.pairLinkAdvance r 1).olderStemCut_case 0

theorem EscapeSite.olderMixedCut_child {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (r m : ℕ) :
    let W := (s.pre++pairLinkRows d s.h s.v (r+1)).length-(s.h-1)
    let off := W*(2^(m+1)-1)
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=s.h+off ∧ t.v=s.v+off ∧
      ∃ q, E (s.olderMixedCut (r+1)) (m+1)=some q ∧ moves n q=some (t.pairLinkCut r) := by
  let T := pairLinkRows d s.h s.v (r+1)
  have ST : Stable (s.pre++T) := (s.pairLinkAdvance (r+1) 1).stable
  have BP : EntriesBounded (s.pre++T) := s.pairLinkAdvance_entry_ceiling (r+1) 1 B
  obtain ⟨t,bt,ht,vt,E⟩ := s.replicate_older_tail B T ST BP m
  let off := ((s.pre++T).length-(s.h-1))*(2^(m+1)-1)
  change t.h=s.h+off at ht
  change t.v=s.v+off at vt
  have map : T.map (mapRow (sh s.h off))=pairLinkRows d t.h t.v (r+1) := by
    rw [ht,vt]
    exact pairLinkRows_shift_at_older_owner s off _
  change Raw.E (s.olderMixedCut (r+1)) (m+1)=
    some (t.pre++T.map (mapRow (sh s.h off))) at E
  rw [map] at E
  exact ⟨t,bt,ht,vt,_,E,t.mixed_pair_stem_moves r⟩

theorem EscapeSite.olderMixedCut_rank_iff_earlier_returns {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (r : ℕ) :
    (∃ α, HasRankRaw (s.olderMixedCut (r+1)) α) ↔
      ∀ m : ℕ, ∃ (t : EscapeSite d n) (q : Pat), EntriesBounded t.pre ∧
        E (s.olderMixedCut (r+1)) (m+1)=some q ∧ moves n q=some (t.pairLinkCut r) ∧
        ∀ p∈t.pairLinkReturns r, ∃ α, HasRankRaw p α := by
  classical
  have C := s.olderMixedCut_case (r+1)
  constructor
  · rintro ⟨α,hr⟩ m
    obtain ⟨t,bt,_,_,q,E,M⟩ := s.olderMixedCut_child B r m
    obtain ⟨β,_,rank⟩ := below_E m C E hr
    exact ⟨t,q,bt,E,M,(t.pairLink_rank_iff_older_returns r).mp ⟨β,(moves_rank_iff M).mp rank⟩⟩
  · intro all
    have H (m : ℕ) : ∃ q α, E (s.olderMixedCut (r+1)) (m+1)=some q ∧ HasRankRaw q α := by
      obtain ⟨t,q,_,E,M,R⟩ := all m
      obtain ⟨α,r⟩ := (t.pairLink_rank_iff_older_returns r).mpr R
      exact ⟨q,α,E,(moves_rank_iff M).mpr r⟩
    choose q a H using H
    exact ⟨_,HasRankRaw.lim a q C (fun m=>(H m).1) (fun m=>(H m).2)⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.olderMixedCut_rank_iff_earlier_returns
