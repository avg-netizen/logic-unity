import LogicUnity.Lanes.AstraA6.OlderPairPeel

/-! The terminal pair present in the actual BO older exits survives
every final stem peel, because it is in the copied suffix rather
than in the fixed external part of the chart. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem EscapeSite.olderStemCut_injective {d n : ℕ} (k : ℕ) :
    Function.Injective (fun s : EscapeSite d n=>s.olderStemCut k) := by
  intro s t E
  have L := congrArg List.length E
  simp only [EscapeSite.olderStemCut,List.length_append,List.length_singleton,
    s.olderStems_len,t.olderStems_len] at L
  have V : s.v=t.v := by omega
  have H := congrArg List.getLast? E
  have dhs : s.h≠0 := by have := s.dh; omega
  have dht : t.h≠0 := by have := t.dh; omega
  simp only [EscapeSite.olderStemCut,List.getLast?_append,List.getLast?_singleton,Option.some_or,
    nodeRow,if_neg dhs,if_neg dht,Option.some.injEq,Prod.mk.injEq,List.cons.injEq] at H
  have h : s.h=t.h := by tauto
  have T := congrArg List.dropLast E
  simp only [EscapeSite.olderStemCut,List.dropLast_concat,EscapeSite.olderStems,h,V] at T
  have P : s.pre=t.pre := List.append_cancel_right T
  cases s
  cases t
  simp_all

private theorem anchor_zero_literal {d n : ℕ} (s : EscapeSite d n) :
    s.anchorInput 0=s.pre++[escapeLink d s.h s.v,escapeAnchor s.h s.v (s.v+1)] := by
  rw [s.anchorInput_split]
  simp [EscapeSite.anchorPrefix,templateBlocks,templateBlock,List.append_assoc]

theorem EscapeSite.pairLinkAdvance_snoc_zero {d n : ℕ} (s : EscapeSite d n) (j : ℕ) :
    (s.pairLinkAdvance 0 (j+1)).pre=(s.pairLinkAdvance 0 j).anchorInput 0 := by
  rw [anchor_zero_literal]
  simp only [EscapeSite.pairLinkAdvance,Layout.blocks,←List.append_assoc]
  rfl

def EscapeSite.PairCapped {d n : ℕ} (s : EscapeSite d n) : Prop :=
  ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ s.h=u.h ∧ s.pre=u.anchorInput 0

theorem EscapeSite.pairLinkAdvance_pairCapped {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {j : ℕ} (jp : 0<j) :
    (s.pairLinkAdvance 0 j).PairCapped := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt jp)
  subst j
  exact ⟨s.pairLinkAdvance 0 i,s.pairLinkAdvance_entry_ceiling _ _ B,rfl,s.pairLinkAdvance_snoc_zero i⟩

theorem EscapeSite.older_stems_moves {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    moves n (s.olderStems (k+1))=some (s.olderStemCut k) := by
  have ch : TerminalOwnerChain (s.olderStems k) d n := s.chain.append _
  rw [s.olderStems_succ,EscapeSite.olderStemCut,s.olderStems_len]
  simpa only [nodeRow,if_neg (by have := s.dh; omega : s.h≠0)] using
    ch.normalize (a:=s.h) (j:=s.v+k) (s.olderStems_stable k)

theorem EscapeSite.olderStemStep_preserves_pair {d n : ℕ} {s t : EscapeSite d n}
    (B : EntriesBounded s.pre) (pc : s.PairCapped) {k m : ℕ} (q : s.OlderStemStep k m t) :
    t.PairCapped := by
  obtain ⟨u,bu,hu,H⟩ := pc
  let T := [escapeLink d u.h u.v,escapeAnchor u.h u.v (u.v+1)]
  let F := fixedStemRows [d,d+1,d+2,s.h] 3 s.v (k+1)
  have pre : s.pre=u.pre++T := H.trans (anchor_zero_literal u)
  have V : s.v=u.v+2 := by
    have L := congrArg List.length pre
    have su := s.size
    have uu := u.size
    simp only [T,List.length_append,List.length_cons,List.length_nil] at L
    omega
  have full : s.olderStems (k+1)=u.pre++(T++F) := by
    simp only [EscapeSite.olderStems,pre,List.append_assoc,F]
  have stab : Stable (u.pre++(T++F)) := full ▸ s.olderStems_stable _
  have cap : EntriesBounded (u.pre++(T++F)) := full ▸ s.olderStems_entries B _
  let off := ((u.pre++(T++F)).length-(u.h-1))*(2^(m+1)-1)
  obtain ⟨v,bv,hv,vv,copy⟩ := u.replicate_older_tail bu (T++F) stab cap m
  change v.h=u.h+off at hv
  change v.v=u.v+off at vv
  change E ((u.pre++(T++F))++[nodeRow u.h ((u.pre++(T++F)).length+1)]) (m+1)=
    some (v.pre++(T++F).map (mapRow (sh u.h off))) at copy
  let z := v.pairLinkAdvance 0 1
  have zpre : z.pre=v.anchorInput 0 := by rw [anchor_zero_literal]; rfl
  have zV : z.v=v.v+2 := rfl
  have zh : z.h=v.h := rfl
  have shifted : v.pre++(T++F).map (mapRow (sh u.h off))=z.olderStems (k+1) := by
    rw [List.map_append,←List.append_assoc,show T.map (mapRow (sh u.h off))=
        [escapeLink d v.h v.v,escapeAnchor v.h v.v (v.v+1)] by
          rw [hv,vv]; exact pair_tail_shift u off,
      ←anchor_zero_literal v,←zpre]
    have FD : F=fixedStemRows [d,d+1,d+2,u.h] 3 (u.v+2) (k+1) := by simp only [F,hu,V]
    rw [FD,shifted_older_stems u.dh (by have := u.hv; omega)]
    rw [EscapeSite.olderStems,zh,zV,hv,vv,show u.v+2+off=u.v+off+2 by omega]
  rw [←full,shifted,←hu] at copy
  change E (s.olderStemCut (k+1)) (m+1)=some (z.olderStems (k+1)) at copy
  obtain ⟨_,x,Ex,Mx⟩ := q
  have xx : x=z.olderStems (k+1) := Option.some.inj (Ex.symm.trans copy)
  rw [xx,z.older_stems_moves] at Mx
  have eq : z=t := (EscapeSite.olderStemCut_injective k) (Option.some.inj Mx)
  exact eq ▸ ⟨v,bv,zh,zpre⟩

theorem EscapeSite.olderStemLeaves_pair_capped {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (p : s.PairCapped) {k : ℕ} {t : EscapeSite d n}
    (mem : t∈s.olderStemLeaves k) : t.PairCapped := by
  induction k generalizing s with
  | zero =>
    obtain rfl : t=s := mem
    exact p
  | succ k ih =>
    obtain ⟨m,u,step,leaf⟩ := mem
    exact ih u step.1 (EscapeSite.olderStemStep_preserves_pair B p step) leaf

theorem EscapeSite.olderStemStep_core_width {d n : ℕ} {s t : EscapeSite d n}
    (B : EntriesBounded s.pre) {k m : ℕ} (step : s.OlderStemStep k m t) :
    t.v-t.h=s.v-s.h := by
  obtain ⟨Q,_,_,_,⟨z,_,hz,vz,P⟩,q,E,M,_⟩ := s.normalized_older_stem_child_recursive B k m
  obtain ⟨_,r,Er,Mr⟩ := step
  have e : r=q := Option.some.inj (Er.symm.trans E)
  have Z : moves n q=some (z.olderStemCut k) := by
    simpa only [EscapeSite.olderStemCut,←hz,←P] using M
  rw [e,Z] at Mr
  have eq : z=t := (EscapeSite.olderStemCut_injective k) (Option.some.inj Mr)
  rw [←eq,hz,vz,Nat.add_sub_add_right]

theorem EscapeSite.olderStemLeaves_core_width {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {k : ℕ} {t : EscapeSite d n}
    (mem : t∈s.olderStemLeaves k) : t.v-t.h=s.v-s.h := by
  induction k generalizing s with
  | zero =>
    obtain rfl : t=s := mem
    rfl
  | succ k ih =>
    obtain ⟨m,u,step,leaf⟩ := mem
    exact (ih u step.1 leaf).trans (EscapeSite.olderStemStep_core_width B step)

theorem EscapeSite.pairCapped_zero_stem_step {d n : ℕ} (s : EscapeSite d n)
    (pc : s.PairCapped) (m : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧
      (v.v-v.h)+2=s.v-s.h ∧
      E (s.olderStemCut 0) (m+1)=some (v.anchorInput 0) ∧
      moves (n+1) (v.anchorInput 0)=some v.anchorTerminal := by
  obtain ⟨u,bu,hu,H⟩ := pc
  have pre := H.trans (anchor_zero_literal u)
  have vs : s.v=u.v+2 := by
    have L := congrArg List.length pre
    have su := s.size
    have uu := u.size
    simp only [List.length_append,List.length_cons,List.length_nil] at L
    omega
  obtain ⟨v,bv,hv,vv,copy⟩ := u.older_pair_copy bu m
  have width : (v.v-v.h)+2=s.v-s.h := by
    rw [hv,vv,vs,hu,Nat.add_sub_add_right]
    have := u.hv
    omega
  refine ⟨v,bv,width,?_,?_⟩
  · simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,H,hu] using copy
  · simpa only [Nat.zero_add,EscapeSite.afterAnchor] using v.moves_anchor_normalized 0

theorem EscapeSite.pairLinkReturn_pair_capped_leaves {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (z : ℕ) {p : Pat} (mem : p∈s.pairLinkReturns z) :
    ∃ (t : EscapeSite d n) (k : ℕ), EntriesBounded t.pre ∧ t.h=s.h ∧
      p=t.olderStemCut (k+1) ∧
      ∀ u∈t.olderStemLeaves (k+1), u.PairCapped ∧ u.v-u.h=t.v-t.h := by
  induction z generalizing s p with
  | zero=>
    obtain ⟨i,j,rfl⟩ := mem
    let t := s.pairLinkAdvance 0 (2^(i+1)-1)
    let k := (2:ℕ)^(j+1)-2
    have jpow : 2≤(2:ℕ)^(j+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^j := by positivity
      omega
    have K : k+1=2^(j+1)-1 := by dsimp [k]; omega
    have E : t.linkReturn (j+1)=t.olderStemCut (k+1) := by
      rw [EscapeSite.olderStemCut,t.olderStems_len,K]
      rfl
    have bt := s.pairLinkAdvance_entry_ceiling 0 (2^(i+1)-1) B
    have ipos : 0<2^(i+1)-1 := by
      rw [pow_succ]
      have : 0<(2:ℕ)^i := by positivity
      omega
    have C := s.pairLinkAdvance_pairCapped B ipos
    exact ⟨t,k,bt,rfl,E,fun u hu=>⟨t.olderStemLeaves_pair_capped bt C hu,
      t.olderStemLeaves_core_width bt hu⟩⟩
  | succ z ih=>
    obtain ⟨i,hi⟩ := mem
    exact ih _ (s.pairLinkAdvance_entry_ceiling _ _ B) hi

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.pairCapped_zero_stem_step
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.pairLinkReturn_pair_capped_leaves
