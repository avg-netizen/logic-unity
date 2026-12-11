import LogicUnity.Lanes.AstraA6.OlderPairCores

/-! Literal terminal pair stacks with the same older owner address.
These survive a suffix copy as a whole, including every earlier pair. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def olderPairRows (d h v : ℕ) : ℕ→Pat
  | 0=>[]
  | k+1=>olderPairRows d h v k++
    [escapeLink d h (v+2*k),escapeAnchor h (v+2*k) (v+2*k+1)]

theorem EscapeSite.pairLinkAdvance_zero_rows {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    (s.pairLinkAdvance 0 k).pre=s.pre++olderPairRows d s.h s.v k := by
  induction k with
  | zero=>simp [EscapeSite.pairLinkAdvance,Layout.blocks,olderPairRows]
  | succ k ih=>
    rw [s.pairLinkAdvance_snoc_zero, (s.pairLinkAdvance 0 k).anchorInput_split]
    have Z (t : EscapeSite d n) : t.anchorPrefix 0=t.pre++[escapeLink d t.h t.v] := by
      simp [EscapeSite.anchorPrefix,templateBlocks]
    rw [Z,ih,olderPairRows]
    simp only [EscapeSite.pairLinkAdvance,Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append]

theorem olderPairRows_shift_at_owner {d n : ℕ} (s : EscapeSite d n) (off k : ℕ) :
    (olderPairRows d s.h s.v k).map (mapRow (sh s.h off))=
      olderPairRows d (s.h+off) (s.v+off) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [olderPairRows,olderPairRows,List.map_append,ih]
    congr 1
    have H := pair_tail_shift (s.pairLinkAdvance 0 k) off
    simpa only [EscapeSite.pairLinkAdvance,Nat.add_zero,
      show s.v+2*k+off=s.v+off+2*k by omega] using H

def EscapeSite.PairStack {d n : ℕ} (s : EscapeSite d n) (j : ℕ) : Prop :=
  ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ s.h=u.h ∧
    s.pre=(u.pairLinkAdvance 0 j).pre

theorem EscapeSite.pairLinkAdvance_pairStack {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (j : ℕ) : (s.pairLinkAdvance 0 j).PairStack j :=
  ⟨s,B,rfl,rfl⟩

theorem EscapeSite.olderStemStep_preserves_pair_stack {d n : ℕ} {s t : EscapeSite d n}
    (B : EntriesBounded s.pre) {j : ℕ} (ps : s.PairStack j) {k m : ℕ} (q : s.OlderStemStep k m t) :
    t.PairStack j := by
  obtain ⟨u,bu,hu,H⟩ := ps
  let T := olderPairRows d u.h u.v j
  let F := fixedStemRows [d,d+1,d+2,s.h] 3 s.v (k+1)
  have pre : s.pre=u.pre++T := H.trans (u.pairLinkAdvance_zero_rows j)
  have V : s.v=u.v+2*j := by
    have L := (congrArg List.length H)
    have su := s.size
    have uu := (u.pairLinkAdvance 0 j).size
    change (u.pairLinkAdvance 0 j).pre.length+1=u.v+2*j at uu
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
  let z := v.pairLinkAdvance 0 j
  have zpre : z.pre=v.pre++olderPairRows d v.h v.v j := v.pairLinkAdvance_zero_rows j
  have zV : z.v=v.v+2*j := rfl
  have zh : z.h=v.h := rfl
  have shifted : v.pre++(T++F).map (mapRow (sh u.h off))=z.olderStems (k+1) := by
    rw [List.map_append,←List.append_assoc,show T.map (mapRow (sh u.h off))=
        olderPairRows d v.h v.v j by rw [hv,vv]; exact olderPairRows_shift_at_owner u off j,
      ←zpre]
    have FD : F=fixedStemRows [d,d+1,d+2,u.h] 3 (u.v+2*j) (k+1) := by simp only [F,hu,V]
    rw [FD,shifted_older_stems u.dh (by have := u.hv; omega)]
    rw [EscapeSite.olderStems,zh,zV,hv,vv,show u.v+2*j+off=u.v+off+2*j by omega]
  rw [←full,shifted,←hu] at copy
  change E (s.olderStemCut (k+1)) (m+1)=some (z.olderStems (k+1)) at copy
  obtain ⟨_,x,Ex,Mx⟩ := q
  have xx : x=z.olderStems (k+1) := Option.some.inj (Ex.symm.trans copy)
  rw [xx,z.older_stems_moves] at Mx
  have eq : z=t := (EscapeSite.olderStemCut_injective k) (Option.some.inj Mx)
  exact eq ▸ ⟨v,bv,zh,rfl⟩

theorem EscapeSite.olderStemLeaves_pair_stack {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {j : ℕ} (p : s.PairStack j) {k : ℕ} {t : EscapeSite d n}
    (mem : t∈s.olderStemLeaves k) : t.PairStack j := by
  induction k generalizing s with
  | zero =>
    obtain rfl : t=s := mem
    exact p
  | succ k ih =>
    obtain ⟨m,u,step,leaf⟩ := mem
    exact ih u step.1 (EscapeSite.olderStemStep_preserves_pair_stack B p step) leaf

theorem EscapeSite.older_pair_stack_copy {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (j m : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧
      E ((s.pairLinkAdvance 0 (j+1)).olderStemCut 0) (m+1)=
        some ((v.pairLinkAdvance 0 j).anchorInput 0) := by
  let T := olderPairRows d s.h s.v (j+1)
  let P := (s.pairLinkAdvance 0 (j+1)).pre
  have J : P=s.pre++T := s.pairLinkAdvance_zero_rows _
  have BS : EntriesBounded P := s.pairLinkAdvance_entry_ceiling _ _ B
  have ST : Stable P := (s.pairLinkAdvance 0 (j+1)).stable
  obtain ⟨v,bv,hv,vv,copy⟩ := s.replicate_older_tail B T (J▸ST) (J▸BS) m
  let off := ((s.pre++T).length-(s.h-1))*(2^(m+1)-1)
  change v.h=s.h+off at hv
  change v.v=s.v+off at vv
  change E ((s.pre++T)++[nodeRow s.h ((s.pre++T).length+1)]) (m+1)=
    some (v.pre++T.map (mapRow (sh s.h off))) at copy
  have M : T.map (mapRow (sh s.h off))=olderPairRows d v.h v.v (j+1) := by
    rw [hv,vv]
    exact olderPairRows_shift_at_owner s off _
  rw [←J,M,←v.pairLinkAdvance_zero_rows, v.pairLinkAdvance_snoc_zero] at copy
  exact ⟨v,bv,by
    simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,
      show (s.pairLinkAdvance 0 (j+1)).h=s.h by rfl,P] using copy⟩

theorem EscapeSite.linkReturn_eq_stemCut {d n : ℕ} (s : EscapeSite d n) (m : ℕ) :
    s.linkReturn m=s.olderStemCut (2^m-1) := by
  rw [EscapeSite.olderStemCut,s.olderStems_len]
  rfl

/-- One layer of the pair-stack ranking problem. The two positive choices
return to a stack with exactly one fewer final pairs, after the finite
link-stem tree of the second choice has been traversed. -/
theorem EscapeSite.older_pair_stack_rank_iff_shorter_cores {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (j : ℕ) :
    let p := (s.pairLinkAdvance 0 (j+1)).olderStemCut 0
    (∃ α, HasRankRaw p α) ↔
      ∀ m : ℕ, ∃ v : EscapeSite d n, EntriesBounded v.pre ∧
        E p (m+1)=some ((v.pairLinkAdvance 0 j).anchorInput 0) ∧
        ∀ i : ℕ, ∀ w∈(v.pairLinkAdvance 0 j).olderStemLeaves (2^(i+1)-1),
          ∃ α, HasRankRaw (w.olderStemCut 0) α := by
  dsimp only
  let p := (s.pairLinkAdvance 0 (j+1)).olderStemCut 0
  have cas := (s.pairLinkAdvance 0 (j+1)).olderStemCut_case 0
  have normal (t : EscapeSite d n) :
      moves (n+1) (t.anchorInput 0)=some t.anchorTerminal := by
    simpa only [Nat.zero_add,EscapeSite.afterAnchor] using t.moves_anchor_normalized 0
  constructor
  · rintro ⟨a,r⟩ m
    obtain ⟨v,bv,E⟩ := s.older_pair_stack_copy B j m
    let t := v.pairLinkAdvance 0 j
    have bt := v.pairLinkAdvance_entry_ceiling 0 j bv
    obtain ⟨α,_,ra⟩ := below_E m cas E r
    obtain ⟨f,rf,_⟩ := t.linkReturn_rank.mp ((moves_rank_iff (normal t)).mp ra)
    refine ⟨v,bv,E,fun i=>?_⟩
    apply (t.olderStemCut_rank_iff_leaves bt (2^(i+1)-1)).mp
    exact ⟨f i,t.linkReturn_eq_stemCut (i+1) ▸ rf i⟩
  · intro all
    have K (m : ℕ) : ∃ v : EscapeSite d n, ∃ a,
        E p (m+1)=some ((v.pairLinkAdvance 0 j).anchorInput 0) ∧
          HasRankRaw ((v.pairLinkAdvance 0 j).anchorInput 0) a := by
      obtain ⟨v,bv,E,r⟩ := all m
      let t := v.pairLinkAdvance 0 j
      have bt := v.pairLinkAdvance_entry_ceiling 0 j bv
      have H (i : ℕ) : ∃ a, HasRankRaw (t.linkReturn (i+1)) a := by
        rw [t.linkReturn_eq_stemCut]
        exact (t.olderStemCut_rank_iff_leaves bt _).mpr (r i)
      choose f rf using H
      exact ⟨v,_,E,(moves_rank_iff (normal t)).mpr (t.linkReturn_rank.mpr ⟨f,rf,rfl⟩)⟩
    choose v f P using K
    exact ⟨_,HasRankRaw.lim f _ cas (fun m=>(P m).1) (fun m=>(P m).2)⟩

theorem EscapeSite.ext_pre_h {d n : ℕ} {s t : EscapeSite d n}
    (pre : s.pre=t.pre) (h : s.h=t.h) : s=t := by
  have V : s.v=t.v := by rw [←s.size,←t.size,pre]
  cases s
  cases t
  simp_all

theorem EscapeSite.pairStack_eq_advance {d n : ℕ} {s : EscapeSite d n} {j : ℕ}
    (p : s.PairStack j) :
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ s=t.pairLinkAdvance 0 j := by
  obtain ⟨t,b,h,e⟩ := p
  exact ⟨t,b,EscapeSite.ext_pre_h e h⟩

def EscapeSite.pairCoreLeaves {d n : ℕ} (s : EscapeSite d n) :
    ℕ→Set (EscapeSite d n)
  | 0=>{s}
  | j+1=>{z | ∃ (m i : ℕ) (v t : EscapeSite d n),
      EntriesBounded v.pre ∧ EntriesBounded t.pre ∧
      E ((s.pairLinkAdvance 0 (j+1)).olderStemCut 0) (m+1)=
        some ((v.pairLinkAdvance 0 j).anchorInput 0) ∧
      t.pairLinkAdvance 0 j∈(v.pairLinkAdvance 0 j).olderStemLeaves (2^(i+1)-1) ∧
      z∈t.pairCoreLeaves j}

/-- The outer recursion exhausts the original number of terminal pairs.
The variable-size tree of final stems is discharged separately at each
layer. Only bare earlier cores remain in the rank criterion. -/
theorem EscapeSite.pair_stack_rank_iff_core_leaves {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (j : ℕ) :
    (∃ α, HasRankRaw ((s.pairLinkAdvance 0 j).olderStemCut 0) α) ↔
      ∀ t∈s.pairCoreLeaves j, ∃ α, HasRankRaw (t.olderStemCut 0) α := by
  classical
  induction j generalizing s with
  | zero =>
    have e : s.pairLinkAdvance 0 0=s := by
      apply EscapeSite.ext_pre_h (s:=s.pairLinkAdvance 0 0) (t:=s) _ rfl
      simp only [EscapeSite.pairLinkAdvance_zero_rows,olderPairRows,List.append_nil]
    simp [EscapeSite.pairCoreLeaves,e]
  | succ j ih =>
    have cas := (s.pairLinkAdvance 0 (j+1)).olderStemCut_case 0
    have normal (t : EscapeSite d n) :
        moves (n+1) (t.anchorInput 0)=some t.anchorTerminal := by
      simpa only [Nat.zero_add,EscapeSite.afterAnchor] using t.moves_anchor_normalized 0
    constructor
    · intro R x hx
      obtain ⟨a,rank⟩ := R
      obtain ⟨m,i,v,t,bv,bt,E,mem,last⟩ := hx
      let u := v.pairLinkAdvance 0 j
      obtain ⟨b,_,r⟩ := below_E m cas E rank
      obtain ⟨f,rf,_⟩ := u.linkReturn_rank.mp ((moves_rank_iff (normal u)).mp r)
      have rc : HasRankRaw (u.olderStemCut (2^(i+1)-1)) (f i) := u.linkReturn_eq_stemCut _ ▸ rf i
      have ru := (u.olderStemCut_rank_iff_leaves (v.pairLinkAdvance_entry_ceiling _ _ bv) _).mp
        ⟨f i,rc⟩ (t.pairLinkAdvance 0 j) mem
      exact (ih t bt).mp ru x last
    · intro R
      apply (s.older_pair_stack_rank_iff_shorter_cores B j).mpr
      intro m
      obtain ⟨v,bv,E⟩ := s.older_pair_stack_copy B j m
      let u := v.pairLinkAdvance 0 j
      have Bu := v.pairLinkAdvance_entry_ceiling 0 j bv
      refine ⟨v,bv,E,fun i w mem=>?_⟩
      have stack := u.olderStemLeaves_pair_stack Bu (v.pairLinkAdvance_pairStack bv j) mem
      obtain ⟨t,bt,eq⟩ := w.pairStack_eq_advance stack
      rw [eq] at mem ⊢
      apply (ih t bt).mpr
      intro x hx
      exact R x ⟨m,i,v,t,bv,bt,E,mem,hx⟩

theorem EscapeSite.pairLinkReturn_rank_iff_earlier_pair_cores {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (z : ℕ) {p : Pat} (mem : p∈s.pairLinkReturns z) :
    ∃ (u : EscapeSite d n) (j k : ℕ), EntriesBounded u.pre ∧ u.h=s.h ∧
      p=(u.pairLinkAdvance 0 j).olderStemCut k ∧
      ((∃ α, HasRankRaw p α) ↔
        ∀ t∈(u.pairLinkAdvance 0 j).olderStemLeaves k,
          ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ t=v.pairLinkAdvance 0 j ∧
            ∀ x∈v.pairCoreLeaves j, ∃ α, HasRankRaw (x.olderStemCut 0) α) := by
  induction z generalizing s p with
  | zero=>
    obtain ⟨i,l,rfl⟩ := mem
    let j := (2:ℕ)^(i+1)-1
    let k := (2:ℕ)^(l+1)-1
    let t := s.pairLinkAdvance 0 j
    have bt := s.pairLinkAdvance_entry_ceiling 0 j B
    have E := t.linkReturn_eq_stemCut (l+1)
    refine ⟨s,j,k,B,rfl,E,?_⟩
    rw [E,t.olderStemCut_rank_iff_leaves bt k]
    constructor
    · intro H y hy
      have stack := t.olderStemLeaves_pair_stack bt (s.pairLinkAdvance_pairStack B j) hy
      obtain ⟨v,bv,eq⟩ := y.pairStack_eq_advance stack
      refine ⟨v,bv,eq,(v.pair_stack_rank_iff_core_leaves bv j).mp ?_⟩
      simpa only [←eq] using H y hy
    · intro H y hy
      obtain ⟨v,bv,eq,R⟩ := H y hy
      exact eq.symm ▸ (v.pair_stack_rank_iff_core_leaves bv j).mpr R
  | succ z ih=>
    obtain ⟨i,hi⟩ := mem
    exact ih _ (s.pairLinkAdvance_entry_ceiling _ _ B) hi

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.olderStemLeaves_pair_stack
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.older_pair_stack_rank_iff_shorter_cores
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.pair_stack_rank_iff_core_leaves
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.pairLinkReturn_rank_iff_earlier_pair_cores
