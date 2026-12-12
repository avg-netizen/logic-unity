import LogicUnity.Lanes.AstraA6.OlderBareAnchor

/-! A bounded positive copy at the active start of an anchor group
preserves the entire group at the end of its carried base. Later
mixed words can be transported without losing this provenance. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def EscapeSite.AnchorCapped {d n : ℕ} (s : EscapeSite d n) (k : ℕ) : Prop :=
  ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ s=u.advanceAnchor k

def EscapeSite.AnchorCapOwner {d n : ℕ} (s : EscapeSite d n) (k a : ℕ) : Prop :=
  ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.h=a ∧ s=u.advanceAnchor k

theorem EscapeSite.AnchorCapOwner.older {d n : ℕ} {s : EscapeSite d n} {k a : ℕ}
    (A : s.AnchorCapOwner k a) : a<s.h := by
  obtain ⟨u,_,hu,rfl⟩ := A
  change a<u.v
  exact hu ▸ u.hv

theorem EscapeSite.replicate_anchor_cap_owner_tail {d n : ℕ} (s : EscapeSite d n) {k a : ℕ}
    (cap : s.AnchorCapOwner k a) (T : Pat)
    (pt : Stable (s.pre++T)) (bt : EntriesBounded (s.pre++T)) (m : ℕ) :
    let width := (s.pre++T).length-(s.h-1)
    let off := width*(2^(m+1)-1)
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.AnchorCapOwner k a ∧ t.h=s.h+off ∧ t.v=s.v+off ∧
      E ((s.pre++T)++[nodeRow s.h ((s.pre++T).length+1)]) (m+1)=
        some (t.pre++T.map (mapRow (sh s.h off))) := by
  obtain ⟨u,bu,uh,rfl⟩ := cap
  let A := anchorOnlyBlock d u.h u.v k
  let S := A++T
  let P := u.pre++S
  let r := (2:ℕ)^(m+1)-1
  let off := S.length*r
  have U := u.size
  have hlow := u.dh
  have hv := u.hv
  have ak : (u.advanceAnchor k).pre=u.pre++A := by
    simp only [EscapeSite.advanceAnchor,EscapeSite.anchorPrefix,A,anchorOnlyBlock,List.append_assoc]
  have pEq : (u.advanceAnchor k).pre++T=P := by rw [ak]; simp only [P,S,List.append_assoc]
  have wt : P.length-(u.v-1)=S.length := by simp only [P,List.length_append]; omega
  have st : Stable P := pEq ▸ pt
  have bd : EntriesBounded P := pEq ▸ bt
  have pn : 0<S.length := by simp [S,A]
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
  let t := v.advanceAnchor k
  have tBound : EntriesBounded t.pre := v.advanceAnchor_endBound k qBound
  have shA : A.map (mapRow (sh u.v off))=anchorOnlyBlock d v.h v.v k :=
    anchorOnlyBlock_shift hlow hv off k
  have tShape : Q++anchorOnlyBlock d v.h v.v k=t.pre := by
    simp only [t,EscapeSite.advanceAnchor,EscapeSite.anchorPrefix,v,anchorOnlyBlock,List.append_assoc]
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
  rw [pEq,show (u.advanceAnchor k).h=u.v from rfl,wt]
  exact ⟨t,tBound,⟨v,qBound,uh,rfl⟩,rfl,by
    change u.v+off+k+1=u.v+k+1+off
    omega,C⟩

theorem EscapeSite.replicate_anchor_capped_tail {d n : ℕ} (s : EscapeSite d n) {k : ℕ}
    (cap : s.AnchorCapped k) (T : Pat)
    (pt : Stable (s.pre++T)) (bt : EntriesBounded (s.pre++T)) (m : ℕ) :
    let width := (s.pre++T).length-(s.h-1)
    let off := width*(2^(m+1)-1)
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.AnchorCapped k ∧ t.h=s.h+off ∧ t.v=s.v+off ∧
      E ((s.pre++T)++[nodeRow s.h ((s.pre++T).length+1)]) (m+1)=
        some (t.pre++T.map (mapRow (sh s.h off))) := by
  obtain ⟨u,bu,E⟩ := cap
  obtain ⟨t,bt,⟨v,bv,_,V⟩,th,tv,step⟩ :=
    s.replicate_anchor_cap_owner_tail ⟨u,bu,rfl,E⟩ T pt bt m
  exact ⟨t,bt,⟨v,bv,V⟩,th,tv,step⟩

theorem EscapeSite.replicate_older_tail_site_unique {d n : ℕ} {s t z : EscapeSite d n}
    {T : Pat} {m off : ℕ} (h : t.h=z.h)
    (E₁ : E ((s.pre++T)++[nodeRow s.h ((s.pre++T).length+1)]) (m+1)=
      some (t.pre++T.map (mapRow (sh s.h off))))
    (E₂ : E ((s.pre++T)++[nodeRow s.h ((s.pre++T).length+1)]) (m+1)=
      some (z.pre++T.map (mapRow (sh s.h off)))) : t=z :=
  EscapeSite.ext_pre_h (List.append_cancel_right (Option.some.inj (E₁.symm.trans E₂))) h

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.replicate_anchor_capped_tail
