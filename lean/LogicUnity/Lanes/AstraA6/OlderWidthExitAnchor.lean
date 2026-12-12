import LogicUnity.Lanes.AstraA6.OlderCopyInvariant

/-! The minimal final anchor choice exposes the final row of a width
exit rather than a two-anchor cap. That row is still an anchor at the
active pivot, and this fact survives all intervening mixed copies. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def EscapeSite.FinalOlderAnchor {d n : ℕ} (s : EscapeSite d n) : Prop :=
  ∃ (Q : Pat) (h v : ℕ), d+2<h ∧ h<v ∧ v<s.h ∧
    Q.length+1=s.h ∧ s.pre=Q++[escapeAnchor h v s.h]

theorem finalOlderAnchor_copyInvariant {d n : ℕ} :
    CopyInvariant (fun s : EscapeSite d n=>s.FinalOlderAnchor) := by
  intro s S0 _ T pt bt m
  obtain ⟨U,h,v,dh,hv,vh,len,pre⟩ := S0
  let A := escapeAnchor h v s.h
  let S := [A]++T
  let P := U++S
  let r := (2:ℕ)^(m+1)-1
  let off := S.length*r
  have pEq : s.pre++T=P := by rw [pre]; simp only [P,S,A,List.append_assoc]
  have Lw : P.length-(s.h-1)=S.length := by simp only [P,List.length_append]; omega
  have st : Stable P := pEq ▸ pt
  have bd : EntriesBounded P := pEq ▸ bt
  have pn : 0<S.length := by simp [S]
  have BF : ∀ z∈S, ∀ x∈z.1, x≤s.h+S.length := by
    intro z hz x hx
    have B := bd z (List.mem_append_right _ hz) x hx
    simp only [P,List.length_append] at B
    omega
  let L := suffixLayout s.h S pn BF
  let D := L.blocks s.h r
  let Q := U++D
  have DL : D.length=off := L.blocks_len le_rfl _
  have qLen : Q.length+1=s.h+off := by simp only [Q,List.length_append,DL]; omega
  have pStart : ∃ R, P=([0,1,2],1)::R := by
    obtain ⟨R,e⟩ := s.starts
    exact ⟨R++T,by rw [←pEq,e]; rfl⟩
  have pow : 2≤(2:ℕ)^(m+1) := by
    rw [pow_succ]
    have : 0<(2:ℕ)^m := by positivity
    omega
  have re : r+1=2^(m+1) := by dsimp [r]; omega
  obtain ⟨j,rj⟩ : ∃ j, r=j+1 := ⟨r-1,by dsimp [r]; omega⟩
  have qStable : LocallyStable Q := by
    change LocallyStable (U++L.blocks s.h r)
    rw [rj]
    exact positive_blocks_local len pn BF (locally_of_stable_first st pStart) _
  have qBound : EntriesBounded Q := by
    change EntriesBounded (U++L.blocks s.h r)
    rw [rj]
    exact positive_blocks_entries pn BF bd _
  let H := s.h+off
  let Aq := escapeAnchor h v H
  let W := Q++[Aq]
  have wLen : W.length+1=H+1 := by simp only [W,List.length_append,List.length_singleton,H]; omega
  have wStable : Stable W := by
    intro tail z hz good
    rcases List.mem_append.mp hz with old|last
    · simpa only [W,List.append_assoc] using (stable_of_local qStable) ([Aq]++tail) z old good
    · obtain rfl := List.mem_singleton.mp last
      simp [Aq,escapeAnchor,suitable] at good
  have wBound : EntriesBounded W := by
    intro z hz x hx
    rw [wLen]
    rcases List.mem_append.mp hz with a|b
    · have R := qBound z a x hx
      rw [qLen] at R
      exact R.trans (by simp [H])
    · obtain rfl := List.mem_singleton.mp b
      simp only [Aq,escapeAnchor,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> dsimp [H] <;> omega
  have preQ : P<+:Q := by
    change (U++S)<+:U++L.blocks s.h r
    rw [rj]
    exact copied_stem_first_block _ _ _
  have preW : s.pre<+:W :=
    ((List.prefix_append s.pre T).trans (pEq.symm ▸ preQ)).trans (List.prefix_append ..)
  obtain ⟨tail,te⟩ := preW
  have wChain : TerminalOwnerChain W d n := te.symm ▸ s.chain.append _
  have wStart : ∃ R, W=([0,1,2],1)::R := by
    obtain ⟨R,e⟩ := s.starts
    exact ⟨R++tail,by rw [←te,e]; rfl⟩
  let t : EscapeSite d n := ⟨W,H,H+1,by dsimp [H]; omega,by omega,wLen,wStable,wChain,wStart⟩
  have map : mapRow (sh s.h off) A=Aq := by
    simp only [A,Aq,H,escapeAnchor,mapRow,List.map_cons,List.map_nil,sh,
      if_pos (by omega : h<s.h),if_pos vh,lt_irrefl,if_false,if_neg (by omega : ¬s.h+1<s.h),
      show s.h+1+off=s.h+off+1 by omega]
  have C := E_suffix len (by omega : 3≤s.h) pn BF (P.length+1) (m+1)
  change E (P++[nodeRow s.h (P.length+1)]) (m+1)=some (U++L.blocks s.h (2^(m+1))) at C
  rw [←re,Layout.blocks,←List.append_assoc] at C
  change E (P++[nodeRow s.h (P.length+1)]) (m+1)=
    some (Q++S.map (mapRow (sh s.h (s.h+S.length*r-s.h)))) at C
  rw [Nat.add_sub_cancel_left,show S.length*r=off from rfl] at C
  simp only [S,List.map_append,List.map_singleton,map,←List.append_assoc] at C
  have sv : s.v=s.h+1 := by
    have S := s.size
    rw [pre,List.length_append,List.length_singleton,len] at S
    omega
  dsimp only
  rw [pEq,Lw]
  refine ⟨t,wBound,⟨Q,h,v,dh,hv,by change v<s.h+off; omega,qLen,rfl⟩,rfl,?_,C⟩
  change s.h+off+1=s.v+off
  omega

theorem EscapeSite.advance_empty_one_finalOlderAnchor {d n : ℕ} (s : EscapeSite d n) :
    (s.advance [] 1).FinalOlderAnchor := by
  let Q := s.pre++[escapeLink d s.h s.v]++templateBlock s.h s.v (s.v+1) [none]
  have H : (s.advance [] 1).h=s.v+3 := by simp [EscapeSite.advance]
  refine ⟨Q,s.h,s.v,s.dh,s.hv,by omega,?_,?_⟩
  · have l := s.size
    simp only [Q,List.length_append,List.length_singleton,templateBlock_length,H]
    omega
  · simp only [EscapeSite.advance,escapePrefix,Q,templateBlocks,List.append_nil,
      List.length_nil,Nat.zero_add,Nat.mul_one,templateBlock,templateRows,escapeAnchor]
    rfl

theorem EscapeSite.after_succ_final_five {d n : ℕ} (s : EscapeSite d n)
    (t : EscapeTemplate) (k : ℕ) :
    ∃ u : EscapeSite d n, s.after t (k+1)=u.advance t 1 := by
  induction k generalizing s with
  | zero=>exact ⟨s,rfl⟩
  | succ k ih=>exact ih (s.advance t (k+2))

private theorem activeExitWidths_nonempty (w : ℕ) (c : WindowChoices w) : activeExitWidths w c≠[] := by
  intro h
  cases w with
  | zero=>
    have L := congrArg List.length h
    simp only [activeExitWidths,List.length_replicate,List.length_nil] at L
    have H : 2≤(2:ℕ)^(c+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^c := by positivity
      omega
    omega
  | succ w=>
    have L := congrArg List.length h
    simp only [activeExitWidths,List.length_append,List.length_replicate,List.length_nil] at L
    have H : 2≤(2:ℕ)^(c.1+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^c.1 := by positivity
      omega
    omega

theorem WidthStep.empty_finalOlderAnchor {d n : ℕ} {X Y : WidthState d n}
    (p : WidthStep X Y) (zero : Y.2=[]) : Y.1.FinalOlderAnchor := by
  cases p with
  | zero s u m=>
    change u=[] at zero
    subst u
    have H : 2≤(2:ℕ)^(m+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^m := by positivity
      omega
    obtain ⟨z,e⟩ := s.after_succ_final_five [] (2^(m+1)-2)
    have K : 2^(m+1)-2+1=2^(m+1)-1 := by omega
    rw [K] at e
    change (s.after [] (2^(m+1)-1)).FinalOlderAnchor
    exact e.symm ▸ z.advance_empty_one_finalOlderAnchor
  | six s u w m c=>
    change u++activeExitWidths w c=[] at zero
    exact (activeExitWidths_nonempty w c ((List.append_eq_nil_iff.mp zero).2)).elim

theorem WidthPath.empty_finalOlderAnchor {d n : ℕ} {X Y : WidthState d n}
    (p : WidthPath X Y) (zero : Y.2=[]) (base : X.2=[]→X.1.FinalOlderAnchor) :
    Y.1.FinalOlderAnchor := by
  cases p with
  | refl=>exact base zero
  | tail _ h=>exact h.empty_finalOlderAnchor zero

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.finalOlderAnchor_copyInvariant
#print axioms LogicUnity.Lanes.AstraA6.WidthPath.empty_finalOlderAnchor
