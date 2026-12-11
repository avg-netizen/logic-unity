import LogicUnity.Lanes.AstraA6.OlderAnchorCapCopy

/-! Stem removal and transport of a mixed terminal word keep the
anchor group at the active owner boundary of its base. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem EscapeSite.olderStemStep_preserves_anchor_cap {d n : ℕ} {s t : EscapeSite d n}
    (B : EntriesBounded s.pre) {w : List ℕ} {j : ℕ} (ps : ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.AnchorCapped j ∧ s=u.walkPairWord w) {k m : ℕ} (q : s.OlderStemStep k m t) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.AnchorCapped j ∧ t=u.walkPairWord w := by
  obtain ⟨u,bu,ac,H⟩ := ps
  have hu : s.h=u.h := by simpa only [EscapeSite.walkPairWord_owner] using congrArg EscapeSite.h H
  have H := congrArg EscapeSite.pre H
  let T := mixedPairRows d u.h u.v w
  let F := fixedStemRows [d,d+1,d+2,s.h] 3 s.v (k+1)
  have pre : s.pre=u.pre++T := H.trans (u.walkPairWord_rows w)
  have V : s.v=u.v+pairWordWidth w := by
    have L := congrArg List.length H
    have a := s.size
    have b := (u.walkPairWord w).size
    rw [u.walkPairWord_span] at b
    omega
  have full : s.olderStems (k+1)=u.pre++(T++F) := by
    simp only [EscapeSite.olderStems,pre,List.append_assoc,F]
  have stab : Stable (u.pre++(T++F)) := full ▸ s.olderStems_stable _
  have cap : EntriesBounded (u.pre++(T++F)) := full ▸ s.olderStems_entries B _
  let off := ((u.pre++(T++F)).length-(u.h-1))*(2^(m+1)-1)
  obtain ⟨v,bv,vc,hv,vv,copy⟩ := u.replicate_anchor_capped_tail ac (T++F) stab cap m
  change v.h=u.h+off at hv
  change v.v=u.v+off at vv
  change E ((u.pre++(T++F))++[nodeRow u.h ((u.pre++(T++F)).length+1)]) (m+1)=
    some (v.pre++(T++F).map (mapRow (sh u.h off))) at copy
  let z := v.walkPairWord w
  have zpre : z.pre=v.pre++mixedPairRows d v.h v.v w := v.walkPairWord_rows w
  have zV : z.v=v.v+pairWordWidth w := v.walkPairWord_span w
  have zh : z.h=v.h := v.walkPairWord_owner w
  have shifted : v.pre++(T++F).map (mapRow (sh u.h off))=z.olderStems (k+1) := by
    rw [List.map_append,←List.append_assoc,show T.map (mapRow (sh u.h off))=
        mixedPairRows d v.h v.v w by rw [hv,vv]; exact mixedPairRows_shift_at_owner u off w,
      ←zpre]
    have FD : F=fixedStemRows [d,d+1,d+2,u.h] 3 (u.v+pairWordWidth w) (k+1) := by simp only [F,hu,V]
    rw [FD,shifted_older_stems u.dh (by have := u.hv; omega)]
    rw [EscapeSite.olderStems,zh,zV,hv,vv,show u.v+pairWordWidth w+off=u.v+off+pairWordWidth w by omega]
  rw [←full,shifted,←hu] at copy
  change E (s.olderStemCut (k+1)) (m+1)=some (z.olderStems (k+1)) at copy
  obtain ⟨_,x,Ex,Mx⟩ := q
  have xx : x=z.olderStems (k+1) := Option.some.inj (Ex.symm.trans copy)
  rw [xx,z.older_stems_moves] at Mx
  have eq : z=t := (EscapeSite.olderStemCut_injective k) (Option.some.inj Mx)
  exact eq ▸ ⟨v,bv,vc,rfl⟩

theorem EscapeSite.olderStemLeaves_anchor_cap {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {w : List ℕ} {j : ℕ} (p : ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.AnchorCapped j ∧ s=u.walkPairWord w) {k : ℕ} {t : EscapeSite d n}
    (mem : t∈s.olderStemLeaves k) : ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.AnchorCapped j ∧ t=u.walkPairWord w := by
  induction k generalizing s with
  | zero =>
    obtain rfl : t=s := mem
    exact p
  | succ k ih =>
    obtain ⟨m,u,step,leaf⟩ := mem
    exact ih u step.1 (EscapeSite.olderStemStep_preserves_anchor_cap B p step) leaf

theorem EscapeSite.walkPairWord_older_capped_copy {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {j : ℕ} (A : s.AnchorCapped j) (w : List ℕ) (m : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ v.AnchorCapped j ∧
      E ((s.walkPairWord w).olderStemCut 0) (m+1)=some (v.walkPairWord w).pre := by
  let T := mixedPairRows d s.h s.v w
  have P : (s.walkPairWord w).pre=s.pre++T := s.walkPairWord_rows w
  have S : Stable (s.pre++T) := P ▸ (s.walkPairWord w).stable
  have C : EntriesBounded (s.pre++T) := P ▸ s.walkPairWord_bound B w
  obtain ⟨v,bv,vc,hv,vv,copy⟩ := s.replicate_anchor_capped_tail A T S C m
  let off := ((s.pre++T).length-(s.h-1))*(2^(m+1)-1)
  change v.h=s.h+off at hv
  change v.v=s.v+off at vv
  change E ((s.pre++T)++[nodeRow s.h ((s.pre++T).length+1)]) (m+1)=
    some (v.pre++T.map (mapRow (sh s.h off))) at copy
  have map : T.map (mapRow (sh s.h off))=mixedPairRows d v.h v.v w := by
    rw [hv,vv]
    exact mixedPairRows_shift_at_owner s off w
  rw [←P,map,←v.walkPairWord_rows] at copy
  exact ⟨v,bv,vc,by
    simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,
      s.walkPairWord_owner] using copy⟩

private theorem EscapeSite.ext_from_link_tail {d n : ℕ} {s t : EscapeSite d n} {U V : Pat}
    (L : U.length=V.length)
    (e : s.pre++(escapeLink d s.h s.v::U)=t.pre++(escapeLink d t.h t.v::V)) : s=t := by
  have h := congrArg List.length e
  simp only [List.length_append,List.length_cons,L] at h
  have len : s.pre.length=t.pre.length := by omega
  have pre := congrArg (List.take s.pre.length) e
  rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl, len,
    List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl] at pre
  have ee := List.cons.inj (List.append_cancel_left (show
    s.pre++(escapeLink d s.h s.v::U)=s.pre++(escapeLink d t.h t.v::V) from pre.symm ▸ e))
  have entries := congrArg (fun z : Row × ℕ=>z.1.getD 3 0) ee.1
  exact EscapeSite.ext_pre_h pre (by simpa [escapeLink] using entries)

theorem EscapeSite.outerPost_injective {d n : ℕ} (r : ℕ) :
    Function.Injective (fun s : EscapeSite d n=>s.outerPost r) := by
  intro s t e
  cases r with
  | zero=>
    apply EscapeSite.ext_from_link_tail (s:=s) (t:=t)
      (U:=[nodeRow s.v (s.v+1)]) (V:=[nodeRow t.v (t.v+1)]) rfl
    simpa [EscapeSite.outerPost,EscapeSite.anchorTerminal,List.append_assoc] using e
  | succ r=>
    apply EscapeSite.ext_from_link_tail (s:=s) (t:=t)
      (U:=(escapeAnchor s.h s.v (s.v+1)::
        fixedStemRows [d,d+1,d+2,s.v] 3 (s.v+2) r)++[nodeRow s.v (s.v+2+r)])
      (V:=(escapeAnchor t.h t.v (t.v+1)::
        fixedStemRows [d,d+1,d+2,t.v] 3 (t.v+2) r)++[nodeRow t.v (t.v+2+r)])
      (by simp [fixedStemRows_length])
    simpa only [EscapeSite.outerPost,EscapeSite.pairLinkCut,pairLinkRows,List.cons_append,
      List.nil_append,List.append_assoc] using e

theorem EscapeSite.walkPairWord_injective {d n : ℕ} (w : List ℕ) :
    Function.Injective (fun s : EscapeSite d n=>s.walkPairWord w) := by
  intro s t e
  apply EscapeSite.ext_pre_h
  · have p := congrArg EscapeSite.pre e
    rw [s.walkPairWord_rows,t.walkPairWord_rows] at p
    have len : s.pre.length=t.pre.length := by
      have V := congrArg EscapeSite.v e
      rw [s.walkPairWord_span,t.walkPairWord_span] at V
      have a := s.size
      have b := t.size
      omega
    have take := congrArg (List.take s.pre.length) p
    rwa [List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl,len,
      List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl] at take
  · simpa only [EscapeSite.walkPairWord_owner] using congrArg EscapeSite.h e

theorem EscapeSite.walkPairWord_outer_capped_child {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {j : ℕ} (A : s.AnchorCapped j) (w : List ℕ) (r m : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ v.AnchorCapped j ∧
      ∃ q, E ((s.walkPairWord (w++[r])).olderStemCut 0) (m+1)=some q ∧
        moves (olderWordFuel n r) q=some ((v.walkPairWord w).outerPost r) := by
  obtain ⟨v,bv,vc,cp⟩ := s.walkPairWord_older_capped_copy B A (w++[r]) m
  let t := v.walkPairWord w
  cases r with
  | zero=>
    have e : (v.walkPairWord (w++[0])).pre=t.anchorInput 0 := by
      rw [v.walkPairWord_append,EscapeSite.walkPairWord_cons,EscapeSite.walkPairWord_nil]
      have Z : (t.pairLinkAdvance 0 1).pre=t.anchorInput 0 := by
        rw [t.pairLinkAdvance_snoc_zero]
        congr 1
        apply EscapeSite.ext_pre_h (s:=t.pairLinkAdvance 0 0) (t:=t) _ rfl
        simp [EscapeSite.pairLinkAdvance,Layout.blocks]
      exact Z
    rw [e] at cp
    refine ⟨v,bv,vc,_,cp,?_⟩
    change moves (n+1) (t.anchorInput 0)=some t.anchorTerminal
    simpa only [Nat.zero_add,EscapeSite.afterAnchor] using t.moves_anchor_normalized 0
  | succ r=>
    refine ⟨v,bv,vc,_,cp,?_⟩
    rw [v.walkPairWord_append,EscapeSite.walkPairWord_cons,EscapeSite.walkPairWord_nil,
      EscapeSite.single_pairLinkAdvance_pre]
    exact (v.walkPairWord w).mixed_pair_stem_moves r

theorem EscapeSite.mixedCoreStep_anchor_cap {d n : ℕ} {s x : EscapeSite d n}
    (B : EntriesBounded s.pre) {j : ℕ} (A : s.AnchorCapped j) {w next : List ℕ} {r : ℕ}
    (step : s.MixedCoreStep w r x next) : x.AnchorCapped j := by
  obtain ⟨m,v,q,tail,k,p,bv,bx,e,move,h,rfl,mem⟩ := step
  obtain ⟨u,bu,uc,q',e',move'⟩ := s.walkPairWord_outer_capped_child B A w r m
  obtain rfl : q'=q := Option.some.inj (e'.symm.trans e)
  have uv : u=v := EscapeSite.walkPairWord_injective w (EscapeSite.outerPost_injective r
    (Option.some.inj (move'.symm.trans move)))
  rw [←uv] at mem
  obtain ⟨y,_,c,eq⟩ := (u.walkPairWord (w++tail)).olderStemLeaves_anchor_cap
    (u.walkPairWord_bound bu _) ⟨u,bu,uc,rfl⟩ mem
  have xy : x=y := EscapeSite.walkPairWord_injective (w++tail) eq
  exact xy.symm ▸ c

theorem MixedBareReach.anchor_cap {d n : ℕ} {s z : EscapeSite d n} {w : List ℕ} {j : ℕ}
    (R : MixedBareReach s w z) (B : EntriesBounded s.pre) (A : s.AnchorCapped j) :
    z.AnchorCapped j := by
  induction R with
  | stop _=>exact A
  | @step s w x next z h rest ih=>
    rcases List.eq_nil_or_concat' w with rfl|⟨p,r,rfl⟩
    · exact False.elim h
    · have S := (s.mixedNext_snoc x p next r).mp h
      exact ih (EscapeSite.mixedCoreStep_bounded S) (EscapeSite.mixedCoreStep_anchor_cap B A S)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.MixedBareReach.anchor_cap
