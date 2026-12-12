import LogicUnity.Lanes.AstraA6.OlderWidthAnchorTerminal
import LogicUnity.Lanes.AstraA6.OlderOuterPositiveStems

/-! Each actual positive final stem elimination archives a last link
immediately before the surviving width anchor. The property need not
hold at the start of a mixed-block step: its final stems restore it. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem EscapeSite.olderStemStep_linked_anchor {d n : ℕ} {s t : EscapeSite d n}
    (B : EntriesBounded s.pre) {w : List ℕ}
    (ps : ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.FinalWidthAnchor ∧ s=u.walkPairWord w)
    {k m : ℕ} (q : s.OlderStemStep k m t) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.FinalWidthAnchor ∧
      u.FinalWidthAnchorLinked ∧ t=u.walkPairWord w := by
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
  have Tail : TerminalTail d u.h T := TerminalTail.mixedPair d u.h u.v u.hv.le w
  have FT : TerminalTail d u.h F := by
    dsimp only [F]
    rw [hu]
    exact TerminalTail.stems d u.h u.h s.v (k+1) le_rfl (hu ▸ s.hv.le)
  have link : u.CopySourceEndsOwnerLink (T++F) := by
    refine ⟨T++fixedStemRows [d,d+1,d+2,s.h] 3 s.v k,?_⟩
    have L := s.olderStems_len (k+1)
    rw [full] at L
    have Le : (u.pre++(T++F)).length=s.v+k := by omega
    rw [Le]
    simp only [F,fixedStemRows,List.append_assoc,←hu]
    rfl
  obtain ⟨v,bv,vc,linked,hv,vv,copy⟩ :=
    finalWidthAnchor_controlledCopy_last u ac bu (T++F) (Tail.append FT) stab cap m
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
  exact eq ▸ ⟨v,bv,vc,linked link,rfl⟩

theorem EscapeSite.olderStemLeaves_linked_anchor {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {w : List ℕ}
    (p : ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.FinalWidthAnchor ∧ s=u.walkPairWord w)
    {k : ℕ} {t : EscapeSite d n} (mem : t∈s.olderStemLeaves (k+1)) :
    ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ u.FinalWidthAnchor ∧
      u.FinalWidthAnchorLinked ∧ t=u.walkPairWord w := by
  induction k generalizing s with
  | zero =>
    obtain ⟨m,u,step,leaf⟩ := mem
    obtain rfl : t=u := leaf
    exact s.olderStemStep_linked_anchor B p step
  | succ k ih =>
    obtain ⟨m,u,step,leaf⟩ := mem
    obtain ⟨v,bv,a,_,e⟩ := s.olderStemStep_linked_anchor B p step
    exact ih u step.1 ⟨v,bv,a,e⟩ leaf

theorem EscapeSite.mixedCoreStep_linked_anchor {d n : ℕ} {s x : EscapeSite d n}
    (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) {w next : List ℕ} {r : ℕ}
    (step : s.MixedCoreStep w r x next) : x.FinalWidthAnchorLinked := by
  obtain ⟨m,v,q,tail,k,p,bv,bx,e,move,h,rfl,mem⟩ := step
  obtain ⟨u,bu,uc,q',e',move'⟩ := s.walkPairWord_outer_controlled_child B finalWidthAnchor_controlledCopyInvariant A w r m
  obtain rfl : q'=q := Option.some.inj (e'.symm.trans e)
  have uv : u=v := EscapeSite.walkPairWord_injective w (EscapeSite.outerPost_injective r
    (Option.some.inj (move'.symm.trans move)))
  rw [←uv] at mem
  have pos := EscapeSite.outerBranches_stems_pos h
  obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1,by omega⟩
  obtain ⟨y,_,_,c,eq⟩ := (u.walkPairWord (w++tail)).olderStemLeaves_linked_anchor
    (u.walkPairWord_bound bu _) ⟨u,bu,uc,rfl⟩ mem
  have xy : x=y := EscapeSite.walkPairWord_injective (w++tail) eq
  exact xy.symm ▸ c

theorem EscapeSite.FinalWidthAnchorLinked.anchor {d n : ℕ}
    {s : EscapeSite d n} (A : s.FinalWidthAnchorLinked) : s.FinalWidthAnchor := by
  obtain ⟨u,T,h,p,e,b,_⟩ := A
  exact ⟨u,T,h,p,e,b⟩

theorem MixedBareReach.linked_anchor {d n : ℕ} {s z : EscapeSite d n} {w : List ℕ}
    (R : MixedBareReach s w z) (B : EntriesBounded s.pre) (A : s.FinalWidthAnchorLinked) :
    z.FinalWidthAnchorLinked := by
  induction R with
  | stop _=>exact A
  | @step s w x next z h rest ih=>
    rcases List.eq_nil_or_concat' w with rfl|⟨p,r,rfl⟩
    · exact False.elim h
    · have S := (s.mixedNext_snoc x p next r).mp h
      exact ih (EscapeSite.mixedCoreStep_bounded S) (EscapeSite.mixedCoreStep_linked_anchor B A.anchor S)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.MixedBareReach.linked_anchor
