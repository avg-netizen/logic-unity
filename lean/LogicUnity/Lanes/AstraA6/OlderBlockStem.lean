import LogicUnity.Lanes.AstraA6.OlderBlockWord

/-! Peeling external stems preserves the entire mixed block word in the
final relocated suffix, not only its final pair-only subword. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def pairWordWidth (w : List ℕ) : ℕ := (w.map (2+·)).sum

theorem EscapeSite.walkPairWord_span {d n : ℕ} (s : EscapeSite d n) (w : List ℕ) :
    (s.walkPairWord w).v=s.v+pairWordWidth w := by
  induction w generalizing s with
  | nil=>simp [pairWordWidth]
  | cons r w ih=>
    rw [s.walkPairWord_cons,ih]
    change s.v+(2+r)*1+pairWordWidth w=s.v+((2+r)+pairWordWidth w)
    omega

def EscapeSite.MixedWord {d n : ℕ} (s : EscapeSite d n) (w : List ℕ) : Prop :=
  ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ s.h=u.h ∧ s.pre=(u.walkPairWord w).pre

theorem EscapeSite.walkPairWord_mixed {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (w : List ℕ) : (s.walkPairWord w).MixedWord w :=
  ⟨s,B,s.walkPairWord_owner w,rfl⟩

theorem EscapeSite.mixedWord_eq_walk {d n : ℕ} {s : EscapeSite d n} {w : List ℕ}
    (p : s.MixedWord w) : ∃ u : EscapeSite d n, EntriesBounded u.pre ∧ s=u.walkPairWord w := by
  obtain ⟨u,B,h,p⟩ := p
  exact ⟨u,B,EscapeSite.ext_pre_h p (by rw [u.walkPairWord_owner]; exact h)⟩

theorem EscapeSite.olderStemStep_preserves_mixed_word {d n : ℕ} {s t : EscapeSite d n}
    (B : EntriesBounded s.pre) {w : List ℕ} (ps : s.MixedWord w) {k m : ℕ} (q : s.OlderStemStep k m t) :
    t.MixedWord w := by
  obtain ⟨u,bu,hu,H⟩ := ps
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
  obtain ⟨v,bv,hv,vv,copy⟩ := u.replicate_older_tail bu (T++F) stab cap m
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
  exact eq ▸ ⟨v,bv,zh,rfl⟩

theorem EscapeSite.olderStemLeaves_mixed_word {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) {w : List ℕ} (p : s.MixedWord w) {k : ℕ} {t : EscapeSite d n}
    (mem : t∈s.olderStemLeaves k) : t.MixedWord w := by
  induction k generalizing s with
  | zero =>
    obtain rfl : t=s := mem
    exact p
  | succ k ih =>
    obtain ⟨m,u,step,leaf⟩ := mem
    exact ih u step.1 (EscapeSite.olderStemStep_preserves_mixed_word B p step) leaf

theorem EscapeSite.walkPairWord_older_copy {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (w : List ℕ) (m : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧
      E ((s.walkPairWord w).olderStemCut 0) (m+1)=some (v.walkPairWord w).pre := by
  let T := mixedPairRows d s.h s.v w
  have P : (s.walkPairWord w).pre=s.pre++T := s.walkPairWord_rows w
  have S : Stable (s.pre++T) := P ▸ (s.walkPairWord w).stable
  have C : EntriesBounded (s.pre++T) := P ▸ s.walkPairWord_bound B w
  obtain ⟨v,bv,hv,vv,copy⟩ := s.replicate_older_tail B T S C m
  let off := ((s.pre++T).length-(s.h-1))*(2^(m+1)-1)
  change v.h=s.h+off at hv
  change v.v=s.v+off at vv
  change E ((s.pre++T)++[nodeRow s.h ((s.pre++T).length+1)]) (m+1)=
    some (v.pre++T.map (mapRow (sh s.h off))) at copy
  have map : T.map (mapRow (sh s.h off))=mixedPairRows d v.h v.v w := by
    rw [hv,vv]
    exact mixedPairRows_shift_at_owner s off w
  rw [←P,map,←v.walkPairWord_rows] at copy
  exact ⟨v,bv,by
    simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,
      s.walkPairWord_owner] using copy⟩

theorem EscapeSite.walkPairWord_older_mixed_child {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (w : List ℕ) (r m : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧
      ∃ q, E ((s.walkPairWord (w++[r+1])).olderStemCut 0) (m+1)=some q ∧
        moves n q=some ((v.walkPairWord w).pairLinkCut r) := by
  obtain ⟨v,bv,cp⟩ := s.walkPairWord_older_copy B (w++[r+1]) m
  refine ⟨v,bv,_,cp,?_⟩
  rw [v.walkPairWord_append,EscapeSite.walkPairWord_cons,EscapeSite.walkPairWord_nil,
    EscapeSite.single_pairLinkAdvance_pre]
  exact (v.walkPairWord w).mixed_pair_stem_moves r

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.olderStemLeaves_mixed_word
