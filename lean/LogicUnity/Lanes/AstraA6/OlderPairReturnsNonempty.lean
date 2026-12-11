import LogicUnity.Lanes.AstraA6.OlderOuterPositiveStems

/-! A pair return cannot have a second, stem-only presentation.
Its second new row is a four-entry anchor; an initial external
stem run has a six-entry row at that position. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

private theorem fixed_stem_prefix_more (r : Row) (l a k j : ℕ) :
    fixedStemRows r l a k <+: fixedStemRows r l a (k+j) := by
  induction j with
  | zero=>exact List.prefix_rfl
  | succ j ih=>
    rw [Nat.add_succ,fixedStemRows]
    exact ih.trans (List.prefix_append ..)

private theorem second_row_of_prefix {Q P : Pat} {x y : Row × ℕ}
    (H : Q++[x,y] <+: P) : P.getD (Q.length+1) ([],0)=y := by
  obtain ⟨R,rfl⟩ := H
  rw [List.append_assoc,List.getD_append_right _ _ _ _ (by omega),
    show Q.length+1-Q.length=1 by omega]
  rfl

theorem EscapeSite.pairLinkReturns_word_nonempty {d n : ℕ} (s : EscapeSite d n)
    {r k : ℕ} {w : List ℕ} (H : (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r) :
    w≠[] := by
  rintro rfl
  have H0 : s.olderStemCut k∈s.pairLinkReturns r := H
  obtain ⟨u,j,hn,jp,_,eq⟩ := s.pairLinkReturns_positive_word r H0
  cases u with
  | nil=>exact hn rfl
  | cons a u=>
    let t := s.pairLinkAdvance a 1
    let c := (s.walkPairWord (a::u))
    have tv : t.v=s.v+(2+a) := by simp [t,EscapeSite.pairLinkAdvance]
    have cv : t.v≤c.v := by simpa only [c,s.walkPairWord_cons,t] using t.walkPairWord_v_ge u
    have L := congrArg List.length eq
    simp only [EscapeSite.olderStemCut,List.length_append,List.length_singleton] at L
    have A := s.olderStems_len k
    have B := c.olderStems_len j
    have K : 2≤k := by change (s.olderStems k).length+1=(c.olderStems j).length+1 at L; omega
    have left : s.pre++[escapeLink d s.h s.v,escapeLink d s.h (s.v+1)]<+:s.olderStemCut k := by
      have e : k=2+(k-2) := by omega
      have P := fixed_stem_prefix_more [d,d+1,d+2,s.h] 3 s.v 2 (k-2)
      rw [←e] at P
      change (s.pre++[escapeLink d s.h s.v,escapeLink d s.h (s.v+1)]) <+:
        (s.pre++fixedStemRows [d,d+1,d+2,s.h] 3 s.v k)++[_]
      have L0 : fixedStemRows [d,d+1,d+2,s.h] 3 s.v 2=
          [escapeLink d s.h s.v,escapeLink d s.h (s.v+1)] := rfl
      rw [←L0]
      have Q : (s.pre++fixedStemRows [d,d+1,d+2,s.h] 3 s.v 2)<+:
          s.pre++fixedStemRows [d,d+1,d+2,s.h] 3 s.v k := by
        obtain ⟨R,e⟩ := P
        exact ⟨R,by rw [List.append_assoc,e]⟩
      exact Q.trans (List.prefix_append ..)
    have right : s.pre++[escapeLink d s.h s.v,escapeAnchor s.h s.v (s.v+1)]<+:c.olderStemCut j := by
      have P : (s.pre++[escapeLink d s.h s.v,escapeAnchor s.h s.v (s.v+1)])<+:t.pre := by
        exact ⟨fixedStemRows [d,d+1,d+2,s.v] 3 (s.v+2) a,by
          change _=(s.pairLinkAdvance a 1).pre
          rw [s.single_pairLinkAdvance_pre,List.append_assoc,pairLinkRows]⟩
      have Q : t.pre<+:c.pre := by
        rw [show c=t.walkPairWord u from rfl,t.walkPairWord_rows]
        exact List.prefix_append ..
      have R : c.pre<+:c.olderStemCut j := by
        simp only [EscapeSite.olderStemCut,EscapeSite.olderStems]
        exact (List.prefix_append ..).trans (List.prefix_append ..)
      exact P.trans (Q.trans R)
    have l := second_row_of_prefix left
    have r := second_row_of_prefix right
    change s.olderStemCut k=c.olderStemCut j at eq
    rw [eq,r] at l
    have cmp := congrArg (fun z : Row × ℕ=>z.1.length) l
    simp [escapeAnchor,escapeLink] at cmp

theorem EscapeSite.mixedCoreStep_empty_next {d n : ℕ} {s x : EscapeSite d n}
    {w : List ℕ} {r : ℕ} (H : s.MixedCoreStep w r x []) : w=[] ∧ r=0 := by
  obtain ⟨m,v,q,tail,k,p,bv,bx,e,move,B,h,mem⟩ := H
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h.symm
  refine ⟨rfl,?_⟩
  by_contra nr
  cases r with
  | zero=>exact nr rfl
  | succ r=>
    have nonempty := (v.walkPairWord []).pairLinkReturns_word_nonempty (B.2.2 ▸ B.2.1)
    exact nonempty rfl

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.pairLinkReturns_word_nonempty
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.mixedCoreStep_empty_next
