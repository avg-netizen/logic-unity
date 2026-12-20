import LogicUnity.CrossRepo.DotWilkenBridgeGenericSeededRank

namespace LogicUnity.CrossRepo.DotWilkenBridgeSeedFamilyExtension
open Ordinal OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open RnDepthTwo (Ex)
open DotWilkenBridgeGenericSeededRank

noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

/-- One physical seed leaf, apart from its strict dominance over the
existing language. -/
structure Leaf where
  level : O
  positive : 0<level
  head : Rows → O → O → Prop
  ex : ∀ R, Ex R (head R)
  lt : ∀ {R u e},head R u e → u<e
  mono : ∀ {R u v e},u≤v → head R v e → head R u e

@[reducible] def adjoin (L : LeafSystem) (S : Leaf) : LeafSystem where
  Key := Option L.Key
  level := fun k=>k.elim S.level L.level
  positive := fun k=>by cases k with | none=>exact S.positive | some i=>exact L.positive i
  head := fun R k=>k.elim (S.head R) (L.head R)
  existsHead := fun R k=>by cases k with | none=>exact S.ex R | some i=>exact L.existsHead R i
  headLt := by
    intro R k u e H
    cases k with | none=>exact S.lt H | some i=>exact L.headLt H
  headMono := by
    intro R k u v e H
    cases k with | none=>exact S.mono H | some i=>exact L.headMono H

def OldInNew {I J : Type} (f : I→J) : Term I→Term J
  | .nil=>.nil
  | .atom k r=>.atom (f k) (OldInNew f r)
  | .zeroNode b r=>.zeroNode (OldInNew f b) (OldInNew f r)
  | .baseNode j t k b r=>.baseNode j (OldInNew f t) k (OldInNew f b) (OldInNew f r)

theorem tm_embed_val {L M : LeafSystem} {f : L.Key→M.Key}
    (V : ∀ k,M.level (f k)=L.level k) (t : Term L.Key) :
    @val M (OldInNew f t)=@val L t := by
  induction t with
  | nil => rfl
  | atom i r R => simp only [OldInNew,val,V,R]
  | zeroNode b r B R => simp only [OldInNew,val,B,R]
  | baseNode j t k b r T B R => cases j <;> simp only [OldInNew,val,T,B,R]

theorem tm_embed_cov {L M : LeafSystem} {R : Rows} {f : L.Key→M.Key}
    (F : ∀ k u e,L.head R k u e→M.head R (f k) u e) (t : Term L.Key) :
    ∀ u e,@Cov L R t u e→@Cov M R (OldInNew f t) u e := by
  induction t with
  | nil => exact fun _ _ H=>H
  | atom i r IR =>
    rintro u e ⟨p,H,C⟩
    exact ⟨p,F _ _ _ H,IR _ _ C⟩
  | zeroNode b r B IR =>
    intro u e H
    obtain ⟨p,⟨x,X,Y,Z⟩,K⟩ := H
    exact ⟨p,⟨x,X,B _ _ Y,Z⟩,IR _ _ K⟩
  | baseNode j t k b r T B IR =>
    have Lim : ∀ c d, @PatLim L R j t (@Cov L R t) c d →
          @PatLim M R j (OldInNew f t) (@Cov M R (OldInNew f t)) c d := by
      cases t with
      | nil => exact fun _ _ H=>H
      | atom i r =>
        rintro x y ⟨p,Q,H,L⟩
        exact ⟨p,Q,T _ _ H,L⟩
      | zeroNode c d =>
        rintro x y ⟨p,Q,H,L⟩
        exact ⟨p,Q,T _ _ H,L⟩
      | baseNode k c n d e =>
        rintro x y ⟨p,Q,H,L⟩
        exact ⟨p,Q,T _ _ H,L⟩
    have S : ∀ k c d, @PatBase L R j t k c d →
        @PatBase M R j (OldInNew f t) k c d := by
      intro i
      induction i with
      | zero => exact Lim
      | succ i IH =>
        rintro c d ⟨⟨w,F,L⟩,E⟩
        exact ⟨⟨w,IH _ _ F,L⟩,E⟩
    intro u e H
    obtain ⟨p,⟨x,X,⟨y,Y,Z⟩,L⟩,K⟩ := H
    exact ⟨p,⟨x,X,⟨y,S _ _ _ Y,B _ _ Z⟩,L⟩,IR _ _ K⟩

/-- It is enough to dominate a new leaf by terms in the *older*
language. Adjoining it preserves the dominance of every old leaf. -/
theorem adjoin_preserves_dominance {R : Rows} {L : LeafSystem} {S : Leaf}
    (D : @LeafDom L R)
    (N : ∀ u e, S.head R u e → ∀ β<S.level,
      ∃ s : Term L.Key,∃ d,β≤ @val L s ∧ @val L s<S.level ∧ d<e ∧ @Cov L R s u d) :
    @LeafDom (adjoin L S) R := by
  intro i u e T β B
  have E (s : Term L.Key) : @val (adjoin L S) (OldInNew some s)=@val L s :=
    tm_embed_val (L:=L) (M:=adjoin L S) (f:=some) (fun k=> rfl) s
  have C (s : Term L.Key) (d : O) (H : @Cov L R s u d) :
      @Cov (adjoin L S) R (OldInNew some s) u d := tm_embed_cov (L:=L) (M:=adjoin L S) (f:=some) (fun _ _ _ H=>H) s u d H
  cases i with
  | none =>
    obtain ⟨s,d,H,S0,W,Z⟩ := N u e T β B
    exact ⟨OldInNew some s,d,H.trans_eq (E s).symm,(E s).trans_lt S0,W,C s d Z⟩
  | some j =>
    obtain ⟨s,d,H,S0,W,Z⟩ := D j u e T β B
    exact ⟨OldInNew some s,d,H.trans_eq (E s).symm,(E s).trans_lt S0,W,C s d Z⟩

#print axioms tm_embed_val
#print axioms tm_embed_cov
#print axioms adjoin_preserves_dominance
end
end LogicUnity.CrossRepo.DotWilkenBridgeSeedFamilyExtension
