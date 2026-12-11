import LogicUnity.Lanes.AstraA6.OlderArchivedCoreLeaves
import LogicUnity.Lanes.AstraA6.BOMinimalAnchorLimits

/-! The new literal limits in the actual minimal BO reduction are
again older-stem cuts on explicit archived width charts. In
particular the next natural question is a decreasing measure
across these chart returns, not whether their raw normalization
can be run. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def EscapeSite.ArchivedLimitShapes {d n : ℕ} (s : EscapeSite d n) (r : ℕ) : Prop :=
  ∀ w k, (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r →
    ∀ y∈(s.walkPairWord w).olderStemLeaves k,
      ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
        ∀ z, MixedBareReach v w z → ∀ m q,
          (E (z.olderStemCut 0) (m+1)).bind (moves (2^(m+1)+n))=some q →
          ∃ (t : EscapeSite d n) (w' : List ℕ) (k' : ℕ), t.FinalWidthAnchor ∧
            q=(t.walkPairWord w').olderStemCut k'

theorem EscapeSite.earlierBare_archived_limit_shapes {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) (r : ℕ) :
    s.ArchivedLimitShapes r := by
  intro w k mem y hy v bv e z reach m q eq
  have pos := s.pairLinkReturns_olderStemCut_pos mem
  obtain ⟨k,rfl⟩ : ∃ l, k=l+1 := ⟨k-1,by omega⟩
  obtain ⟨t,_,_,core,te⟩ := (s.walkPairWord w).olderStemLeaves_archived_core
    (s.walkPairWord_bound B w) ⟨s,B,A,rfl⟩ hy
  have vt : v=t := EscapeSite.walkPairWord_injective w (e.symm.trans te)
  obtain ⟨f,P,_⟩ := z.finalWidthAnchorCore_rank_iff_archived_limits
    (reach.archived_core bv (vt.symm ▸ core))
  have same : q=f m := Option.some.inj (eq.symm.trans (P m).2)
  exact same.symm ▸ (P m).1

theorem firstLimitNormalizedEscapeChild_minimal_archived_cores
    (n m : ℕ) (c : WindowChoices (windowWidthIndex m)) (j : ℕ) :
    ∃ (d : ℕ) (X : WidthState d n),
      firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
      EntriesBounded X.1.pre ∧
      ∀ Y, WidthPath X Y → Y.2=[] →
        Y.1.afterAnchor 1=Y.1.advanceAnchor 1 ∧ ∀ r, Y.1.ArchivedLimitShapes r := by
  obtain ⟨d,X,e,b,H⟩ := firstLimitNormalizedEscapeChild_minimal_width_anchor n m c j
  refine ⟨d,X,e,b,fun Y path empty=>?_⟩
  obtain ⟨same,A⟩ := H Y path empty
  have B := path.endBound b
  have initial : Y.1.FinalWidthAnchor := A [] 0 Y.1 (by simp [EscapeSite.olderStemLeaves])
    Y.1 B (by simp) Y.1 (MixedBareReach.stop rfl)
  exact ⟨same,fun r=>Y.1.earlierBare_archived_limit_shapes B initial r⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.firstLimitNormalizedEscapeChild_minimal_archived_cores
