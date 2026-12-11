import LogicUnity.Lanes.AstraA6.OlderWidthExitAnchor

/-! The minimal final anchor choice has a single older anchor
at the active pivot of every reached bare chart. This is an
assertion about the actual BO exits, including a reflexive width path. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem EscapeSite.earlierBare_all_finalOlderAnchor {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (A : s.FinalOlderAnchor)
    (w : List ℕ) (k : ℕ) (y : EscapeSite d n)
    (mem : y∈(s.walkPairWord w).olderStemLeaves k)
    (v : EscapeSite d n) (bv : EntriesBounded v.pre) (eq : y=v.walkPairWord w)
    (z : EscapeSite d n) (path : MixedBareReach v w z) :
    z.FinalOlderAnchor := by
  have C : CopyInvariant (fun t : EscapeSite d n=>t.FinalOlderAnchor) := finalOlderAnchor_copyInvariant
  obtain ⟨u,_,A',eq'⟩ := (s.walkPairWord w).olderStemLeaves_copy_invariant
    (s.walkPairWord_bound B w) C ⟨s,B,A,rfl⟩ mem
  have vu : v=u := EscapeSite.walkPairWord_injective w (eq.symm.trans eq')
  exact path.copy_invariant C bv (vu.symm ▸ A')

theorem firstLimitNormalizedEscapeChild_minimal_anchor_leaves
    (n m : ℕ) (c : WindowChoices (windowWidthIndex m)) (j : ℕ) :
    ∃ (d : ℕ) (X : WidthState d n),
      firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
      EntriesBounded X.1.pre ∧
      ∀ Y, WidthPath X Y → Y.2=[] →
        Y.1.afterAnchor 1=Y.1.advanceAnchor 1 ∧
        ∀ w k y, y∈(Y.1.walkPairWord w).olderStemLeaves k →
          ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
            ∀ z, MixedBareReach v w z → z.FinalOlderAnchor := by
  obtain ⟨d,X,e,H⟩ := firstLimitNormalizedEscapeChild_width_site_with_provenance n m c (j+1)
  obtain ⟨B,u,shape⟩ := H (by omega)
  refine ⟨d,X,e,B,fun Y path empty=>⟨rfl,?_⟩⟩
  have BX (zero : X.2=[]) : X.1.FinalOlderAnchor := by
    rw [zero] at shape
    exact shape.symm ▸ u.advance_empty_one_finalOlderAnchor
  have A := path.empty_finalOlderAnchor empty BX
  intro w k y mem v bv eq z reach
  exact Y.1.earlierBare_all_finalOlderAnchor (path.endBound B) A w k y mem v bv eq z reach

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.firstLimitNormalizedEscapeChild_minimal_anchor_leaves
