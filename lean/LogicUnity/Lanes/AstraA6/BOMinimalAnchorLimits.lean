import LogicUnity.Lanes.AstraA6.OlderLinkedAnchorLeaves
import LogicUnity.Lanes.AstraA6.BOEarlierBareRank

/-! For the actual minimal BO branches, normalized bare charts
do not merely admit a finite run: they reach literal new limits.
This refinement leaves the ranks of these limits open. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem EscapeSite.earlierBare_reached_limits {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) (r : ℕ) :
    s.EarlierBareRanks r ↔
      ∀ w k, (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r →
        ∀ y∈(s.walkPairWord w).olderStemLeaves k,
          ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
            ∀ z, MixedBareReach v w z → ∀ m q,
              (E (z.olderStemCut 0) (m+1)).bind (moves (2^(m+1)+n))=some q →
              ∃ α, HasRankRaw q α := by
  have helper (w : List ℕ) (k : ℕ) (mem : (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r)
      (y : EscapeSite d n) (hy : y∈(s.walkPairWord w).olderStemLeaves k)
      (v : EscapeSite d n) (bv : EntriesBounded v.pre) (e : y=v.walkPairWord w)
      (z : EscapeSite d n) (reach : MixedBareReach v w z) :
      ∃ q : ℕ→Pat, (∀ m, Raw.case (q m)=.limit ∧
        (E (z.olderStemCut 0) (m+1)).bind (moves (2^(m+1)+n))=some (q m)) ∧
        ((∃ α, HasRankRaw (z.olderStemCut 0) α) ↔ ∀ m, ∃ α, HasRankRaw (q m) α) := by
    have pos := s.pairLinkReturns_olderStemCut_pos mem
    obtain ⟨k,rfl⟩ : ∃ l, k=l+1 := ⟨k-1,by omega⟩
    obtain ⟨t,_,_,linked,te⟩ := (s.walkPairWord w).olderStemLeaves_linked_anchor
      (s.walkPairWord_bound B w) ⟨s,B,A,rfl⟩ hy
    have vt : v=t := EscapeSite.walkPairWord_injective w (e.symm.trans te)
    exact z.finalWidthAnchor_linked_rank_iff_reached_limits (reach.linked_anchor bv (vt.symm ▸ linked))
  constructor
  · intro rank w k mem y hy v bv e z reach m q eq
    obtain ⟨f,mv,iff'⟩ := helper w k mem y hy v bv e z reach
    have same : q=f m := Option.some.inj (eq.symm.trans (mv m).2)
    exact same.symm ▸ iff'.mp (rank w k mem y hy v bv e z reach) m
  · intro rank w k mem y hy v bv e z reach
    obtain ⟨f,mv,iff'⟩ := helper w k mem y hy v bv e z reach
    exact iff'.mpr (fun m=>rank w k mem y hy v bv e z reach m (f m) (mv m).2)

theorem firstLimitNormalizedEscapeChild_minimal_next_limits
    (n m : ℕ) (c : WindowChoices (windowWidthIndex m)) (j : ℕ) :
    ∃ (d : ℕ) (X : WidthState d n),
      firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
      EntriesBounded X.1.pre ∧
      ∀ Y, WidthPath X Y → Y.2=[] →
        Y.1.afterAnchor 1=Y.1.advanceAnchor 1 ∧
        ∀ r, Y.1.EarlierBareRanks r ↔
          ∀ w k, (Y.1.walkPairWord w).olderStemCut k∈Y.1.pairLinkReturns r →
            ∀ y∈(Y.1.walkPairWord w).olderStemLeaves k,
              ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
                ∀ z, MixedBareReach v w z → ∀ m q,
                  (E (z.olderStemCut 0) (m+1)).bind (moves (2^(m+1)+n))=some q →
                  ∃ α, HasRankRaw q α := by
  obtain ⟨d,X,e,b,H⟩ := firstLimitNormalizedEscapeChild_minimal_width_anchor n m c j
  refine ⟨d,X,e,b,fun Y path empty=>?_⟩
  obtain ⟨same,A⟩ := H Y path empty
  have B := path.endBound b
  have initial : Y.1.FinalWidthAnchor := A [] 0 Y.1 (by simp [EscapeSite.olderStemLeaves])
    Y.1 B (by simp) Y.1 (MixedBareReach.stop rfl)
  exact ⟨same,fun r=>Y.1.earlierBare_reached_limits B initial r⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.firstLimitNormalizedEscapeChild_minimal_next_limits
