import LogicUnity.Lanes.AstraA6.OlderBlockRank

/-! An original BO rank is equivalent to a collection of ranks for
the earlier bare charts, with every later mixed pair/link block
removed along the actual branch rather than by an assumed ordinal
interpretation. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def EscapeSite.EarlierBareRanks {d n : ℕ} (s : EscapeSite d n) (r : ℕ) : Prop :=
  ∀ w k, (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r →
    ∀ y∈(s.walkPairWord w).olderStemLeaves k,
      ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
        ∀ z, MixedBareReach v w z → ∃ α, HasRankRaw (z.olderStemCut 0) α

theorem EscapeSite.pairLinkCut_rank_iff_earlier_bare {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (r : ℕ) :
    (∃ α, HasRankRaw (s.pairLinkCut r) α) ↔ s.EarlierBareRanks r := by
  rw [s.pairLink_rank_iff_older_returns r]
  constructor
  · intro R w k mem y hy v bv eq
    let t := s.walkPairWord w
    have rk := (t.olderStemCut_rank_iff_leaves (s.walkPairWord_bound B w) k).mp (R _ mem) y hy
    rw [eq] at rk
    exact (v.walkPairWord_rank_iff_bare bv w).mp rk
  · intro H p mem
    obtain ⟨w,k,_,eq⟩ := s.pairLinkReturns_word r mem
    rw [eq] at mem ⊢
    let t := s.walkPairWord w
    have bt := s.walkPairWord_bound B w
    apply (t.olderStemCut_rank_iff_leaves bt k).mpr
    intro y hy
    obtain ⟨v,bv,e⟩ := y.mixedWord_eq_walk
      (t.olderStemLeaves_mixed_word bt (s.walkPairWord_mixed B w) hy)
    rw [e]
    exact (v.walkPairWord_rank_iff_bare bv w).mpr (H w k mem y hy v bv e)

theorem bo_rank_iff_all_earlier_bare_cores :
    (∃ α, HasRankRaw Named.bo α) ↔
      ∀ n m (c : WindowChoices (windowWidthIndex m)) j,
        ∃ (d : ℕ) (X : WidthState d n),
          firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
          EntriesBounded X.1.pre ∧
          ∀ Y, WidthPath X Y → Y.2=[] → ∀ k l : ℕ,
            ∃ t : EscapeSite d n, EntriesBounded t.pre ∧
              Y.1.afterAnchor (2^(k+1)-1)=t.advanceAnchor 1 ∧
              t.EarlierBareRanks (2^(l+1)-1) := by
  rw [bo_rank_iff_normalized_escape_children]
  constructor
  · intro H n m c j
    obtain ⟨d,X,E,be⟩ := firstLimitNormalizedEscapeChild_width_site_with_bound n m c (j+1)
    have BX := be (by omega)
    have rank : WidthRanked X := by
      obtain ⟨a,r⟩ := H n m c j
      exact ⟨a,E ▸ r⟩
    refine ⟨d,X,E,BX,fun Y path empty k l=>?_⟩
    have y := (width_rank_iff_reachable_empty X).mp rank Y path empty
    unfold WidthRanked at y
    rw [empty] at y
    have r := Y.1.empty_rank_iff_link_returns.mp y k l
    have low : 2≤(2:ℕ)^(k+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^k := by positivity
      omega
    obtain ⟨t,eq,bt⟩ := Y.1.positive_afterAnchor_factor_bounded
      (path.endBound BX) (2^(k+1)-2)
    rw [show 2^(k+1)-2+1=2^(k+1)-1 by omega] at eq
    rw [eq,t.advanceAnchor_one_linkReturn] at r
    exact ⟨t,bt,eq,(t.pairLinkCut_rank_iff_earlier_bare bt _).mp r⟩
  · intro H n m c j
    obtain ⟨d,X,E,_,P⟩ := H n m c j
    have R := (width_rank_iff_reachable_empty X).mpr (fun Y path empty=>by
      unfold WidthRanked
      rw [empty]
      apply Y.1.empty_rank_iff_link_returns.mpr
      intro k l
      obtain ⟨t,bt,eq,earlier⟩ := P Y path empty k l
      rw [eq,t.advanceAnchor_one_linkReturn]
      exact (t.pairLinkCut_rank_iff_earlier_bare bt _).mpr earlier)
    obtain ⟨a,r⟩ := R
    exact ⟨a,E.symm ▸ r⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.bo_rank_iff_all_earlier_bare_cores
