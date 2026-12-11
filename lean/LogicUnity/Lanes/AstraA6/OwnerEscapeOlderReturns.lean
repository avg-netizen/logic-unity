import LogicUnity.Lanes.AstraA6.OwnerEscapeWidthActual
import LogicUnity.Lanes.AstraA6.OwnerPairReturn

/-! After the accessible width-word phase, the positive anchor
choice factors through a final gap-two roll. The remaining stem
counter can be removed before asking for truly older owner returns. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

private theorem positive_anchor_factor {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    ∃ t : EscapeSite d n, s.afterAnchor (2^(k+1)-1)=t.advanceAnchor 1 := by
  have low : 2≤(2:ℕ)^(k+1) := by
    have pp : 0<(2:ℕ)^k := by positivity
    rw [pow_succ]; omega
  rw [show 2^(k+1)-1=(2^(k+1)-2)+1 by omega]
  exact s.positive_afterAnchor_factor _

theorem bo_rank_iff_reachable_older_returns :
    (∃ α, HasRankRaw Named.bo α) ↔
      ∀ n m (c : WindowChoices (windowWidthIndex m)) j,
        ∃ (d : ℕ) (X : WidthState d n),
          firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
          ∀ Y, WidthPath X Y → Y.2=[] → ∀ k l : ℕ,
            ∀ t : EscapeSite d n, Y.1.afterAnchor (2^(k+1)-1)=t.advanceAnchor 1 →
              ∀ p∈t.pairLinkReturns (2^(l+1)-1), ∃ α, HasRankRaw p α := by
  rw [bo_rank_iff_reachable_owner_returns]
  constructor
  · intro H n m c j
    obtain ⟨d,X,E,R⟩ := H n m c j
    refine ⟨d,X,E,fun Y path empty k l t eq=>?_⟩
    have old := R Y path empty k l
    rw [eq,t.advanceAnchor_one_linkReturn] at old
    exact (t.pairLink_rank_iff_older_returns _).mp old
  · intro H n m c j
    obtain ⟨d,X,E,R⟩ := H n m c j
    refine ⟨d,X,E,fun Y path empty k l=>?_⟩
    obtain ⟨t,eq⟩ := positive_anchor_factor Y.1 k
    rw [eq,t.advanceAnchor_one_linkReturn]
    exact (t.pairLink_rank_iff_older_returns _).mpr (R Y path empty k l t eq)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.bo_rank_iff_reachable_older_returns
