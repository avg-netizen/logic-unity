import LogicUnity.Lanes.AstraA6.BOGapThreeOlderBase

/-! For the minimal positive anchor choice at a genuine gap-three
restart, the final rank premises all live at the fixed earlier
owner. The other positive anchor choices are not asserted here. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem EscapeSite.gap_three_minimal_child_rank_of_earlier_owner {d n : ℕ}
    (s : EscapeSite d n) (B : EntriesBounded s.pre) {a : ℕ}
    (cap : s.GapThreeCappedAt a)
    (older : ∀ u : EscapeSite d n, EntriesBounded u.pre → u.h=a → ∃ b, HasRankRaw (u.pattern []) b) :
    ∃ p b, E (s.pattern []) 1=some p ∧ HasRankRaw p b := by
  classical
  have J (j : ℕ) : s.EarlierBareRanks (2^(j+1)-1) := by
    apply (s.gap_three_pair_return_older_ranks B cap _).mpr
    intro w k mem y ymem v bv eq z reach m
    let Inv := gapThreeCapped_controlledCopyInvariant (d:=d) (n:=n) a
    obtain ⟨t,_,ct,te⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
      (s.walkPairWord_bound B w) Inv ⟨s,B,cap,rfl⟩ ymem
    have vt := EscapeSite.walkPairWord_injective w (eq.symm.trans te)
    have cz := reach.controlled_copy Inv bv (vt.symm ▸ ct)
    obtain ⟨u,bu,hu,mv⟩ := z.gap_three_bare_child cz m
    exact ⟨u,bu,hu,hu ▸ cap.older,mv,older u bu hu⟩
  have L (j : ℕ) : ∃ b, HasRankRaw ((s.advanceAnchor 1).linkReturn (j+1)) b := by
    rw [s.advanceAnchor_one_linkReturn]
    exact (s.pairLinkCut_rank_iff_earlier_bare B _).mpr (J j)
  choose f r using L
  have R := (s.advanceAnchor 1).linkReturn_rank.mpr ⟨f,r,rfl⟩
  have step := s.return_anchor 1
  change (E (s.pattern []) 1).bind (moves (2+n))=some (s.advanceAnchor 1).anchorTerminal at step
  obtain ⟨p,first,finish⟩ := Option.bind_eq_some_iff.mp step
  exact ⟨p,_,first,(moves_rank_iff finish).mpr R⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.gap_three_minimal_child_rank_of_earlier_owner
