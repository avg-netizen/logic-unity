import LogicUnity.Lanes.AstraA7.OrbitPortableTen
import LogicUnity.Lanes.AstraA7.OrbitThreePairOpening

/-! Feed the entire stripe family back into the
original two-stack start. Unlike the exact seal,
the sampled two-aim world admits every read action
certified by the lower stack, including replays
with a longer or different old write. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy RawThreePairFirst
open LogicUnity.Lanes.AstraA

theorem all_stripes_ready_at_donor13 (n : ℕ) :
    Ready (.up donorDeck13) ((spine25.drop 12)++RawTransientClosure.copies 26 [stripe 26] n) := by
  let l : Site := .up donorDeck13
  have seed : levels 0 l [] [spine25[12]] := ⟨rfl,donor_anchor13⟩
  have level : levels 1 l [14] [spine25[12],capAfterAnchor] :=
    ⟨by decide,by simp,_,_,rfl,by decide,seed,donor_wide_allows⟩
  have T : Allows (levels 1) l [14] 15 [spine25[14],spine25[15]] :=
    read_cap l 1 14 15 []
  have red := stripes_reflect_at14 donorDeck13.M donorDeck13.x donorDeck13.hh n
  exact (red _ mark_rules) _ _ (by decide) (by decide) (by decide) level T

theorem all_stripes_donor_red (n : ℕ) :
    Red donorWorld spineDonor 9 12
      ((spine25.drop 11)++RawTransientClosure.copies 26 [stripe 26] n) := by
  have red := (all_stripes_ready_at_donor13 n) _ (by decide) donor_node12
  exact reflect_red donor_per spineDonor red

private theorem early_two_levels :
    levels 2 .start [6,3] ((spine25.take 8).drop 1) := by
  have base : levels 0 .start [] [Stages.pair 0 1 2] := ⟨rfl,(seed .start).anchor⟩
  have level1 : levels 1 .start [3] ([Stages.pair 0 1 2]++exactCapsule) :=
    ⟨by decide,by simp,_,_,rfl,by decide,base,two_pair_frame .start 3⟩
  exact ⟨by decide,by simp,_,_,rfl,by decide,level1,middle_frame .start 3 6⟩

theorem stripe_ranked_of_valid_stable (n : ℕ) (v : Valid (expanded n)) (s : Stable (expanded n)) :
    Ranked (expanded n) := by
  have step : Allows (levels 2) .start [6,3] 9 ((spine25.take 11).drop 8) :=
    frame_nine .start 3 6 9
  have ready := (all_stripes_donor_red n _ donor_rules) _ _ (by decide) (by decide)
    (by decide) early_two_levels step
  exact ready v s

/-- The literal three-pair start tape has a rank.
This is a global proof for every first limit child;
it does not assume the Clean Six Fresh axiom, a
large-cardinal hypothesis, or a finite index cap. -/
theorem three_pairs_ranked : Ranked (Stages.startTape 3) := by
  apply three_rank_iff_all_stripes.mpr
  intro m
  have child := first_child m
  exact stripe_ranked_of_valid_stable _ (raw_call_valid first_limit_valid child)
    (raw_stable first_limit_valid first_limit_stable ⟨m,child⟩)

#print axioms three_pairs_ranked
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
