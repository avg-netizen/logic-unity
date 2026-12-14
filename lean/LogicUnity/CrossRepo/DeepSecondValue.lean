import LogicUnity.CrossRepo.DeepSecondCopy
import LogicUnity.CrossRepo.DeepCalibration
import LogicUnity.CrossRepo.ForeignItemsCalibration

/-! The rank of the second whole copy as an ordinal of the depth hierarchy (note A-R981).

Write S for the small Veblen ordinal, `D ω (scale 0) 0`. The tape of two pairs has
rank exactly `D S (scale 0) 0`: the least ordinal fixed by every depth below S, apart
from those not above S. Hence `D S (scale 0) 0 < gain 2`. This value is still below
`longMinimum 1`. -/
namespace LogicUnity.CrossRepo.DeepSecondValue

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open LogicUnity.CrossRepo BOGainLimit DepthHierarchy DepthLimits DeepStem DeepCalibration
open ParamChildBlock ParamChildBlockCofinality
open OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27 TransfiniteContexts
open scoped Ordinal

local notation "S" => smallVeblenOrdinal

theorem svo_eps : (ω:O)^S = S := by
  rw [← candidate_eq_smallVeblenOrdinal]
  exact candidate_epsilon

theorem svo_pos : 0<S := by
  rw [← depth_omega_zero]
  exact ((good_depth ω).cal (calibrates 0)).positive

theorem svo_limit : IsSuccLimit S := by
  rw [← svo_eps]
  exact isSuccLimit_opow_left isSuccLimit_omega0 svo_pos.ne'

/-- The next common fixed point above S of the depths below S. -/
noncomputable def second : O := supE S (action 0) S

theorem second_least :
    IsLeast {z : O | S<z ∧ ∀ i<S,D i (scale 0) z = z} second :=
  supE_least_common (calibrates 0) svo_limit S

theorem second_eps : (ω:O)^second = second :=
  ((good_depth 0).cal (calibrates 0)).epsilon _
    (supE_fixed (calibrates 0) svo_limit S svo_pos)

/-- It is the first value of depth S. -/
theorem second_eq_depth : second = D S (scale 0) 0 := by
  have c := calibrates 0
  have nfω := ((good_depth ω).cal c).normal
  have nfS := ((good_depth S).cal c).normal
  have ωS : ω<S := by
    have h := omega_lt_of_epsilon svo_eps
    exact h
  have fixed : D ω (scale 0) (D S (scale 0) 0) = D S (scale 0) 0 :=
    (range_limit svo_limit c _).mp ⟨0,rfl⟩ ω ωS
  have le : S ≤ D S (scale 0) 0 := by
    have h := nfω.monotone (zero_le : (0:O) ≤ D S (scale 0) 0)
    rwa [depth_omega_zero,fixed] at h
  have lt : S<D S (scale 0) 0 := by
    rcases le.lt_or_eq with h|h
    · exact h
    · have st := nfω.strictMono svo_pos
      rw [depth_omega_zero] at st
      rw [← h] at fixed
      exact ((lt_irrefl _) (st.trans_eq fixed)).elim
  have next := (supE_nextRange c svo_limit) S
  apply le_antisymm (next.2 ⟨lt,⟨0,rfl⟩⟩)
  obtain ⟨b,hb⟩ := next.1.2
  exact (nfS.monotone zero_le).trans_eq hb

/-- The value of the term of A-R980. -/
theorem second_value : DeepSecondCopy.second.eval.val = second := by
  have lim : IsSuccLimit ((ω:O)^(ω^S)) := by rw [svo_eps,svo_eps]; exact svo_limit
  rw [DeepSecondCopy.second_value,deepStem_limit_depth (calibrates 0) lim,svo_eps,svo_eps]
  change ω^ω^second = second
  rw [second_eps,second_eps]

/-- The tape of two pairs has exactly this rank. -/
theorem twoCopies_exact : HasRankRaw ForeignSecondCopy.twoCopies second :=
  second_value ▸ DeepSecondCopy.twoCopies_rank

theorem pointer_lower {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (ParamChildBlock.body (.nil : Roots))) σ) :
    second<σ := by
  have v : RawBLPWellFormed.Valid (ParamChildBlock.read (.nil : Roots)) := compact_valid 1
  have r := (copy_ranked .nil v rank 2).1
  have e : copyRank .nil 2 = second := hasRankRaw_unique r twoCopies_exact
  exact e ▸ copyRank_lt_pointer .nil v rank 2

/-- The first value of depth S is below the second literal gain. -/
theorem depth_svo_lt_gain_two : D S (scale 0) 0<BOCutSeries.gain 2 := by
  obtain ⟨σ,le,rank⟩ := BOGainMultiplication.below_fifth 1 (compact_rank 1)
  have e : BOReactivatedBridge.p5 (ParamChildBlock.body (.nil : Roots)) =
      BOGainMultiplication.part 1 5 := by decide
  rw [← second_eq_depth]
  exact (pointer_lower (e.symm ▸ rank)).trans_le le

/-- It is still below `longMinimum 1`. -/
theorem depth_svo_lt_long : D S (scale 0) 0<longMinimum 1 := by
  obtain ⟨eps,fixed⟩ := longMinimum_one_depths.1
  have c := calibrates 0
  have nfω := ((good_depth ω).cal c).normal
  have nfS := ((good_depth S).cal c).normal
  have ωL : ω<longMinimum 1 := omega_lt_of_epsilon eps
  have SL : S<longMinimum 1 := by
    have h := nfω.strictMono ((zero_lt_one.trans one_lt_omega0).trans ωL)
    rwa [depth_omega_zero,fixed ω ωL] at h
  have h := nfS.strictMono ((zero_lt_one.trans one_lt_omega0).trans ωL)
  rwa [fixed S SL] at h

/-- And above the bound of A-R977. -/
theorem depth_omega_one_lt_depth_svo : D ω (scale 0) 1<D S (scale 0) 0 := by
  have c := calibrates 0
  have nfω := ((good_depth ω).cal c).normal
  have ωS : ω<S := omega_lt_of_epsilon svo_eps
  have fixed : D ω (scale 0) (D S (scale 0) 0) = D S (scale 0) 0 :=
    (range_limit svo_limit c _).mp ⟨0,rfl⟩ ω ωS
  have one : (1:O)<D S (scale 0) 0 := by
    have e := second_eps
    rw [second_eq_depth] at e
    exact one_lt_omega0.trans (omega_lt_of_epsilon e)
  exact (nfω.strictMono one).trans_eq fixed

#print axioms second_eq_depth
#print axioms twoCopies_exact
#print axioms depth_svo_lt_gain_two
#print axioms depth_svo_lt_long
#print axioms depth_omega_one_lt_depth_svo
end LogicUnity.CrossRepo.DeepSecondValue
