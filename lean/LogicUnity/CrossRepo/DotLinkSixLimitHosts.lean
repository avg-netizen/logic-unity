import LogicUnity.CrossRepo.DotLinkSixRelativeThresholdLeast
import LogicUnity.CrossRepo.DotLinkSixRelativeChainCut
import LogicUnity.CrossRepo.RelativeEdgeStopsMu

namespace LogicUnity.CrossRepo.DotLinkSixLimitHosts
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1)
open RnCarlson2016Part1Sec2 (AddIndec)
open DotLinkSixCanonicalChains DotLinkSixRelativeThresholdLeast DotLinkSixRelativeMuExact
open DotLinkSixRelativeWall RelativeKappaWallRecurrence RelativeWallWitness RelativeChartHypBounded
open HeightStopsTerminalCaps
open RelativeBelowEpsilonCaps (addIndec_of_eps)

theorem firstIndex_base_epsilon {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    ρ < firstIndex ρ p d ∧ (ω : O) ^ firstIndex ρ p d = firstIndex ρ p d :=
  DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p (firstIndex_spec ρ p d).2.2

theorem bounded_at_firstIndex {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    BoundedExceptions ρ (firstIndex ρ p d) := by
  obtain ⟨H, r, e⟩ := firstIndex_spec ρ p d
  intro j le _ _
  rcases le.lt_or_eq with lt | rfl
  · exact boundedReach_of_lt_hasRelKappa H lt
  · have W : RnKappaIndex.IsLh (rel1 ρ) (firstRoot ρ d) (firstTop ρ d) :=
      (least_relative_chain_is_witnessed_wall p.pos (firstTop_spec p.pos d)).1
    rw [← r] at W
    exact W.boundedReach (DotAnswerCoreWall.rel1_laws p.pos)

/-- Every first chain host of length at least three is a limit of
earlier exceptional indices, for Carlson's actual relative rows. -/
theorem firstIndex_succ_epsilon_cofinal {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    ∀ j < firstIndex ρ p (d+1), ∃ η, j < η ∧ η < firstIndex ρ p (d+1) ∧
      ρ < η ∧ (ω:O)^η = η := by
  let i := firstIndex ρ p (d+1)
  have Hm : ∃ (ep : (ω:O)^i=i), ρ < i ∧
      firstIndex i (addIndec_of_eps ep) d ≤ relMuAt ρ i :=
    (firstIndex_succ_isLeast_relative_mu p d).1
  obtain ⟨ei, ri, H⟩ := Hm
  have wi : (ω:O) ≤ i := by
    rw [← opow_one (ω:O),← ei]
    exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (p.pos.trans ri))
  have inner : i < firstIndex i (addIndec_of_eps ei) d := (firstIndex_base_epsilon _ d).1
  intro j ji
  by_contra! bad
  have top : ∀ η < i, ρ * (ω : O)^η = η → η ≤ j := by
    intro η ηi x
    obtain ⟨a,b⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p x
    exact le_of_not_gt fun z => bad η z ηi a b
  have small := RelativeEdgeStops.mu_le_omega p ri ei (bounded_at_firstIndex p (d+1)) ji top
  exact (wi.trans_lt inner).not_ge (H.trans small)

theorem firstIndex_succ_gt_nextEps {ρ : O} (p : AddIndec ρ) (d : ℕ)
    {j : O} (jlt : j < firstIndex ρ p (d+1)) :
    nextEps j < firstIndex ρ p (d+1) := by
  obtain ⟨η, jη, hi, _, ep⟩ := firstIndex_succ_epsilon_cofinal p d j jlt
  exact (nextEps_le_of_lt_eps jη ep).trans_lt hi

/-- The next first-chain host lies above the entire finite epsilon
ladder starting at the preceding first-chain index. -/
theorem firstIndex_succ_gt_finite_epsilon_ladder {ρ : O} (p : AddIndec ρ) (d n : ℕ) :
    nextEps^[n] (firstIndex ρ p d) < firstIndex ρ p (d+1) := by
  induction n with
  | zero =>
    simpa using firstIndex_strictMono ρ p (Nat.lt_succ_self d)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact firstIndex_succ_gt_nextEps p d ih

#print axioms firstIndex_succ_epsilon_cofinal
#print axioms firstIndex_succ_gt_finite_epsilon_ladder
end LogicUnity.CrossRepo.DotLinkSixLimitHosts
