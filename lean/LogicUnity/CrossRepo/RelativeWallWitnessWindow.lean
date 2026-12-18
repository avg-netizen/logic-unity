import LogicUnity.CrossRepo.RelativeWallWitness
import LogicUnity.CrossRepo.DotSecondEpsilonLeastLinked
import LogicUnity.CrossRepo.DotRelativeOrderReduction

/-! The relative recurrence below the third epsilon number, without a hypothesis.

Dot's `DotSecondEpsilonLeastLinked.thirdEps_window_of_sharp_tail_reach` gives the relative
κ/wall recurrence with witnessed walls at every index below the third epsilon number above the
base `ρ`, from the single reach `e ≤₁ e·(ω+1) + d·(ω+1)` at the second epsilon number `e`
(`d` the first).  That reach was needed only to build a finite witness for the wall of `e`.
`RelativeWallWitness.recData_of_bounded` needs a bound on the reach of `e` and no witness, and
Dot's `secondEps_row_one_bound_sharp_tail` is such a bound.  So the hypothesis is removed.

`wallSupply_of_bounded` gives the witnessed earlier-wall supply (`WallSupply`) that the relative
order reduction `DotRelativeOrderReduction.chart_order_reduction` assumes, at every base index
below which the exceptional reaches are bounded; `wallSupply_thirdEps` is the case of every index
up to the third epsilon number. -/

namespace LogicUnity.CrossRepo.RelativeWallWitness

open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel1_le)
open RnKappaIndex (BoundedReach)
open RnCarlson2016Part1Sec2 (AddIndec)
open RelativeKappaWallRecurrence
open RelativeBelowEpsilon (NextEps)
open DotRelativeWitnessedRecurrence (RecData)

/-- The exceptional reaches are bounded at every index below the third epsilon number above `ρ`. -/
theorem boundedExceptions_thirdEps {ρ d e t i : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (K : NextEps e t) (it : i < t) :
    BoundedExceptions ρ i := by
  intro n ni fixed _
  obtain ⟨rn, ne⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon hρ fixed
  rcases lt_trichotomy n d with lt | rfl | gt
  · exact (H.2.2 n rn lt ne).elim
  · exact (DotRelativeSecondEpsilon.firstEps_data hρ H).2.1
  · rcases lt_trichotomy n e with lt | rfl | gt'
    · exact (J.2.2 n gt lt ne).elim
    · rw [(DotRelativeSecondEpsilonTriple.kappa_at_secondEps hρ H J).2]
      refine ⟨n * (ω + 1) + d * (ω + 1) + 1, ?_, fun r => ?_⟩
      · exact lt_of_le_of_lt ((Ordinal.le_mul_left n (by simp : (0 : O) < ω + 1)).trans le_self_add)
          (lt_add_one _)
      · exact (lt_add_one _).not_ge
          (DotSecondEpsilonTailBound.secondEps_row_one_bound_sharp_tail hρ H J _ r)
    · exact (K.2.2 n gt' (ni.trans_lt it) ne).elim

/-- **The relative κ/wall recurrence, with witnessed walls, at every index below the third epsilon
number above the base.**  No reach hypothesis. -/
theorem thirdEps_window {ρ d e t i : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (K : NextEps e t) (it : i < t) : RecData ρ i :=
  recData_of_bounded hρ i (boundedExceptions_thirdEps hρ H J K it)

/-- **The witnessed earlier-wall supply of the relative order reduction**, wherever the
exceptional reaches below the chart index are bounded. -/
theorem wallSupply_of_bounded {ρ α : O} (hρ : AddIndec ρ)
    (hb : ∀ i < α, BoundedExceptions ρ i) : DotRelativeLocalCompletion.WallSupply ρ α :=
  fun i hi => relWitnessed_of_bounded hρ (hb i hi)

/-- The wall supply at every chart index up to the third epsilon number above the base. -/
theorem wallSupply_thirdEps {ρ d e t α : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (K : NextEps e t) (αt : α ≤ t) :
    DotRelativeLocalCompletion.WallSupply ρ α :=
  wallSupply_of_bounded hρ fun _ hi => boundedExceptions_thirdEps hρ H J K (hi.trans_le αt)

end LogicUnity.CrossRepo.RelativeWallWitness

#print axioms LogicUnity.CrossRepo.RelativeWallWitness.thirdEps_window
#print axioms LogicUnity.CrossRepo.RelativeWallWitness.wallSupply_of_bounded
#print axioms LogicUnity.CrossRepo.RelativeWallWitness.wallSupply_thirdEps
