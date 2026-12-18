import LogicUnity.CrossRepo.DotLinkSixRelativeNormalization
import LogicUnity.CrossRepo.DotLinkSixRelativeTerminal
import LogicUnity.CrossRepo.DotLinkSixRelativeMinimum
import LogicUnity.CrossRepo.RelativeWallWitnessWindow

namespace LogicUnity.CrossRepo.DotLinkSixRelativeRecursion
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O)
open RnCarlson2016Part1Sec2 (AddIndec)
open DotWilkenHeight RelativeKappaWallRecurrence RelativeRowTwoSkeleton
open RelativeOrderReductionChart RelativeOrderReductionExpand
open DotRelativeOrderReduction DotRelativeLocalCompletion
open DotLinkSixRelativeNormalization DotLinkSixRelativeTerminal DotLinkSixRelativeMinimum
open RelativeWallWitness RelativeRowTwoLaws

/-- Uniform relative chain recursion, with only the exceptionally
indexed geometric chart data as external ingredients. -/
theorem least_relative_chain_recurses {ρ t : O} (p : AddIndec ρ) {d : ℕ}
    (first : IsLeast {z : O | RelativeChainTop ρ (d+1) z} t)
    (chart : ∀ α, HasRelKappa ρ α → relKappa ρ α=relRoot ρ t →
        ρ*(ω:O)^α=α → ChartHyp ρ α ∧ RelBlockLaws ρ (relKappa ρ α) t) :
    ∃ α, ∃ ν, HasRelKappa ρ α ∧ relKappa ρ α=relRoot ρ t ∧ ρ*(ω:O)^α=α ∧
      ν=relNuVal ρ (relKappa ρ α) t (relMuVal ρ (relKappa ρ α) t) ∧
      IsLeast {u : O | RelativeChainTop α d u} (rlow ρ α ν t) := by
  obtain ⟨α,K,root,ex⟩ := least_relative_chain_exceptional_index p first
  obtain ⟨C,B⟩ := chart α K root ex
  have bounded : BoundedExceptions ρ α := by
    intro i hi _ _
    rcases hi.lt_or_eq with lt|rfl
    · exact boundedReach_of_lt_hasRelKappa K lt
    · exact B.lh.boundedReach (DotAnswerCoreWall.rel1_laws p.pos)
  have W : WallSupply ρ α := wallSupply_of_bounded p (fun _ ia _ ji => bounded _ (ji.trans ia.le))
  let ν := relNuVal ρ (relKappa ρ α) t (relMuVal ρ (relKappa ρ α) t)
  obtain ⟨f,S,E,last⟩ := first.1
  obtain ⟨front,reach,grid⟩ := least_chain_terminal_data p.pos first B C.T S E last
  have start0 : BlockStart ρ (relKappa ρ α) t ν (relLh2 ρ ν) :=
    skeleton_block_start p.pos B le_rfl
  have start : BlockStart ρ (relKappa ρ α) t ν t := reach ▸ start0
  exact ⟨α,ν,K,root,ex,rfl,least_relative_tail_in_chart C W start first S E front last grid⟩

#print axioms least_relative_chain_recurses
end LogicUnity.CrossRepo.DotLinkSixRelativeRecursion
