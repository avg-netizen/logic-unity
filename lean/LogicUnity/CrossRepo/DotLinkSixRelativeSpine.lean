import LogicUnity.CrossRepo.DotLinkSixRelativeRecursion
import LogicUnity.CrossRepo.RelativeChartHypBounded

namespace LogicUnity.CrossRepo.DotLinkSixRelativeSpine
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O)
open RnKappaIndex (IsLh)
open RnCarlson2016Part1Sec2 (AddIndec)
open DotWilkenHeight RelativeKappaWallRecurrence RelativeRowTwoSkeleton
open RelativeOrderReductionChart DotRelativeCellExpand
open DotLinkSixRelativeNormalization DotLinkSixRelativeTerminal DotLinkSixRelativeRecursion
open DotLinkSixRelativeWall RelativeWallWitness RelativeChartHypBounded
open RelativeBelowEpsilon (NextEps)
open NativeMuFirstLevel (relativeChainTop_pair)
open HeightStopsTerminalCaps (nextEps)
open NativeMuFirstLevel (nextEps_spec)
open DotRelativeLocalCompletion RelativeOrderReductionExpand
open RelativeBelowEpsilonCaps (addIndec_of_eps)

/-- Exact relative nested reduction, with the chart hypotheses now
discharged by the exceptional chart theorem and the first-chain witness. -/
theorem least_relative_chain_recurses_exact {ρ t : O} (p : AddIndec ρ) {d : ℕ}
    (first : IsLeast {z : O | RelativeChainTop ρ (d+1) z} t) :
    ∃ α ν u, HasRelKappa ρ α ∧ relKappa ρ α=relRoot ρ t ∧
      ρ<α ∧ (ω:O)^α=α ∧ rchart ρ α ν u=t ∧
      IsLeast {z : O | RelativeChainTop α d z} u := by
  have bounded {α : O} (K : HasRelKappa ρ α) (root : relKappa ρ α=relRoot ρ t) :
      BoundedExceptions ρ α := by
    intro i hi _ _
    rcases hi.lt_or_eq with lt|rfl
    · exact boundedReach_of_lt_hasRelKappa K lt
    · have W : IsLh (DotAnswerCoreWall.rel1 ρ) (relKappa ρ i) t :=
        root.symm ▸ (least_relative_chain_is_witnessed_wall p.pos first).1
      exact W.boundedReach (DotAnswerCoreWall.rel1_laws p.pos)
  have chart (α : O) (K : HasRelKappa ρ α) (root : relKappa ρ α=relRoot ρ t)
      (ex : ρ*(ω:O)^α=α) :
      ChartHyp ρ α ∧ RelBlockLaws ρ (relKappa ρ α) t := by
    have b := bounded K root
    have W : IsLh (DotAnswerCoreWall.rel1 ρ) (relKappa ρ α) t :=
      root.symm ▸ (least_relative_chain_is_witnessed_wall p.pos first).1
    exact ⟨chartHyp_of_exceptional p ex (fun _ ia _ ji=>b _ (ji.trans ia.le)),
      relLh_eq_of_isLh W ▸ blockLaws_of_exceptional p ex b⟩
  obtain ⟨α,ν,K,root,ex,V,L⟩ := least_relative_chain_recurses p first chart
  obtain ⟨big,eps⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p ex
  obtain ⟨C,B⟩ := chart α K root ex
  have D := least_chain_top_divisible first B.pos (DotAnswerCoreWall.rel1_le B.lh.1) C.T
  have N := nuVal_mem_nuSet p.pos B (show relMuVal ρ (relKappa ρ α) t≤
    relMuVal ρ (relKappa ρ α) t from le_rfl)
  exact ⟨α,ν,_,K,root,big,eps,(grid_lower_exact C (V.symm ▸ N.2.1)
    (V.symm ▸ N.1.2) D).2,L⟩

/-- Explicit finite base-change spine of an actual first chain.
Each level gives the next epsilon base and the chart reconstructing the
outer top; the final level is the published first pair. -/
inductive RelativeFirstSpine : O → ℕ → O → Prop where
  | pair {ρ : O} :
      RelativeFirstSpine ρ 0 (nextEps ρ * (ω+1))
  | step {ρ α ν u t : O} {d : ℕ} :
      HasRelKappa ρ α → relKappa ρ α=relRoot ρ t → ρ<α → (ω:O)^α=α →
      rchart ρ α ν u=t → RelativeFirstSpine α d u → RelativeFirstSpine ρ (d+1) t

theorem least_relative_chain_has_spine {ρ t : O} {d : ℕ} (p : AddIndec ρ)
    (first : IsLeast {z : O | RelativeChainTop ρ d z} t) :
    RelativeFirstSpine ρ d t := by
  induction d generalizing ρ t with
  | zero =>
    obtain ⟨pair,least⟩ := DotRelativeFirstPairResolved.firstPair_nextEps p (nextEps_spec ρ)
    have L : IsLeast {z : O | RelativeChainTop ρ 0 z} (nextEps ρ*(ω+1)) := by
      refine ⟨relativeChainTop_pair pair.1 pair.2,?_⟩
      intro z Z
      obtain ⟨f,S,E,last⟩ := Z
      exact last ▸ (least _ _ ⟨S (nativeChainFirst_lt_last 0),E _ _ (nativeChainFirst_le _)⟩).2
    exact (L.unique first) ▸ RelativeFirstSpine.pair
  | succ d ih =>
    obtain ⟨α,ν,u,K,R,big,eps,lift,C⟩ := least_relative_chain_recurses_exact p first
    exact RelativeFirstSpine.step K R big eps lift (ih (addIndec_of_eps eps) C)

#print axioms least_relative_chain_recurses_exact
#print axioms least_relative_chain_has_spine
end LogicUnity.CrossRepo.DotLinkSixRelativeSpine
