import LogicUnity.CrossRepo.DotLinkSixCanonicalChains
import LogicUnity.CrossRepo.RelativeMuFirstLevel
import LogicUnity.CrossRepo.RelativeChartHypBounded

namespace LogicUnity.CrossRepo.DotLinkSixRelativeFirstFixed
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel2 rel1)
open DotWilkenHeight DotLinkSixCanonicalChains RelativeKappaWallRecurrence
open RnCarlson2016Part1Sec2 (AddIndec)
open RelativeRowTwoSkeleton RelativeRowTwoLaws RelativeWallWitness
open RelativeChartHypBounded RelativeMuFirstLevel
open DotLinkSixRelativeWall RelativeOrderReductionChart RelativeOrderReductionExpand
open DotLinkSixRelativeRecursion DotLinkSixRelativeNormalization
open NativeMuFirstLevel (relativeChainTop_pair nextEps_spec)
open HeightStopsTerminalCaps (nextEps)

/-- The first relative three-chain index is fixed at every base.
Existence supplies the component, its least chain is a boundedness
certificate, and the general exceptional chart supplies the geometry. -/
theorem first_relative_triple_index_fixed {ρ : O} (p : AddIndec ρ) :
    let α := firstIndex ρ p 1
    (∀ x<α, relLh ρ (relKappa ρ x)<α) ∧ relKappa ρ α=α := by
  intro α
  let t := firstTop ρ 1
  have T := firstTop_spec p.pos 1
  obtain ⟨K,root,ex⟩ := firstIndex_spec ρ p 1
  obtain ⟨ra,eps⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p ex
  have w := (least_relative_chain_is_witnessed_wall p.pos T).1
  have wall : RnKappaIndex.IsLh (rel1 ρ) (relKappa ρ α) t := root.symm ▸ w
  have bd : BoundedExceptions ρ α := by
    intro i hi _ _
    rcases hi.lt_or_eq with h|eq
    · exact boundedReach_of_lt_hasRelKappa K h
    · rw [eq]
      exact wall.boundedReach (DotAnswerCoreWall.rel1_laws p.pos)
  have chart (β : O) (rb : ρ<β) (ba : β≤α) (eb : (ω:O)^β=β) :
      RelativeRowTwoSkeleton.RelSmallIntervals ρ (relKappa ρ β) :=
    (chartHyp_of_exceptional p (exceptional_of_later_epsilon p rb eb)
      (fun i ib j ji=>bd j (ji.trans (ib.le.trans ba)))).T
  refine relKappa_fixed_of_mu_lt_below p ra eps bd
    (fun β rb ba eb=>chart β rb ba.le eb) ?_
  intro β rb ba eb
  by_contra! big
  let L := relLh ρ (relKappa ρ β)
  obtain ⟨C,W,B,lim,double⟩ :=
    bundle_of_bounded_smallIntervals p rb eb (fun i ib=>bd i (ib.trans ba.le))
      (chart β rb ba.le eb)
  obtain ⟨p01,p12,upper,R01,R12⟩ := relTerminal_host_of_next_le_mu C W B eb lim double big
  let v := relNuVal ρ (relKappa ρ β) L (relMuVal ρ (relKappa ρ β) L)
  let f : Fin 3→O := ![v,rchart ρ β v (nextEps β*ω),rchart ρ β v (nextEps β*(ω+1))]
  have s : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i <;> assumption
  have ee : ∀ i j,i≤j → rel2 ρ (f i) (f j) := by
    intro i j ij
    fin_cases i <;> fin_cases j <;> first | exact rel2_refl _ _ | exact R01 | exact R12 |
      exact relative_second_trans p.pos R01 R12 | exact (by decide : ¬(_ : Fin 3)≤_).elim ij
  have q : RelativeChainTop ρ 1 (f nativeChainLast) := ⟨f,s,ee,rfl⟩
  have tU : t≤f nativeChainLast := T.2 q
  have U : f nativeChainLast≤L := upper.trans (nuVal_le_lh2_le_L p.pos B le_rfl).2.1
  have sep : L<relKappa ρ α := relLh_lt_relKappa_of_lt p.pos K ba
  exact (sep.trans_le (DotAnswerCoreWall.rel1_le wall.1)).not_ge (tU.trans U)

/-- Exact terminal chart of the first relative three-chain.
This identifies its reduced endpoint without asserting the
unproved equality for the number of outer blocks. -/
theorem first_relative_triple_chart_exact {ρ : O} (p : AddIndec ρ) :
    let α := firstIndex ρ p 1
    let t := firstTop ρ 1
    let ν := relNuVal ρ (relKappa ρ α) t (relMuVal ρ (relKappa ρ α) t)
    rlow ρ α ν t=nextEps α*(ω+1) ∧ nextEps α≤relMuVal ρ (relKappa ρ α) t := by
  intro α t ν
  have T := firstTop_spec p.pos 1
  have chart (β : O) (K : HasRelKappa ρ β) (root : relKappa ρ β=relRoot ρ t)
      (ex : ρ*(ω:O)^β=β) : ChartHyp ρ β ∧ RelBlockLaws ρ (relKappa ρ β) t := by
    have wall : RnKappaIndex.IsLh (rel1 ρ) (relKappa ρ β) t :=
      root.symm ▸ (least_relative_chain_is_witnessed_wall p.pos T).1
    have bd : BoundedExceptions ρ β := by
      intro i hi _ _
      rcases hi.lt_or_eq with h|eq
      · exact boundedReach_of_lt_hasRelKappa K h
      · rw [eq]; exact wall.boundedReach (DotAnswerCoreWall.rel1_laws p.pos)
    exact ⟨chartHyp_of_exceptional p ex (fun _ h _ jh=>bd _ (jh.trans h.le)),
      relLh_eq_of_isLh wall ▸ blockLaws_of_exceptional p ex bd⟩
  obtain ⟨β,v,K,R,ex,V,L⟩ := least_relative_chain_recurses p T chart
  obtain ⟨Kα,Rα,exα⟩ := firstIndex_spec ρ p 1
  have e : β=α := by
    have z := congrArg (relativeIndex ρ) (R.trans Rα.symm)
    rw [(isKappaIndex_iff_relativeIndex.1 (relKappa_spec K)).2,
      (isKappaIndex_iff_relativeIndex.1 (relKappa_spec Kα)).2] at z
    exact Ordinal.lift_inj.1 z
  subst β
  change v=ν at V
  subst v
  obtain ⟨big,eps⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p exα
  have aρ := RelativeBelowEpsilonCaps.addIndec_of_eps eps
  obtain ⟨P,LP⟩ := DotRelativeFirstPairResolved.firstPair_nextEps aρ (nextEps_spec α)
  have L' : IsLeast {z : O | RelativeChainTop α 0 z} (nextEps α*(ω+1)) := by
    refine ⟨relativeChainTop_pair P.1 P.2,?_⟩
    intro z Z
    obtain ⟨f,S,E,last⟩ := Z
    exact last ▸ (LP _ _ ⟨S (nativeChainFirst_lt_last 0),E _ _ (nativeChainFirst_le _)⟩).2
  have eq := L.unique L'
  obtain ⟨C,B⟩ := chart α Kα Rα exα
  have wall : RnKappaIndex.IsLh (rel1 ρ) (relKappa ρ α) t :=
    Rα.symm ▸ (least_relative_chain_is_witnessed_wall p.pos T).1
  have hb : BoundedExceptions ρ α := by
    intro i hi _ _
    rcases hi.lt_or_eq with lt|rfl
    · exact boundedReach_of_lt_hasRelKappa Kα lt
    · exact wall.boundedReach (DotAnswerCoreWall.rel1_laws p.pos)
  have W := wallSupply_of_bounded p (fun _ h _ ih=>hb _ (ih.trans h.le))
  obtain ⟨_,_,_,lim,double⟩ := bundle_of_bounded_smallIntervals p big eps hb C.T
  rw [relLh_eq_of_isLh wall] at double
  have Vν := nuVal_mem_nuSet p.pos B (show relMuVal ρ (relKappa ρ α) t≤
    relMuVal ρ (relKappa ρ α) t from le_rfl)
  have top : rchart ρ α ν (nextEps α*(ω+1))≤t :=
    (rchart_le_iff p.pos C.hk C.ap Vν.1.2).2 eq.symm.le
  exact ⟨eq,next_le_mu_of_relTerminal_host C W B eps lim double P.1 P.2 top⟩

#print axioms first_relative_triple_index_fixed
#print axioms first_relative_triple_chart_exact
end LogicUnity.CrossRepo.DotLinkSixRelativeFirstFixed
