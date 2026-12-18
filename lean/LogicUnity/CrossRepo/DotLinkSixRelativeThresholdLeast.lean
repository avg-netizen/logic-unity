import LogicUnity.CrossRepo.DotLinkSixRankHost
import LogicUnity.CrossRepo.DotLinkSixRelativeMuExact

namespace LogicUnity.CrossRepo.DotLinkSixRelativeThresholdLeast
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2)
open RnCarlson2016Part1Sec2 (AddIndec)
open DotWilkenHeight DotLinkSixCanonicalChains RelativeKappaWallRecurrence
open RelativeRowTwoSkeleton RelativeRowTwoLaws RelativeWallWitness
open RelativeChartHypBounded RelativeMuFirstLevel RelativeOrderReductionChart RelativeOrderReductionExpand
open DotRelativeLocalCompletion DotRelativeOrderReduction DotRelativeProjectCover DotRelativeFirstProject
open DotLinkSixRankHost DotLinkSixRelativeMuExact DotLinkSixRelativeWall
open RelativeBelowEpsilonCaps (addIndec_of_eps)

theorem extend_relative_terminal_chain {ρ α L u : O} (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L) {d : ℕ}
    (U : RelativeChainTop α d u)
    (cap : rchart ρ α (relNuVal ρ (relKappa ρ α) L (relMuVal ρ (relKappa ρ α) L)) u≤
      relLh2 ρ (relNuVal ρ (relKappa ρ α) L (relMuVal ρ (relKappa ρ α) L))) :
    ∃ t≤L, RelativeChainTop ρ (d+1) t := by
  let μ := relMuVal ρ (relKappa ρ α) L
  let v := relNuVal ρ (relKappa ρ α) L μ
  let l := rchart ρ α v
  obtain ⟨g,S,F,last⟩ := U
  have B' : BlockStart ρ (relKappa ρ α) L v (relLh2 ρ v) := skeleton_block_start C.p B le_rfl
  have sm : StrictMono l := rchart_strictMono C.hk C.ap
  have gp i := relative_chain_positive_grid C.ap S F i
  have le i : l (g i)≤relLh2 ρ v :=
    (sm.monotone ((S.monotone (nativeChain_le_last i)).trans_eq last)).trans cap
  let f : Fin ((d+1)+2)→O := Fin.cases v (l ∘ g)
  have fs : StrictMono f := by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (lt_irrefl _ h).elim
      | succ j => exact (rchart_zero' C.ap).symm.trans_lt (sm (gp j).1)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) h).elim
      | succ j => exact sm (S (Fin.succ_lt_succ_iff.1 h))
  have FR (i j : Fin ((d+1)+2)) (h : i≤j) : rel2 ρ (f i) (f j) := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact rel2_refl _ _
      | succ j => exact B'.second _ (rchart_base_le _) (le j) (rchart_grid_dvd C B'.dvd (gp j).2)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Nat.not_succ_le_zero _ h).elim
      | succ j => exact (chart_order_reduction C W B' (gp i).1 (le j)).2.1 (F i j (Fin.succ_le_succ_iff.1 h))
  exact ⟨l u,cap.trans B'.top,⟨f,fs,FR,congrArg l last⟩⟩

noncomputable def relMuAt (ρ α : O) : O :=
  relMuVal ρ (relKappa ρ α) (relLh ρ (relKappa ρ α))

/-- Uniform native-relative least-threshold law on the actual
relative rows. The earlier μ comparisons do not assume fixedness. -/
theorem firstIndex_succ_isLeast_relative_mu {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    IsLeast {β : O | ∃ ep : (ω:O)^β=β, ρ<β ∧
      firstIndex β (addIndec_of_eps ep) d≤relMuAt ρ β} (firstIndex ρ p (d+1)) := by
  let α := firstIndex ρ p (d+1)
  let t := firstTop ρ (d+1)
  have T := firstTop_spec p.pos (d+1)
  obtain ⟨K,root,ex⟩ := firstIndex_spec ρ p (d+1)
  obtain ⟨ra,eps⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p ex
  have wall : RnKappaIndex.IsLh (rel1 ρ) (relKappa ρ α) t := by
    change RnKappaIndex.IsLh (rel1 ρ) (relKappa ρ (firstIndex ρ p (d+1))) (firstTop ρ (d+1))
    exact root.symm ▸ (least_relative_chain_is_witnessed_wall p.pos T).1
  refine ⟨⟨eps,ra,?_⟩,?_⟩
  · unfold relMuAt
    rw [relLh_eq_of_isLh wall]
    exact (relative_first_mu_exact p d).ge
  · intro β B
    obtain ⟨ep,rb,μbig⟩ := B
    by_contra! ba
    have bdd : BoundedExceptions ρ β := fun _ le _ _ =>
      boundedReach_of_lt_hasRelKappa K (le.trans_lt ba)
    have St := (chartHyp_of_exceptional p (exceptional_of_later_epsilon p rb ep)
      (fun _ lt _ le=>bdd _ (le.trans lt.le))).T
    obtain ⟨C,W,B,lim,dbl⟩ := bundle_of_bounded_smallIntervals p rb ep bdd St
    obtain ⟨u,U,uc⟩ := (relative_terminal_host_rank_threshold C W B ep lim dbl d).2 μbig
    obtain ⟨t',tb,T'⟩ := extend_relative_terminal_chain C W B U uc
    have bad := (tb.trans_lt (relLh_lt_relKappa_of_lt p.pos K ba)).trans_le
      (DotAnswerCoreWall.rel1_le wall.1)
    exact bad.not_ge (T.2 T')

#print axioms extend_relative_terminal_chain
#print axioms firstIndex_succ_isLeast_relative_mu
end LogicUnity.CrossRepo.DotLinkSixRelativeThresholdLeast
