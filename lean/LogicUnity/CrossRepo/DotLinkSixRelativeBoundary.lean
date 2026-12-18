import LogicUnity.CrossRepo.RelativeMuFirstLevel
import LogicUnity.CrossRepo.DotWilkenHeightClosedBoundary

namespace LogicUnity.CrossRepo.DotLinkSixRelativeBoundary
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2)
open DotWilkenHeight RelativeKappaWallRecurrence RelativeRowTwoSkeleton RelativeRowTwoLaws
open RelativeOrderReductionChart RelativeOrderReductionExpand DotRelativeProjectCover
open RelativeMuFirstLevel

/-- Exact equivalence at the omitted right endpoint of a nonterminal
relative chart. This is the closed-boundary step, not a no-exit theorem
past the endpoint. -/
theorem relative_nonterminal_closed_boundary {ρ α L ξ a : O}
    (C : ChartHyp ρ α) (W : DotRelativeLocalCompletion.WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L)
    (ep : (ω:O)^α=α) (ξμ : ξ<relMuVal ρ (relKappa ρ α) L) (pa : 0<a)
    (aV : rchart ρ α (relNuVal ρ (relKappa ρ α) L ξ) a <
      relNuVal ρ (relKappa ρ α) L (ξ+1)) :
    let v := relNuVal ρ (relKappa ρ α) L ξ
    let V := relNuVal ρ (relKappa ρ α) L (ξ+1)
    ∃ b, rchart ρ α v b=V ∧
      (rel1 α a b ↔ rel1 ρ (rchart ρ α v a) V) ∧
      (rel2 α a b ↔ rel2 ρ (rchart ρ α v a) V) := by
  intro v V
  let k := relKappa ρ α
  let M := relLh2 ρ v
  let chart := rchart ρ α v
  have p := C.p
  have ap := C.ap
  have k0 := kappa_pos C.hk ap
  have sm : StrictMono chart := rchart_strictMono C.hk ap
  have vD := (nuVal_mem_nuSet p B ξμ.le).2.1
  have Vdata := nuVal_mem_nuSet p B (Order.add_one_le_of_lt ξμ)
  have data := nuVal_le_lh2_le_L p B ξμ.le
  obtain ⟨q,Q⟩ := DotAnswerCoreWall.on_grid k0 vD data.2.2 data.1
  change M=v+k*q at Q
  have step : V=M+k := relNuVal_succ_eq_lh2_add_kappa p B ξμ
  let b := α*(q+1)
  have chartb : chart b=V := by
    rw [step,Q,add_assoc,←mul_add_one]
    change rchart ρ α v (α*(q+1))=v+k*(q+1)
    rw [←add_zero (α*(q+1)),rchart_mul_add _ ap,relKappa_zero,add_zero]
  have ab : a<b := sm.lt_iff_lt.1 (aV.trans_eq chartb.symm)
  have limα : Order.IsSuccLimit α := NativeMuFirstLevel.eps_limit ep ap
  have lim : Order.IsSuccLimit b := Ordinal.isSuccLimit_mul_left limα
    ((bot_le : (0:O)≤q).trans_lt (lt_add_one q))
  have bar (z : O) (zb : z<b) : chart z ∈ relBlockJBar ρ k L ξ := by
    unfold relBlockJBar
    rw [if_pos ξμ]
    exact ⟨rchart_base_le _,(sm zb).trans_eq chartb⟩
  let S := Set.Ico a b
  letI : Nonempty S := ⟨⟨a,le_rfl,ab⟩⟩
  have sSupS : (⨆ z:S,z.val)=b := by
    apply le_antisymm (Ordinal.iSup_le fun z:S=>z.2.2.le)
    apply le_of_forall_lt
    intro x xb
    let z := max a (x+1)
    have zb : z<b := max_lt ab (lim.add_one_lt xb)
    exact ((lt_add_one x).trans_le (le_max_right a _)).trans_le
      (Ordinal.le_iSup (fun z:S=>z.val) ⟨z,le_max_left _ _,zb⟩)
  have vLe : v≤⨆ z:S,chart z.val :=
    (rchart_base_le a).trans (Ordinal.le_iSup (fun z:S=>chart z.val) ⟨a,le_rfl,ab⟩)
  have supChart : (⨆ z:S,chart z.val)=chart b := by
    refine le_antisymm (Ordinal.iSup_le fun z:S=>sm.monotone z.2.2.le) ?_
    apply (rchart_le_iff p C.hk ap vLe).2
    rw [←sSupS]
    exact Ordinal.iSup_le fun z:S=>
      (rchart_le_iff p C.hk ap vLe).1 (Ordinal.le_iSup (fun z:S=>chart z.val) z)
  have agree (z : S) : rel1 α a z.val ↔ rel1 ρ (chart a) (chart z.val) :=
    (chart_order_reduction_bar C W B ξμ.le pa (bar z.val z.2.2)).1
  have first : rel1 α a b ↔ rel1 ρ (chart a) V := by
    constructor
    · intro H
      rw [←chartb,←supChart,←sSup_range]
      apply rel1_sSup (Set.range_nonempty _) ⟨chart b,by
        rintro _ ⟨z,rfl⟩; exact (sm z.2.2).le⟩
      rintro _ ⟨z,rfl⟩
      exact (agree z).1 (relative_first_between z.2.1 z.2.2.le H)
    · intro H
      rw [←sSupS,←sSup_range]
      apply rel1_sSup (Set.range_nonempty _) ⟨b,by
        rintro _ ⟨z,rfl⟩; exact z.2.2.le⟩
      rintro _ ⟨z,rfl⟩
      exact (agree z).2 (relative_first_between (sm.monotone z.2.1)
        ((sm z.2.2).trans_eq chartb).le H)
  refine ⟨b,chartb,first,?_⟩
  exact iff_of_false (no_proper_rel2_into_succ_multiple ap ab) (Vdata.2.2 _ aV)

#print axioms relative_nonterminal_closed_boundary
end LogicUnity.CrossRepo.DotLinkSixRelativeBoundary
