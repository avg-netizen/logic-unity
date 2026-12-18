import LogicUnity.CrossRepo.DotLinkSixFixedCap
import LogicUnity.CrossRepo.DotLinkSixRelativeTripleMu

namespace LogicUnity.CrossRepo.DotLinkSixRelativeMuInduction
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2)
open RnCarlson2016Part1Sec2 (AddIndec)
open DotWilkenHeight DotLinkSixCanonicalChains RelativeKappaWallRecurrence
open RelativeRowTwoSkeleton RelativeRowTwoLaws RelativeWallWitness
open RelativeChartHypBounded RelativeMuFirstLevel
open DotLinkSixRelativeWall RelativeOrderReductionChart RelativeOrderReductionExpand
open DotLinkSixRelativeFirstFixed DotLinkSixNonterminalNoExit DotRelativeFirstProject
open DotRelativeLocalCompletion DotRelativeOrderReduction
open DotLinkSixRelativeTerminal DotLinkSixRelativeMinimum DotLinkSixFixedCap
open DotLinkSixRelativeTripleMu
open NativeMuFirstLevel (opow_exp_lt_iff mul_absorb)

/-- The μ part of the relative chain-length induction: if the
shorter exceptional index is fixed, the outer μ equals it exactly. -/
theorem relative_first_mu_of_inner_fixed {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    let α := firstIndex ρ p (d+1)
    let pα := RelativeBelowEpsilonCaps.addIndec_of_eps
      (DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p (firstIndex_spec ρ p (d+1)).2.2).2
    let e := firstIndex α pα d
    relKappa α e=e →
      relMuVal ρ (relKappa ρ α) (firstTop ρ (d+1))=e := by
  intro α pα e efix
  let t := firstTop ρ (d+1)
  let k := relKappa ρ α
  let μ := relMuVal ρ k t
  let u := firstTop α d
  have T := firstTop_spec p.pos (d+1)
  have U := firstTop_spec pα.pos d
  obtain ⟨K,root,ex⟩ := firstIndex_spec ρ p (d+1)
  obtain ⟨ra,eps⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p ex
  obtain ⟨Ke,Re,Ee⟩ := firstIndex_spec α pα d
  obtain ⟨αe,ee⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon pα Ee
  have eRoot : relRoot α u=e := Re.symm.trans efix
  have wall : RnKappaIndex.IsLh (rel1 ρ) k t := by
    change RnKappaIndex.IsLh (rel1 ρ) (relKappa ρ (firstIndex ρ p (d+1))) (firstTop ρ (d+1))
    exact root.symm ▸ (least_relative_chain_is_witnessed_wall p.pos T).1
  have bdd : BoundedExceptions ρ α := by
    intro i hi _ _
    rcases hi.lt_or_eq with lt|eq
    · exact boundedReach_of_lt_hasRelKappa K lt
    · rw [eq]; exact wall.boundedReach (DotAnswerCoreWall.rel1_laws p.pos)
  have C := chartHyp_of_exceptional p ex (fun _ lt _ le => bdd _ (le.trans lt.le))
  have W := wallSupply_of_bounded p (fun _ lt _ le => bdd _ (le.trans lt.le))
  have eqL := relLh_eq_of_isLh wall
  have B : RelBlockLaws ρ k t := eqL ▸ blockLaws_of_exceptional p ex bdd
  have lim := relKappa_isLimit_of_eps p ra eps bdd
  have dbl : k+k≤t := wall.2 (exceptional_double_reach p ex
    (fun _ lt _ le => bdd _ (le.trans lt.le)))
  have hμ := relMuVal_addIndecomp p.pos B dbl
  have ind : IsPrincipal (· + ·) μ := fun x y xμ yμ =>
    ((add_lt_add_iff_left x).2 yμ).trans_eq (hμ.2 x xμ)
  obtain ⟨η,hη⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 ind).resolve_left hμ.1.ne'
  have Me : e≤μ := by
    by_contra! lt
    have hηe : η<e := (opow_exp_lt_iff ee).1 (hη.trans_lt lt)
    have low := (relPowerCap_ridx_and_terminal_lt_fixed C W B eps lim hη αe ee Ke efix hηe).2
    obtain ⟨f,S,E,last⟩ := T.1
    obtain ⟨front,reach,grid⟩ := least_chain_terminal_data p.pos T B C.T S E last
    let v := relNuVal ρ k t μ
    have G : BlockStart ρ k t v (relLh2 ρ v) := skeleton_block_start p.pos B le_rfl
    have eqcap := (least_relative_tail_in_chart C W (Eq.mp (congrArg (BlockStart ρ k t v) reach) G) T S E front last grid).unique U
    have eu : e≤u := eRoot ▸ relRoot_le (DotAnswerCoreWall.rel1_refl α u)
    exact low.not_ge (eu.trans_eq eqcap.symm)
  rcases Me.lt_or_eq with bad|eq
  swap
  · exact eq.symm
  exfalso
  have eo : (ω:O)^e<μ := ee.trans_lt bad
  let q := relPowerWidthIdx ρ k t e
  let v := relNuVal ρ k t e
  let V := relNuVal ρ k t (e+1)
  let c := α*q
  let l := rchart ρ α v
  have qbig : e≤q := exponent_le_relative_power_width C W B lim eo
  have width := relPowerWidthIdx_mul p.pos B eo
  rw [ee] at width
  have vend : V=v+k*q := by
    rw [width]
    exact (relNuWidth_endpoint p.pos B bad).symm
  have ce : l c=V := by
    change rchart ρ α v (α*q)=V
    rw [←add_zero (α*q),rchart_mul_add _ C.ap,relKappa_zero,add_zero]
    exact vend.symm
  have ea : α*e=e := mul_absorb eps ee αe
  have ec : e≤c := ea.symm.trans_le (mul_le_mul_right qbig _)
  have eu : rel1 α e u := eRoot ▸ relRoot_reaches α u
  have uc : u≤c :=
    relative_nonterminal_bounds_component C W B eps (pα.pos.trans αe) bad
      (pα.pos.trans αe) ec ce eu
  obtain ⟨j,wj⟩ := relNuWidth_grid p.pos B eo
  rw [ee] at wj
  have qj : q=j+1 := ((mul_le_mul_iff_right₀ B.pos).1 (width.trans wj).le).antisymm
    ((mul_le_mul_iff_right₀ B.pos).1 (width.trans wj).ge)
  obtain ⟨g,S,F,last⟩ := U.1
  have uc' : u<c := uc.lt_of_ne fun eq=>by
    have cp : c=α*(j+1) := by change α*q=_; rw [qj]
    have lt := (S (nativeChainFirst_lt_last d)).trans_eq (last.trans (eq.trans cp))
    exact no_proper_rel2_into_succ_multiple C.ap lt
      ((last.trans (eq.trans cp)) ▸ F _ _ (nativeChainFirst_le _))
  have sm : StrictMono l := rchart_strictMono C.hk C.ap
  have bar (z : O) (zc : z<c) : l z∈relBlockJBar ρ k t e := by
    unfold relBlockJBar
    rw [if_pos bad]
    exact ⟨rchart_base_le _,(sm zc).trans_eq ce⟩
  have gp i := relative_chain_positive_grid C.ap S F i
  have gu i : g i≤u := (S.monotone (nativeChain_le_last i)).trans_eq last
  have Vg i : l (g i)<V := (sm ((gu i).trans_lt uc')).trans_eq ce
  have vD := (nuVal_mem_nuSet p.pos B bad.le).2.1
  have lD i := rchart_grid_dvd C vD (gp i).2
  have step : V=relLh2 ρ v+k := relNuVal_succ_eq_lh2_add_kappa p.pos B bad
  have low i : l (g i)≤relLh2 ρ v := by
    obtain ⟨j,hj⟩ := (nuVal_le_lh2_le_L p.pos B bad.le).2.2
    change relLh2 ρ v=k*j at hj
    have lt := Vg i
    rw [step,hj] at lt
    rw [hj]; exact le_mul_of_dvd_lt_add (lD i) lt
  have r0 i := (rel2_nuVal_iff_mem_blockJ_dvd p.pos B bad.le).2
    ⟨⟨rchart_base_le _,low i⟩,lD i⟩
  let f : Fin ((d+1)+2)→O := Fin.cases v (l ∘ g)
  have s : StrictMono f := by
    intro i j lt
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (lt_irrefl _ lt).elim
      | succ j => exact (DotRelativeProjectCover.rchart_zero' C.ap).symm.trans_lt (sm (gp j).1)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) lt).elim
      | succ j => exact sm (S (Fin.succ_lt_succ_iff.1 lt))
  have R (i j : Fin ((d+1)+2)) (le : i≤j) : rel2 ρ (f i) (f j) := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact rel2_refl _ _
      | succ j => exact r0 j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Nat.not_succ_le_zero _ le).elim
      | succ j => exact (chart_order_reduction_bar C W B bad.le (gp i).1
          (bar _ ((gu j).trans_lt uc'))).2.1 (F i j (Fin.succ_le_succ_iff.1 le))
  have le : t≤l u := T.2 ⟨f,s,R,congrArg l last⟩
  have Vt : V≤t := (nuVal_mem_nuSet p.pos B (Order.add_one_le_of_lt bad)).1.2
  exact (((sm uc').trans_eq ce).trans_le Vt).not_ge le

/-- The exact μ calculation for the first relative four-chain is
unconditional: the inner three-chain index is fixed. -/
theorem relative_first_four_mu_exact {ρ : O} (p : AddIndec ρ) :
    let α := firstIndex ρ p 2
    let pα := RelativeBelowEpsilonCaps.addIndec_of_eps
      (DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p (firstIndex_spec ρ p 2).2.2).2
    relMuVal ρ (relKappa ρ α) (firstTop ρ 2)=firstIndex α pα 1 :=
  relative_first_mu_of_inner_fixed p 1 (first_relative_triple_index_fixed _).2

#print axioms relative_first_mu_of_inner_fixed
#print axioms relative_first_four_mu_exact
end LogicUnity.CrossRepo.DotLinkSixRelativeMuInduction
