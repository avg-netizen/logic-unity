import LogicUnity.CrossRepo.DotLinkSixRelativeFirstFixed
import LogicUnity.CrossRepo.DotLinkSixNonterminalNoExit

namespace LogicUnity.CrossRepo.DotLinkSixRelativeTripleMu
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2)
open RnCarlson2016Part1Sec2 (AddIndec)
open DotWilkenHeight DotLinkSixCanonicalChains RelativeKappaWallRecurrence
open RelativeRowTwoSkeleton RelativeRowTwoLaws RelativeWallWitness
open RelativeChartHypBounded RelativeMuFirstLevel
open DotLinkSixRelativeWall RelativeOrderReductionChart RelativeOrderReductionExpand
open DotLinkSixRelativeFirstFixed DotLinkSixNonterminalNoExit DotRelativeFirstProject
open DotRelativeLocalCompletion
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open NativeMuFirstLevel (firstRelativePair_eps mul_absorb)

/-- A nonterminal power width's quotient dominates its exponent. -/
theorem exponent_le_relative_power_width {ρ α L η : O} (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L) (lim : Order.IsSuccLimit (relKappa ρ α))
    (e : (ω:O)^η<relMuVal ρ (relKappa ρ α) L) :
    η≤relPowerWidthIdx ρ (relKappa ρ α) L η := by
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    apply le_of_forall_lt
    intro i h
    have ib := ((Ordinal.isNormal_opow one_lt_omega0).strictMono h).trans e
    have m := relNuWidth_strict_power_nonterminal C W B lim h e
    rw [←relPowerWidthIdx_mul C.p B ib,←relPowerWidthIdx_mul C.p B e] at m
    exact (ih i h ib).trans_lt ((mul_lt_mul_iff_right₀ B.pos).1 m)

/-- The number of blocks at the actual first relative three-chain is
the very next epsilon over its exceptional index. -/
theorem first_relative_triple_mu_exact {ρ : O} (p : AddIndec ρ) :
    let α := firstIndex ρ p 1
    relMuVal ρ (relKappa ρ α) (firstTop ρ 1)=nextEps α := by
  intro α
  let t := firstTop ρ 1
  let k := relKappa ρ α
  let μ := relMuVal ρ k t
  let e := nextEps α
  have T := firstTop_spec p.pos 1
  obtain ⟨K,root,ex⟩ := firstIndex_spec ρ p 1
  obtain ⟨ra,eps⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p ex
  have wall : RnKappaIndex.IsLh (rel1 ρ) k t := by
    change RnKappaIndex.IsLh (rel1 ρ) (relKappa ρ (firstIndex ρ p 1)) (firstTop ρ 1)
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
  have lo : e≤μ := (first_relative_triple_chart_exact p).2
  have ee : (ω:O)^e=e := nextEps_isEps α
  rcases lo.lt_or_eq with bad|exactly
  swap
  · exact exactly.symm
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
  have ea : α*e=e := mul_absorb eps ee (lt_nextEps α)
  have ec : e≤c := ea.symm.trans_le (mul_le_mul_right qbig _)
  have P := firstRelativePair_eps eps
  have tl : e*(ω+1)≤c :=
    relative_nonterminal_bounds_component C W B eps (NativeMuFirstLevel.nextEps_pos α) bad
      (NativeMuFirstLevel.nextEps_pos α) ec ce P.reach_top
  obtain ⟨u,wu⟩ := relNuWidth_grid p.pos B eo
  rw [ee] at wu
  have qu : q=u+1 := ((mul_le_mul_iff_right₀ B.pos).1 ((width.trans wu).le)).antisymm
    ((mul_le_mul_iff_right₀ B.pos).1 ((width.trans wu).ge))
  have pairlt : e*ω<e*(ω+1) := by
    rw [mul_add_one]; exact lt_add_of_pos_right _ (NativeMuFirstLevel.nextEps_pos α)
  have tl' : e*(ω+1)<c := tl.lt_of_ne fun h=> by
    have cp : c=α*(u+1) := by change α*q=_; rw [qu]
    exact no_proper_rel2_into_succ_multiple C.ap (pairlt.trans_eq (h.trans cp))
      ((h.trans cp) ▸ P.pair)
  have e0 := NativeMuFirstLevel.nextEps_pos α
  have sm : StrictMono l := rchart_strictMono C.hk C.ap
  have a0 : 0<e*ω := mul_pos e0 Ordinal.omega0_pos
  have vD := (nuVal_mem_nuSet p.pos B bad.le).2.1
  have bar (z : O) (zc : z<c) : l z∈relBlockJBar ρ k t e := by
    unfold relBlockJBar
    rw [if_pos bad]
    exact ⟨rchart_base_le _,(sm zc).trans_eq ce⟩
  have topbar := bar _ tl'
  have rd : α∣e*ω := ⟨e*ω,by rw [←mul_assoc,ea]⟩
  have vtop : l (e*(ω+1))<V := (sm tl').trans_eq ce
  have aV : l (e*ω)<V := (sm pairlt).trans vtop
  have div : k∣l (e*ω) := rchart_grid_dvd C vD rd
  have step : V=relLh2 ρ v+k := relNuVal_succ_eq_lh2_add_kappa p.pos B bad
  have mid : l (e*ω)≤relLh2 ρ v := by
    obtain ⟨j,hj⟩ := (nuVal_le_lh2_le_L p.pos B bad.le).2.2
    change relLh2 ρ v=k*j at hj
    rw [step,hj] at aV
    rw [hj]; exact le_mul_of_dvd_lt_add div aV
  have r01 := (rel2_nuVal_iff_mem_blockJ_dvd p.pos B bad.le).2
    ⟨⟨rchart_base_le _,mid⟩,div⟩
  have r12 := (chart_order_reduction_bar C W B bad.le a0 topbar).2.1 P.pair
  let f : Fin 3→O := ![v,l (e*ω),l (e*(ω+1))]
  have s : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i
    · exact (DotRelativeProjectCover.rchart_zero' C.ap).symm.trans_lt (sm a0)
    · exact sm pairlt
  have R : ∀ i j,i≤j → rel2 ρ (f i) (f j) := by
    intro i j ij
    fin_cases i <;> fin_cases j <;> first | exact rel2_refl _ _ | exact r01 | exact r12 |
      exact relative_second_trans p.pos r01 r12 | exact (by decide : ¬(_ : Fin 3)≤_).elim ij
  have le : t≤l (e*(ω+1)) := T.2 ⟨f,s,R,rfl⟩
  have Vt : V≤t := (nuVal_mem_nuSet p.pos B (Order.add_one_le_of_lt bad)).1.2
  exact (vtop.trans_le Vt).not_ge le

#print axioms exponent_le_relative_power_width
#print axioms first_relative_triple_mu_exact
end LogicUnity.CrossRepo.DotLinkSixRelativeTripleMu
