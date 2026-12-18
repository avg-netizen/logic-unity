import LogicUnity.CrossRepo.DotLinkSixRelativeMuInduction
import LogicUnity.CrossRepo.DotLinkSixRankCap
import LogicUnity.CrossRepo.DotLinkSixRankLower

namespace LogicUnity.CrossRepo.DotLinkSixRankHost
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2)
open DotWilkenHeight DotLinkSixCanonicalChains RelativeKappaWallRecurrence
open RelativeRowTwoSkeleton RelativeRowTwoLaws RelativeMuFirstLevel RelativeOrderReductionChart
open RelativeOrderReductionExpand DotRelativeFirstProject DotRelativeLocalCompletion
open DotLinkSixFixedCap DotLinkSixRelativeTripleMu DotLinkSixRankCap DotLinkSixRankLower
open NativeMuFirstLevel (opow_exp_lt_iff eps_limit)
open RelativeBelowEpsilonCaps (addIndec_of_eps)

/-- The shorter-chain index is the exact μ threshold in any
outer exceptional relative chart. Fixedness is not required. -/
theorem relative_terminal_host_rank_threshold {ρ α L : O}
    (C : ChartHyp ρ α) (W : WallSupply ρ α) (B : RelBlockLaws ρ (relKappa ρ α) L)
    (ep : (ω:O)^α=α) (lim : Order.IsSuccLimit (relKappa ρ α))
    (dbl : relKappa ρ α+relKappa ρ α≤L) (d : ℕ)
    :
    let μ := relMuVal ρ (relKappa ρ α) L
    let ν := relNuVal ρ (relKappa ρ α) L μ
    (∃ t, RelativeChainTop α d t ∧ rchart ρ α ν t≤relLh2 ρ ν) ↔
      firstIndex α (addIndec_of_eps ep) d≤μ := by
  intro μ ν
  let pα := addIndec_of_eps ep
  let k := relKappa ρ α
  let e := firstIndex α pα d
  let u := firstTop α d
  let c := rlow ρ α ν L
  let l := rchart ρ α ν
  obtain ⟨K,R,ex⟩ := firstIndex_spec α pα d
  obtain ⟨αe,ee⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon pα ex
  have eRoot : relKappa α e=relRoot α u := R
  have ru : ridx α u=e := by
    have rootEq := (relKappa_ridx pα.pos u).trans eRoot.symm
    rcases lt_trichotomy (ridx α u) e with lt|eq|gt
    · exact ((relKappa_strictMono K lt).ne rootEq).elim
    · exact eq
    · exact ((relKappa_strictMono (ridx_has pα.pos u) gt).ne rootEq.symm).elim
  have U := firstTop_spec pα.pos d
  have ep0 : 0<e := C.ap.trans αe
  have hμ := relMuVal_addIndecomp C.p B dbl
  have ind : IsPrincipal (· + ·) μ := fun x y xμ yμ =>
    ((add_lt_add_iff_left x).2 yμ).trans_eq (hμ.2 x xμ)
  obtain ⟨η,hη⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 ind).resolve_left hμ.1.ne'
  have V := nuVal_mem_nuSet C.p B (show μ≤μ from le_rfl)
  have endp := nuVal_le_lh2_le_L C.p B (show μ≤μ from le_rfl)
  constructor
  · rintro ⟨t,T,tL⟩
    by_contra! μe
    have ηe := (opow_exp_lt_iff ee).1 (hη.trans_lt μe)
    have ce := (relPowerCap_ridx_and_terminal_rank_lt C W B ep lim hη αe ee K ηe).2
    have leu := U.2 T
    have tc : t≤c := (rchart_le_iff C.p C.hk C.ap V.1.2).1 (tL.trans endp.2.1)
    have H : e≤ridx α c := ru ▸ ridx_mono C.ap (leu.trans tc)
    exact ce.not_ge H
  · intro μe
    have index : e≤ridx α c := by
      by_contra! b
      let j := ridx α c+1
      have je : j<e := (eps_limit ee ep0).add_one_lt b
      have pw : (ω:O)^j<μ :=
        (((Ordinal.isNormal_opow one_lt_omega0).strictMono je).trans_eq ee).trans_le μe
      have rank := exponent_le_relative_power_rank C W B ep lim pw
      let q := relPowerWidthIdx ρ k L j
      have lJ : l (relPowerCap ρ α L j) ≤ L := by
        have lm : l (relPowerCap ρ α L j)=ν+k*q := by
          change rchart ρ α ν (α*q)=_
          rw [←add_zero (α*q),rchart_mul_add _ C.ap,relKappa_zero,add_zero]
        rw [lm]
        exact (congrArg (ν+·) (relPowerWidthIdx_mul C.p B pw)).trans_le
          (relNuWidth_strict_power_terminal C W B dbl pw)
      have cap := (rchart_le_iff C.p C.hk C.ap V.1.2).1 lJ
      exact (lt_add_one (ridx α c)).not_ge (rank.trans (ridx_mono C.ap cap))
    have rootc : relRoot α u≤c :=
      eRoot ▸ ((relKappa_mono (ridx_has C.ap c) index).trans
        ((relKappa_ridx C.ap c).trans_le (relRoot_le (DotAnswerCoreWall.rel1_refl α c))))
    obtain ⟨f,S,F,last⟩ := U.1
    change f nativeChainLast=u at last
    have up : 0<u := last ▸ (relative_chain_positive_grid C.ap S F (nativeChainLast (n:=d))).1
    have uc : u≤c :=
      relTerminal_chart_bounds_relative_component C W B (relRoot_pos C.ap up) rootc (relRoot_reaches α u)
    have uL : l u≤L := (rchart_le_iff C.p C.hk C.ap V.1.2).2 uc
    have ud : α∣u := last ▸ (relative_chain_positive_grid C.ap S F (nativeChainLast (n:=d))).2
    have ld : k∣l u := rchart_grid_dvd C V.2.1 ud
    have lt := uL.trans_lt (L_lt_lh2_muVal_add_kappa C.p B)
    obtain ⟨j,J⟩ := endp.2.2
    change relLh2 ρ ν=k*j at J
    rw [J] at lt
    exact ⟨u,U.1,J.symm ▸ le_mul_of_dvd_lt_add ld lt⟩

#print axioms relative_terminal_host_rank_threshold
end LogicUnity.CrossRepo.DotLinkSixRankHost
