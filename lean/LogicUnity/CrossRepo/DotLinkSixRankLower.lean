import LogicUnity.CrossRepo.DotLinkSixNonterminalNoExit

namespace LogicUnity.CrossRepo.DotLinkSixRankLower
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel1_refl)
open DotWilkenHeight RelativeKappaWallRecurrence RelativeRowTwoSkeleton
open RelativeOrderReductionChart RelativeOrderReductionExpand DotRelativeLocalCompletion
open RelativeMuFirstLevel DotLinkSixNonterminalNoExit
open RnKappaIndex (IsLh)

theorem relative_nonterminal_power_cap_is_wall {ρ α L γ : O}
    (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L) (ep : (ω:O)^α=α)
    (g : (ω:O)^γ<relMuVal ρ (relKappa ρ α) L) :
    let c := relPowerCap ρ α L γ
    IsLh (rel1 α) (relRoot α c) c := by
  intro c
  let k := relKappa ρ α
  let ξ := (ω:O)^γ
  let ν := relNuVal ρ k L ξ
  let q := relPowerWidthIdx ρ k L γ
  have w := relPowerWidthIdx_mul C.p B g
  obtain ⟨j,wj⟩ := relNuWidth_grid C.p B g
  have qj : q=j+1 := ((mul_le_mul_iff_right₀ B.pos).1 (w.trans wj).le).antisymm
    ((mul_le_mul_iff_right₀ B.pos).1 (w.trans wj).ge)
  have c0 : 0<c := by
    change 0<α*q
    rw [qj]
    exact mul_pos C.ap ((bot_le : (0:O)≤j).trans_lt (lt_add_one j))
  have endp : rchart ρ α ν c=relNuVal ρ k L (ξ+1) := by
    change rchart ρ α ν (α*q)=_
    rw [←add_zero (α*q),rchart_mul_add _ C.ap,relKappa_zero,add_zero]
    rw [show k*q=relNuWidth ρ k L ξ from w]
    exact relNuWidth_endpoint C.p B g
  refine relRoot_endpoint_of_cut C.ap c0 fun a ap ac b r => ?_
  exact relative_nonterminal_bounds_component C W B ep (opow_pos _ omega0_pos) g ap ac endp r

theorem relative_nonterminal_power_rank_strict {ρ α L γ δ : O}
    (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L) (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit (relKappa ρ α))
    (gd : γ<δ) (d : (ω:O)^δ<relMuVal ρ (relKappa ρ α) L) :
    ridx α (relPowerCap ρ α L γ)<ridx α (relPowerCap ρ α L δ) := by
  have g := ((Ordinal.isNormal_opow one_lt_omega0).strictMono gd).trans d
  have G := relative_nonterminal_power_cap_is_wall C W B ep g
  have D := relative_nonterminal_power_cap_is_wall C W B ep d
  have w := relNuWidth_strict_power_nonterminal C W B lim gd d
  rw [←relPowerWidthIdx_mul C.p B g,←relPowerWidthIdx_mul C.p B d] at w
  have c : relPowerCap ρ α L γ<relPowerCap ρ α L δ :=
    (mul_lt_mul_iff_right₀ C.ap).2 ((mul_lt_mul_iff_right₀ B.pos).1 w)
  refine (ridx_mono C.ap c.le).lt_of_ne fun eq=> ?_
  have roots : relRoot α (relPowerCap ρ α L γ)=relRoot α (relPowerCap ρ α L δ) := by
    rw [←relKappa_ridx C.ap _,←relKappa_ridx C.ap _,eq]
  change IsLh (rel1 α) (relRoot α (relPowerCap ρ α L γ)) (relPowerCap ρ α L γ) at G
  change IsLh (rel1 α) (relRoot α (relPowerCap ρ α L δ)) (relPowerCap ρ α L δ) at D
  have wallEq := RnKappaIndex.IsLh.unique (roots ▸ G) D
  exact c.ne wallEq

theorem exponent_le_relative_power_rank {ρ α L γ : O}
    (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L) (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit (relKappa ρ α))
    (g : (ω:O)^γ<relMuVal ρ (relKappa ρ α) L) :
    γ≤ridx α (relPowerCap ρ α L γ) := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    apply le_of_forall_lt
    intro δ lt
    have d := ((Ordinal.isNormal_opow one_lt_omega0).strictMono lt).trans g
    exact (ih δ lt d).trans_lt (relative_nonterminal_power_rank_strict C W B ep lim lt g)

#print axioms relative_nonterminal_power_cap_is_wall
#print axioms relative_nonterminal_power_rank_strict
#print axioms exponent_le_relative_power_rank
end LogicUnity.CrossRepo.DotLinkSixRankLower
