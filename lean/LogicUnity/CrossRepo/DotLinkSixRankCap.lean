import LogicUnity.CrossRepo.DotLinkSixFixedCap

namespace LogicUnity.CrossRepo.DotLinkSixRankCap
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O Cover Pull Cof Up rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le
  rel1_refl rel2_le_rel1 proper_rel1_dvd on_grid grid_mono)
open RnCarlson2016Part1Sec2 (AddIndec fOp fOp_zero fOp_zero_le fOp_zero_eq_self_iff_dvd
  IsRhoClosed IsRhoEmb IsRhoCovering lemma_2_2_3_f0 lemma_2_2_4_union lemma_2_4_2_imp_3
  lemma_2_4_3_imp_1 lemma_2_9_1 lemma_2_9_3)
open RnKappaIndex (Min1 IsLh BoundedReach)
open LogicUnity.CrossRepo.DotWilkenHeight (rel2_refl relative_first_between relative_first_trans
  relative_second_trans strict_rel1_pos strict_rel2_target_dvd rel_strict_mult_cofinal
  relative_fOp_shift_grid relative_fOp_below_grid no_dvd_in_cell cover_pin_rem rhoPin rhoPin_mem
  rhoPin_split rhoPin_coords rhoPin_eq_of_dvd splitFin
  pin slot pin_le pin_dvd relRoot relRoot_reaches relRoot_le relRoot_minimal
  relativeIndex relativeIndex_monotone relativeIndex_strict)
open LogicUnity.CrossRepo.RelativeMinShift (rel1_zero_eq rel2_eq_of_min1 no_rel1_across_min1
  no_rel2_across_min1)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence
open LogicUnity.CrossRepo.RelativeRowTwoLaws
open LogicUnity.CrossRepo.RelativeRowTwoSkeleton
open LogicUnity.CrossRepo.RelativeRowTwoReach
open LogicUnity.CrossRepo.RelativeOrderReductionChart
open LogicUnity.CrossRepo.RelativeOrderReductionExpand
open LogicUnity.CrossRepo.DotRelativeLocalCompletion
open LogicUnity.CrossRepo.DotRelativeProjectCover
open LogicUnity.CrossRepo.DotRelativeFirstProject
open LogicUnity.CrossRepo.DotRelativeOrderReduction
open LogicUnity.CrossRepo.RelativeWallWitness
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps
  nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.NativeMuFirstLevel (BelowNextRelative FirstRelativePair
  belowNextRelative firstRelativePair_eps eps_principal eps_limit nextEps_pos
  opow_lt_eps mul_absorb le_opow_exp_iff opow_exp_lt_iff)
open LogicUnity.CrossRepo.RelativeBelowEpsilonCaps (addIndec_of_eps)

open RelativeMuFirstLevel
/-- Below an existing higher relative minimum, earlier components are
bounded and witnessed, even if that higher minimum is not fixed. -/
theorem below_minimum_data {α e j : O} (ep : (ω:O)^α=α)
    (he : HasRelKappa α e) (hj : j<e) :
    HasRelKappa α j ∧ relKappa α j<relKappa α e ∧
      BoundedReach (rel1 α) (relKappa α j) ∧ relLh α (relKappa α j)<relKappa α e ∧
      RelWitnessed α (relLh α (relKappa α j)) := by
  have p := addIndec_of_eps ep
  have H := recData_of_bounded p j
    (fun _ lj _ _=>boundedReach_of_lt_hasRelKappa he (lj.trans_lt hj))
  exact ⟨H.1,relKappa_strictMono he hj,H.2.1,
    relLh_lt_relKappa_of_lt p.pos he hj,H.2.2.1⟩

theorem ridx_below_minimum_wall_data {α e x : O} (ep : (ω:O)^α=α)
    (he : HasRelKappa α e) (hx : ridx α x<e) :
    x<relKappa α e ∧ relLh α (relRoot α x)<relKappa α e ∧
      RelWitnessed α (relLh α (relRoot α x)) := by
  have p := (addIndec_of_eps ep).pos
  have D := below_minimum_data ep he hx
  have e' := (relKappa_ridx p x).symm
  have le : x≤relLh α (relRoot α x) :=
    (relLh_spec p (e'.symm ▸ D.2.2.1)).2 (relRoot_reaches α x)
  have upper : relLh α (relRoot α x)<relKappa α e := e'.symm ▸ D.2.2.2.1
  exact ⟨le.trans_lt upper,upper,e'.symm ▸ D.2.2.2.2⟩

theorem ridx_relLh_before_minimum {α e x : O} (ep : (ω : O) ^ α = α)
    (he : HasRelKappa α e) (hx : ridx α x<e) :
    ridx α (relLh α (relRoot α x)) = ridx α x := by
  have p := (addIndec_of_eps ep).pos
  have D := below_minimum_data ep he hx
  have hroot : relRoot α x = relKappa α (ridx α x) := (relKappa_ridx p x).symm
  have reach : rel1 α (relRoot α x) (relLh α (relRoot α x)) := by
    rw [hroot]; exact (relLh_spec p D.2.2.1).1
  have hx_le : x ≤ relLh α (relRoot α x) := by
    rw [hroot]
    exact (relLh_spec p D.2.2.1).2 (by rw [← hroot]; exact relRoot_reaches α x)
  have eqroot : relRoot α (relLh α (relRoot α x)) = relRoot α x := by
    have hle1 : relRoot α (relLh α (relRoot α x)) ≤ relRoot α x :=
      relRoot_le reach
    have hle2 : relRoot α x ≤ relRoot α (relLh α (relRoot α x)) :=
      relRoot_le (relative_first_between
        (hle1.trans (relRoot_le (rel1_refl α x))) hx_le (relRoot_reaches α _))
    exact le_antisymm hle1 hle2
  have h1 : relKappa α (ridx α (relLh α (relRoot α x))) = relKappa α (ridx α x) := by
    rw [relKappa_ridx p _, eqroot, ← relKappa_ridx p x]
  exact relKappa_strictMono.injective_of_has (ridx_has p _) (ridx_has p _) h1
where
  relKappa_strictMono.injective_of_has {ρ a b : O} (ha : HasRelKappa ρ a) (hb : HasRelKappa ρ b)
      (h : relKappa ρ a = relKappa ρ b) : a = b := by
    rcases lt_trichotomy a b with lt | eq | gt
    · exact absurd h (relKappa_strictMono hb lt).ne
    · exact eq
    · exact absurd h.symm (relKappa_strictMono ha gt).ne

private theorem add_eps_eq_mul_div_succ {α c : O} (ep : (ω : O) ^ α = α) :
    c + α = α * (c / α + 1) := by
  have ap := (addIndec_of_eps ep).pos
  calc c + α = (α * (c / α) + c % α) + α := congrArg (· + α) (Ordinal.div_add_mod c α).symm
    _ = α * (c / α) + (c % α + α) := add_assoc _ _ _
    _ = α * (c / α) + α := by rw [(eps_principal ep).1.add_eq_right (Ordinal.mod_lt c ap.ne')]
    _ = α * (c / α + 1) := (mul_add_one α (c / α)).symm

theorem relPowerCap_ridx_and_terminal_rank_lt {ρ α L η e : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (B : RelBlockLaws ρ (relKappa ρ α) L) (ep : (ω : O) ^ α = α)
    (hκlim : Order.IsSuccLimit (relKappa ρ α))
    (hη : (ω : O) ^ η = relMuVal ρ (relKappa ρ α) L) (αe : α<e)
    (eE : (ω:O)^e=e) (he : HasRelKappa α e) (small : η<e) :
    (∀ γ < η, ridx α (relPowerCap ρ α L γ) ≤ α * (γ + 1)) ∧
      ridx α (rlow ρ α (relNuVal ρ (relKappa ρ α) L (relMuVal ρ (relKappa ρ α) L)) L) < e := by
  let κ := relKappa ρ α
  have p := C.p
  have ap := C.ap
  have kp : 0 < κ := kappa_pos C.hk ap
  have E := eE
  have Lp := C.ap.trans αe
  have Elim := eps_limit E Lp
  have hνL := (nuVal_mem_nuSet p B le_rfl).1.2
  -- First prove the uniform `ridx` bound on `γ < η` by well-founded induction
  have hcap : ∀ γ < η, ridx α (relPowerCap ρ α L γ) ≤ α * (γ + 1) := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro gη
      have g_lt_next : γ < e := gη.trans small
      have hq_lt_μ : (ω : O) ^ γ < relMuVal ρ κ L :=
        ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 gη).trans_eq hη
      induction γ using Ordinal.limitRecOn with
      | zero =>
        rw [zero_add, mul_one, relPowerCap_zero C B (by simpa using hq_lt_μ), ridx_base ep]
      | add_one δ _ =>
        have δη : δ < η := (lt_add_one δ).trans gη
        have ihδ : ridx α (relPowerCap ρ α L δ) ≤ α * (δ + 1) := ih δ (lt_add_one δ) δη
        have hδ_next : α * (δ + 1) < e :=
          (eps_principal E).2 αe (Elim.add_one_lt (δη.trans small))
        have hr_lt : ridx α (relPowerCap ρ α L δ) < e := ihδ.trans_lt hδ_next
        let c := relLh α (relRoot α (relPowerCap ρ α L δ))
        have hD := ridx_below_minimum_wall_data ep he hr_lt
        have hr_c : ridx α c = ridx α (relPowerCap ρ α L δ) := ridx_relLh_before_minimum ep he hr_lt
        have hdom : ∀ δ' < δ + 1, relPowerCap ρ α L δ' ≤ c := by
          intro δ' hδ'
          have hle_δ : δ' ≤ δ := Order.le_of_lt_succ hδ'
          have hle_cap : relPowerCap ρ α L δ' ≤ relPowerCap ρ α L δ := by
            rcases hle_δ.lt_or_eq with lt | rfl
            · have ntδ : (ω : O) ^ δ < relMuVal ρ κ L :=
                ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 δη).trans_eq hη
              have wlt := relNuWidth_strict_power_nonterminal C W B hκlim lt ntδ
              have ntδ' := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt.trans δη)).trans_eq hη
              rw [← relPowerWidthIdx_mul p B ntδ', ← relPowerWidthIdx_mul p B ntδ] at wlt
              exact ((mul_lt_mul_iff_right₀ ap).2 ((mul_lt_mul_iff_right₀ kp).1 wlt)).le
            · exact le_rfl
          have hcap_le_c : relPowerCap ρ α L δ ≤ c := by
            have hroot : relRoot α (relPowerCap ρ α L δ) = relKappa α (ridx α (relPowerCap ρ α L δ)) :=
              (relKappa_ridx ap _).symm
            have D0 := below_minimum_data ep he hr_lt
            exact (relLh_spec ap (hroot ▸ D0.2.2.1)).2 (relRoot_reaches α _)
          exact hle_cap.trans hcap_le_c
        have hstop := rel_power_wall_stops_block C W B (by positivity : (0 : O) < δ + 1)
          hq_lt_μ.le hD.2.2 hdom
        have hlh2_lt : relLh2 ρ (relNuVal ρ κ L ((ω : O) ^ (δ + 1))) <
            relNuVal ρ κ L ((ω : O) ^ (δ + 1)) + κ * (c / α + 1) := by
          by_contra hge
          exact hstop ((rel2_nuVal_iff_mem_blockJ_dvd p B hq_lt_μ.le).2
            ⟨⟨le_self_add, not_lt.1 hge⟩, mul_dvd_of (nuVal_mem_nuSet p B hq_lt_μ.le).2.1⟩)
        have hnext_le : relNuVal ρ κ L ((ω : O) ^ (δ + 1) + 1) ≤
            relNuVal ρ κ L ((ω : O) ^ (δ + 1)) + κ * (c / α + 1) := by
          rw [relNuVal_succ_eq_lh2_add_kappa p B hq_lt_μ]
          obtain ⟨qM, hqM⟩ := (nuVal_le_lh2_le_L p B hq_lt_μ.le).2.2
          obtain ⟨qV, hqV⟩ := (nuVal_mem_nuSet p B hq_lt_μ.le).2.1
          rw [hqM, hqV, ← mul_add] at hlh2_lt ⊢
          rw [← mul_add_one]
          exact mul_le_mul_right (Order.add_one_le_of_lt ((mul_lt_mul_iff_right₀ kp).1 hlh2_lt)) κ
        have hcap_le : relPowerCap ρ α L (δ + 1) ≤ c + α := by
          rw [add_eps_eq_mul_div_succ ep]
          apply (mul_le_mul_iff_right₀ ap).2
          apply (mul_le_mul_iff_right₀ kp).1
          rw [relPowerWidthIdx_mul p B hq_lt_μ]
          apply (add_le_add_iff_left (relNuVal ρ κ L ((ω : O) ^ (δ + 1)))).1
          rwa [relNuWidth_endpoint p B hq_lt_μ]
        have hhas : HasRelKappa α (ridx α c + α) :=
          (below_minimum_data ep he ((eps_principal E).1 (hr_c.symm ▸ hr_lt) αe)).1
        calc ridx α (relPowerCap ρ α L (δ + 1)) ≤ ridx α (c + α) := ridx_mono ap hcap_le
          _ ≤ ridx α c + α := ridx_add_le ap hhas
          _ = ridx α (relPowerCap ρ α L δ) + α := by rw [hr_c]
          _ ≤ α * (δ + 1) + α := add_le_add_left ihδ α
          _ = α * (δ + 1 + 1) := (mul_add_one α (δ + 1)).symm
      | limit γ lim _ =>
        let c₀ : O := ⨆ δ : Set.Iio γ, relPowerCap ρ α L δ.1
        have hαγ_next : α * γ < e := (eps_principal E).2 αe g_lt_next
        have hHαγ : HasRelKappa α (α * γ) := (below_minimum_data ep he hαγ_next).1
        have hc₀_le : c₀ ≤ relKappa α (α * γ) := by
          refine Ordinal.iSup_le fun δ => ?_
          have ihδ := ih δ.1 δ.2 (δ.2.trans gη)
          have hlt : α * (δ.1 + 1) < α * γ := (mul_lt_mul_iff_right₀ ap).2 (lim.add_one_lt δ.2)
          exact (lt_relKappa_of_ridx_lt ap hHαγ (ihδ.trans_lt hlt)).le
        have hr_c₀ : ridx α c₀ ≤ α * γ := (ridx_mono ap hc₀_le).trans_eq (ridx_relKappa ap hHαγ)
        have hr_lt : ridx α c₀ < e := hr_c₀.trans_lt hαγ_next
        let c := relLh α (relRoot α c₀)
        have hD := ridx_below_minimum_wall_data ep he hr_lt
        have hr_c : ridx α c = ridx α c₀ := ridx_relLh_before_minimum ep he hr_lt
        have hdom : ∀ δ < γ, relPowerCap ρ α L δ ≤ c := by
          intro δ hδ
          have h1 : relPowerCap ρ α L δ ≤ c₀ := Ordinal.le_iSup (fun x : Set.Iio γ => relPowerCap ρ α L x.1) ⟨δ, hδ⟩
          have hroot : relRoot α c₀ = relKappa α (ridx α c₀) := (relKappa_ridx ap c₀).symm
          have h2 : c₀ ≤ c := (relLh_spec ap (hroot ▸ (below_minimum_data ep he hr_lt).2.2.1)).2 (relRoot_reaches α c₀)
          exact h1.trans h2
        have hstop := rel_power_wall_stops_block C W B lim.bot_lt hq_lt_μ.le hD.2.2 hdom
        have hlh2_lt : relLh2 ρ (relNuVal ρ κ L ((ω : O) ^ γ)) <
            relNuVal ρ κ L ((ω : O) ^ γ) + κ * (c / α + 1) := by
          by_contra hge
          exact hstop ((rel2_nuVal_iff_mem_blockJ_dvd p B hq_lt_μ.le).2
            ⟨⟨le_self_add, not_lt.1 hge⟩, mul_dvd_of (nuVal_mem_nuSet p B hq_lt_μ.le).2.1⟩)
        have hnext_le : relNuVal ρ κ L ((ω : O) ^ γ + 1) ≤
            relNuVal ρ κ L ((ω : O) ^ γ) + κ * (c / α + 1) := by
          rw [relNuVal_succ_eq_lh2_add_kappa p B hq_lt_μ]
          obtain ⟨qM, hqM⟩ := (nuVal_le_lh2_le_L p B hq_lt_μ.le).2.2
          obtain ⟨qV, hqV⟩ := (nuVal_mem_nuSet p B hq_lt_μ.le).2.1
          rw [hqM, hqV, ← mul_add] at hlh2_lt ⊢
          rw [← mul_add_one]
          exact mul_le_mul_right (Order.add_one_le_of_lt ((mul_lt_mul_iff_right₀ kp).1 hlh2_lt)) κ
        have hcap_le : relPowerCap ρ α L γ ≤ c + α := by
          rw [add_eps_eq_mul_div_succ ep]
          apply (mul_le_mul_iff_right₀ ap).2
          apply (mul_le_mul_iff_right₀ kp).1
          rw [relPowerWidthIdx_mul p B hq_lt_μ]
          apply (add_le_add_iff_left (relNuVal ρ κ L ((ω : O) ^ γ))).1
          rwa [relNuWidth_endpoint p B hq_lt_μ]
        have hhas : HasRelKappa α (ridx α c + α) :=
          (below_minimum_data ep he ((eps_principal E).1 (hr_c.symm ▸ hr_lt) αe)).1
        calc ridx α (relPowerCap ρ α L γ) ≤ ridx α (c + α) := ridx_mono ap hcap_le
          _ ≤ ridx α c + α := ridx_add_le ap hhas
          _ = ridx α c₀ + α := by rw [hr_c]
          _ ≤ α * γ + α := add_le_add_left hr_c₀ α
          _ = α * (γ + 1) := (mul_add_one α γ).symm
  -- Now conclude the terminal chart bound `rlow ρ α ν_μ L < e`
  refine ⟨hcap, ?_⟩
  induction η using Ordinal.limitRecOn with
  | zero =>
    have hμ1 : relMuVal ρ κ L = 1 := by rw [← hη, Ordinal.opow_zero]
    have hlh2 : relLh2 ρ (relNuVal ρ κ L (relMuVal ρ κ L)) = relNuVal ρ κ L (relMuVal ρ κ L) := by
      rw [hμ1, show (1 : O) = 0 + 1 from (zero_add 1).symm]
      exact relLh2_nuVal_succ_eq_self p B (by rw [hμ1]; exact zero_lt_one)
    have hL_lt : L < relNuVal ρ κ L (relMuVal ρ κ L) + κ := by
      have := L_lt_lh2_muVal_add_kappa p B; rwa [hlh2] at this
    have hch : rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) α =
        relNuVal ρ κ L (relMuVal ρ κ L) + κ := by
      calc rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) α
          = rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) (α * 1 + 0) := by rw [mul_one, add_zero]
        _ = relNuVal ρ κ L (relMuVal ρ κ L) + κ := by
          rw [rchart_mul_add _ ap, relKappa_zero, add_zero, mul_one]
    have hlow_lt : rlow ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) L < α := by
      by_contra hge
      exact hL_lt.not_ge (hch ▸ (rchart_le_iff p C.hk ap hνL).2 (not_lt.1 hge))
    exact (((le_relKappa (ridx_has ap _)).trans
      ((relKappa_ridx ap _).trans_le (relRoot_le (rel1_refl α _)))).trans_lt hlow_lt).trans αe
  | add_one δ _ =>
    have δη : δ < δ + 1 := lt_add_one δ
    have ihδ := hcap δ δη
    have hδ_next : α * (δ + 1) < e :=
      (eps_principal E).2 αe small
    have hr_lt : ridx α (relPowerCap ρ α L δ) < e := ihδ.trans_lt hδ_next
    let c := relLh α (relRoot α (relPowerCap ρ α L δ))
    have hD := ridx_below_minimum_wall_data ep he hr_lt
    have hdom : ∀ δ' < δ + 1, relPowerCap ρ α L δ' ≤ c := by
      intro δ' hδ'
      have hle_δ : δ' ≤ δ := Order.le_of_lt_succ hδ'
      have hle_cap : relPowerCap ρ α L δ' ≤ relPowerCap ρ α L δ := by
        rcases hle_δ.lt_or_eq with lt | rfl
        · have ntδ : (ω : O) ^ δ < relMuVal ρ κ L :=
            ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 δη).trans_eq hη
          have ntδ' := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt.trans δη)).trans_eq hη
          have wlt := relNuWidth_strict_power_nonterminal C W B hκlim lt ntδ
          rw [← relPowerWidthIdx_mul p B ntδ', ← relPowerWidthIdx_mul p B ntδ] at wlt
          exact ((mul_lt_mul_iff_right₀ ap).2 ((mul_lt_mul_iff_right₀ kp).1 wlt)).le
        · exact le_rfl
      have hroot : relRoot α (relPowerCap ρ α L δ) = relKappa α (ridx α (relPowerCap ρ α L δ)) :=
        (relKappa_ridx ap _).symm
      exact hle_cap.trans ((relLh_spec ap (hroot ▸ (below_minimum_data ep he hr_lt).2.2.1)).2 (relRoot_reaches α _))
    have hstop := rel_power_wall_stops_block C W B (by positivity : (0 : O) < δ + 1)
      hη.le hD.2.2 hdom
    rw [hη] at hstop
    have hlh2_lt : relLh2 ρ (relNuVal ρ κ L (relMuVal ρ κ L)) <
        relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
      by_contra hge
      exact hstop ((rel2_nuVal_iff_mem_blockJ_dvd p B le_rfl).2
        ⟨⟨le_self_add, not_lt.1 hge⟩, mul_dvd_of (nuVal_mem_nuSet p B le_rfl).2.1⟩)
    have hL_lt : L < relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
      have h1 := L_lt_lh2_muVal_add_kappa p B
      obtain ⟨qM, hqM⟩ := (nuVal_le_lh2_le_L p B le_rfl).2.2
      obtain ⟨qV, hqV⟩ := (nuVal_mem_nuSet p B le_rfl).2.1
      rw [hqM, hqV, ← mul_add] at hlh2_lt
      have h2 : relLh2 ρ (relNuVal ρ κ L (relMuVal ρ κ L)) + κ ≤
          relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
        rw [hqM, hqV, ← mul_add, ← mul_add_one]
        exact mul_le_mul_right (Order.add_one_le_of_lt ((mul_lt_mul_iff_right₀ kp).1 hlh2_lt)) κ
      exact h1.trans_le h2
    have hch : rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) (c + α) =
        relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
      rw [add_eps_eq_mul_div_succ ep, ← add_zero (α * (c / α + 1)), rchart_mul_add _ ap,
        relKappa_zero, add_zero]
    have hlow_lt : rlow ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) L < c + α := by
      by_contra hge
      exact hL_lt.not_ge (hch ▸ (rchart_le_iff p C.hk ap hνL).2 (not_lt.1 hge))
    have rankc : ridx α c = ridx α (relPowerCap ρ α L δ) :=
      ridx_relLh_before_minimum ep he hr_lt
    have idx : ridx α c+α<e :=
      (eps_principal E).1 (rankc.symm ▸ hr_lt) αe
    exact ((ridx_mono ap hlow_lt.le).trans (ridx_add_le ap
      (hasRelKappa_of_lt he idx))).trans_lt idx
  | limit η lim _ =>
    let c₀ : O := ⨆ δ : Set.Iio η, relPowerCap ρ α L δ.1
    have hαη_next : α * η < e := (eps_principal E).2 αe small
    have hHαη : HasRelKappa α (α * η) := (below_minimum_data ep he hαη_next).1
    have hc₀_le : c₀ ≤ relKappa α (α * η) := by
      refine Ordinal.iSup_le fun δ => ?_
      have ihδ := hcap δ.1 δ.2
      have hlt : α * (δ.1 + 1) < α * η := (mul_lt_mul_iff_right₀ ap).2 (lim.add_one_lt δ.2)
      exact (lt_relKappa_of_ridx_lt ap hHαη (ihδ.trans_lt hlt)).le
    have hr_c₀ : ridx α c₀ ≤ α * η := (ridx_mono ap hc₀_le).trans_eq (ridx_relKappa ap hHαη)
    have hr_lt : ridx α c₀ < e := hr_c₀.trans_lt hαη_next
    let c := relLh α (relRoot α c₀)
    have hD := ridx_below_minimum_wall_data ep he hr_lt
    have hdom : ∀ δ < η, relPowerCap ρ α L δ ≤ c := by
      intro δ hδ
      have h1 : relPowerCap ρ α L δ ≤ c₀ := Ordinal.le_iSup (fun x : Set.Iio η => relPowerCap ρ α L x.1) ⟨δ, hδ⟩
      have hroot : relRoot α c₀ = relKappa α (ridx α c₀) := (relKappa_ridx ap c₀).symm
      exact h1.trans ((relLh_spec ap (hroot ▸ (below_minimum_data ep he hr_lt).2.2.1)).2 (relRoot_reaches α c₀))
    have hstop := rel_power_wall_stops_block C W B lim.bot_lt hη.le hD.2.2 hdom
    rw [hη] at hstop
    have hlh2_lt : relLh2 ρ (relNuVal ρ κ L (relMuVal ρ κ L)) <
        relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
      by_contra hge
      exact hstop ((rel2_nuVal_iff_mem_blockJ_dvd p B le_rfl).2
        ⟨⟨le_self_add, not_lt.1 hge⟩, mul_dvd_of (nuVal_mem_nuSet p B le_rfl).2.1⟩)
    have hL_lt : L < relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
      have h1 := L_lt_lh2_muVal_add_kappa p B
      obtain ⟨qM, hqM⟩ := (nuVal_le_lh2_le_L p B le_rfl).2.2
      obtain ⟨qV, hqV⟩ := (nuVal_mem_nuSet p B le_rfl).2.1
      rw [hqM, hqV, ← mul_add] at hlh2_lt
      have h2 : relLh2 ρ (relNuVal ρ κ L (relMuVal ρ κ L)) + κ ≤
          relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
        rw [hqM, hqV, ← mul_add, ← mul_add_one]
        exact mul_le_mul_right (Order.add_one_le_of_lt ((mul_lt_mul_iff_right₀ kp).1 hlh2_lt)) κ
      exact h1.trans_le h2
    have hch : rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) (c + α) =
        relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
      rw [add_eps_eq_mul_div_succ ep, ← add_zero (α * (c / α + 1)), rchart_mul_add _ ap,
        relKappa_zero, add_zero]
    have hlow_lt : rlow ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) L < c + α := by
      by_contra hge
      exact hL_lt.not_ge (hch ▸ (rchart_le_iff p C.hk ap hνL).2 (not_lt.1 hge))
    have rankc : ridx α c = ridx α c₀ :=
      ridx_relLh_before_minimum ep he hr_lt
    have idx : ridx α c+α<e :=
      (eps_principal E).1 (rankc.symm ▸ hr_lt) αe
    exact ((ridx_mono ap hlow_lt.le).trans (ridx_add_le ap
      (hasRelKappa_of_lt he idx))).trans_lt idx




#print axioms relPowerCap_ridx_and_terminal_rank_lt
end LogicUnity.CrossRepo.DotLinkSixRankCap
