import LogicUnity.CrossRepo.RelativeMuFirstLevel

namespace LogicUnity.CrossRepo.DotLinkSixFixedCap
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
theorem below_fixed_data {α e j : O} (ep : (ω:O)^α=α)
    (he : HasRelKappa α e) (fix : relKappa α e=e) (hj : j<e) :
    HasRelKappa α j ∧ relKappa α j<e ∧ BoundedReach (rel1 α) (relKappa α j) ∧
      relLh α (relKappa α j)<e ∧ RelWitnessed α (relLh α (relKappa α j)) := by
  have p := addIndec_of_eps ep
  have H := recData_of_bounded p j
    (fun _ lj _ _=>boundedReach_of_lt_hasRelKappa he (lj.trans_lt hj))
  exact ⟨H.1,(relKappa_strictMono he hj).trans_eq fix,H.2.1,
    (relLh_lt_relKappa_of_lt p.pos he hj).trans_eq fix,H.2.2.1⟩

theorem lt_fixed_of_ridx_lt {α e x : O} (ep : (ω:O)^α=α)
    (he : HasRelKappa α e) (fix : relKappa α e=e) (hx : ridx α x<e) :
    x<e ∧ relLh α (relRoot α x)<e ∧ RelWitnessed α (relLh α (relRoot α x)) := by
  have p := (addIndec_of_eps ep).pos
  have D := below_fixed_data ep he fix hx
  have e' := (relKappa_ridx p x).symm
  have le : x≤relLh α (relRoot α x) :=
    (relLh_spec p (e'.symm ▸ D.2.2.1)).2 (relRoot_reaches α x)
  have upper : relLh α (relRoot α x)<e := e'.symm ▸ D.2.2.2.1
  exact ⟨le.trans_lt upper,upper,e'.symm ▸ D.2.2.2.2⟩

theorem ridx_relLh_fixed {α e x : O} (ep : (ω : O) ^ α = α)
    (he : HasRelKappa α e) (fix : relKappa α e=e) (hx : ridx α x<e) :
    ridx α (relLh α (relRoot α x)) = ridx α x := by
  have p := (addIndec_of_eps ep).pos
  have D := below_fixed_data ep he fix hx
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

theorem relPowerCap_ridx_and_terminal_lt_fixed {ρ α L η e : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (B : RelBlockLaws ρ (relKappa ρ α) L) (ep : (ω : O) ^ α = α)
    (hκlim : Order.IsSuccLimit (relKappa ρ α))
    (hη : (ω : O) ^ η = relMuVal ρ (relKappa ρ α) L) (αe : α<e)
    (eE : (ω:O)^e=e) (he : HasRelKappa α e) (fe : relKappa α e=e) (small : η<e) :
    (∀ γ < η, ridx α (relPowerCap ρ α L γ) ≤ α * (γ + 1)) ∧
      rlow ρ α (relNuVal ρ (relKappa ρ α) L (relMuVal ρ (relKappa ρ α) L)) L < e := by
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
        have hD := lt_fixed_of_ridx_lt ep he fe hr_lt
        have hr_c : ridx α c = ridx α (relPowerCap ρ α L δ) := ridx_relLh_fixed ep he fe hr_lt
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
            have D0 := below_fixed_data ep he fe hr_lt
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
          (below_fixed_data ep he fe ((eps_principal E).1 (hr_c.symm ▸ hr_lt) αe)).1
        calc ridx α (relPowerCap ρ α L (δ + 1)) ≤ ridx α (c + α) := ridx_mono ap hcap_le
          _ ≤ ridx α c + α := ridx_add_le ap hhas
          _ = ridx α (relPowerCap ρ α L δ) + α := by rw [hr_c]
          _ ≤ α * (δ + 1) + α := add_le_add_left ihδ α
          _ = α * (δ + 1 + 1) := (mul_add_one α (δ + 1)).symm
      | limit γ lim _ =>
        let c₀ : O := ⨆ δ : Set.Iio γ, relPowerCap ρ α L δ.1
        have hαγ_next : α * γ < e := (eps_principal E).2 αe g_lt_next
        have hHαγ : HasRelKappa α (α * γ) := (below_fixed_data ep he fe hαγ_next).1
        have hc₀_le : c₀ ≤ relKappa α (α * γ) := by
          refine Ordinal.iSup_le fun δ => ?_
          have ihδ := ih δ.1 δ.2 (δ.2.trans gη)
          have hlt : α * (δ.1 + 1) < α * γ := (mul_lt_mul_iff_right₀ ap).2 (lim.add_one_lt δ.2)
          exact (lt_relKappa_of_ridx_lt ap hHαγ (ihδ.trans_lt hlt)).le
        have hr_c₀ : ridx α c₀ ≤ α * γ := (ridx_mono ap hc₀_le).trans_eq (ridx_relKappa ap hHαγ)
        have hr_lt : ridx α c₀ < e := hr_c₀.trans_lt hαγ_next
        let c := relLh α (relRoot α c₀)
        have hD := lt_fixed_of_ridx_lt ep he fe hr_lt
        have hr_c : ridx α c = ridx α c₀ := ridx_relLh_fixed ep he fe hr_lt
        have hdom : ∀ δ < γ, relPowerCap ρ α L δ ≤ c := by
          intro δ hδ
          have h1 : relPowerCap ρ α L δ ≤ c₀ := Ordinal.le_iSup (fun x : Set.Iio γ => relPowerCap ρ α L x.1) ⟨δ, hδ⟩
          have hroot : relRoot α c₀ = relKappa α (ridx α c₀) := (relKappa_ridx ap c₀).symm
          have h2 : c₀ ≤ c := (relLh_spec ap (hroot ▸ (below_fixed_data ep he fe hr_lt).2.2.1)).2 (relRoot_reaches α c₀)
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
          (below_fixed_data ep he fe ((eps_principal E).1 (hr_c.symm ▸ hr_lt) αe)).1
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
    exact hlow_lt.trans αe
  | add_one δ _ =>
    have δη : δ < δ + 1 := lt_add_one δ
    have ihδ := hcap δ δη
    have hδ_next : α * (δ + 1) < e :=
      (eps_principal E).2 αe small
    have hr_lt : ridx α (relPowerCap ρ α L δ) < e := ihδ.trans_lt hδ_next
    let c := relLh α (relRoot α (relPowerCap ρ α L δ))
    have hD := lt_fixed_of_ridx_lt ep he fe hr_lt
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
      exact hle_cap.trans ((relLh_spec ap (hroot ▸ (below_fixed_data ep he fe hr_lt).2.2.1)).2 (relRoot_reaches α _))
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
    exact hlow_lt.trans ((eps_principal E).1 hD.2.1 αe)
  | limit η lim _ =>
    let c₀ : O := ⨆ δ : Set.Iio η, relPowerCap ρ α L δ.1
    have hαη_next : α * η < e := (eps_principal E).2 αe small
    have hHαη : HasRelKappa α (α * η) := (below_fixed_data ep he fe hαη_next).1
    have hc₀_le : c₀ ≤ relKappa α (α * η) := by
      refine Ordinal.iSup_le fun δ => ?_
      have ihδ := hcap δ.1 δ.2
      have hlt : α * (δ.1 + 1) < α * η := (mul_lt_mul_iff_right₀ ap).2 (lim.add_one_lt δ.2)
      exact (lt_relKappa_of_ridx_lt ap hHαη (ihδ.trans_lt hlt)).le
    have hr_c₀ : ridx α c₀ ≤ α * η := (ridx_mono ap hc₀_le).trans_eq (ridx_relKappa ap hHαη)
    have hr_lt : ridx α c₀ < e := hr_c₀.trans_lt hαη_next
    let c := relLh α (relRoot α c₀)
    have hD := lt_fixed_of_ridx_lt ep he fe hr_lt
    have hdom : ∀ δ < η, relPowerCap ρ α L δ ≤ c := by
      intro δ hδ
      have h1 : relPowerCap ρ α L δ ≤ c₀ := Ordinal.le_iSup (fun x : Set.Iio η => relPowerCap ρ α L x.1) ⟨δ, hδ⟩
      have hroot : relRoot α c₀ = relKappa α (ridx α c₀) := (relKappa_ridx ap c₀).symm
      exact h1.trans ((relLh_spec ap (hroot ▸ (below_fixed_data ep he fe hr_lt).2.2.1)).2 (relRoot_reaches α c₀))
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
    exact hlow_lt.trans ((eps_principal E).1 hD.2.1 αe)



private theorem exists_last_power (ξ : O) (hξ : 0 < ξ) :
    ∃ σ γ : O, ξ = σ + (ω : O) ^ γ ∧ (ω : O) ^ γ ≤ ξ := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    let e := Ordinal.log ω ξ
    have he_le : (ω : O) ^ e ≤ ξ := Ordinal.opow_log_le_self ω hξ.ne'
    let r := ξ - (ω : O) ^ e
    have eq : (ω : O) ^ e + r = ξ := Ordinal.add_sub_cancel_of_le he_le
    rcases eq_zero_or_pos r with hr0 | hrp
    · exact ⟨0, e, by rw [zero_add, ← eq, hr0, add_zero], he_le⟩
    · have r_lt : r < ξ := by
        by_contra hge
        have hle : ξ ≤ r := not_lt.1 hge
        have h1 : (ω : O) ^ e + ξ ≤ ξ := ((add_le_add_iff_left _).2 hle).trans_eq eq
        have h2 : ξ < (ω : O) ^ (e + 1) := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 ξ
        -- Actually `r < ξ` directly because `ξ = ω^e + r` and `r < ξ` iff `ω^e + r`... wait:
        -- since `e = log ω ξ`, `ξ = ω^e * c + r'` with `0 < c < ω` and `r' < ω^e`.
        -- If `r = ξ`, then `ω^e + ξ = ξ`, so `ω^(e+1) ≤ ξ`, contradicting `lt_opow_succ_log_self`!
        have h3 : (ω : O) ^ e * ω ≤ ξ := by
          have hstep : ∀ n : ℕ, (ω : O) ^ e * (n : O) ≤ ξ := by
            intro n
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [Nat.cast_succ, mul_add_one]
              -- Wait: `ω^e + ξ = ξ`, so `ω^e * n + ω^e`? Use `ω^e + (ω^e * n) = ω^e * (n + 1)`!
              calc (ω : O) ^ e * (n : O) + (ω : O) ^ e
                  = (ω : O) ^ e + (ω : O) ^ e * (n : O) := by
                    rw [← mul_one_add, ← mul_add_one]
                    congr 1
                    rw [← Nat.cast_one, ← Nat.cast_add, add_comm, Nat.cast_add, Nat.cast_one]
                _ ≤ (ω : O) ^ e + ξ := (add_le_add_iff_left _).2 ihn
                _ ≤ ξ := h1
          have eq_sup : (ω : O) ^ e * ω = ⨆ n : ℕ, (ω : O) ^ e * (n : O) := by
            apply le_antisymm
            · apply le_of_forall_lt
              intro z hz
              have hq : z / (ω : O) ^ e < ω := by
                by_contra h
                exact hz.not_ge ((mul_le_mul_right (not_lt.1 h) _).trans (Ordinal.mul_div_le z _))
              obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hq
              have hz' : z < (ω : O) ^ e * ((n + 1 : ℕ) : O) := by
                rw [Nat.cast_succ, mul_add_one]
                calc z = (ω : O) ^ e * (z / (ω : O) ^ e) + z % (ω : O) ^ e := (Ordinal.div_add_mod _ _).symm
                  _ = (ω : O) ^ e * (n : O) + z % (ω : O) ^ e := by rw [hn]
                  _ < (ω : O) ^ e * (n : O) + (ω : O) ^ e :=
                    (add_lt_add_iff_left _).2 (Ordinal.mod_lt _ (Ordinal.opow_pos _ Ordinal.omega0_pos).ne')
              exact hz'.trans_le (Ordinal.le_iSup (fun n : ℕ => (ω : O) ^ e * (n : O)) (n + 1))
            · exact Ordinal.iSup_le fun n => mul_le_mul_right (Ordinal.natCast_lt_omega0 n).le _
          rw [eq_sup]; exact Ordinal.iSup_le hstep
        rw [← Ordinal.opow_add_one] at h3
        exact h2.not_ge h3
      obtain ⟨σ, γ, hσ, hγ⟩ := ih r r_lt hrp
      exact ⟨(ω : O) ^ e + σ, γ, by rw [← eq, hσ, add_assoc], hγ.trans r_lt.le⟩
where
  Ordinal.add_nat_comm (n m : ℕ) : (n : O) + (m : O) = (m : O) + (n : O) := by
    norm_cast; exact Nat.add_comm n m

theorem relLh_lt_fixed_of_mu_lt {ρ α L e : O} (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L) (ep : (ω : O) ^ α = α)
    (hκlim : Order.IsSuccLimit (relKappa ρ α))
    (hdouble : relKappa ρ α + relKappa ρ α ≤ L)
    (αe : α<e) (eE : (ω:O)^e=e) (he : HasRelKappa α e) (fe : relKappa α e=e)
    (hκ : relKappa ρ α < e) (hμlt : relMuVal ρ (relKappa ρ α) L < e) :
    L < e := by
  let κ := relKappa ρ α
  have p := C.p
  have ap := C.ap
  have E := eE
  have Lp := C.ap.trans αe
  have Elim := eps_limit E Lp
  have hμ := relMuVal_addIndecomp p B hdouble
  have ind : IsPrincipal (· + ·) (relMuVal ρ κ L) := fun a b am bm =>
    ((add_lt_add_iff_left a).2 bm).trans_eq (hμ.2 a am)
  obtain ⟨η, hη⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 ind).resolve_left hμ.1.ne'
  have hη' : (ω : O) ^ η = relMuVal ρ κ L := hη
  have small : η < e := (opow_exp_lt_iff E).1 (hη'.symm ▸ hμlt)
  obtain ⟨hcap, hlow⟩ := relPowerCap_ridx_and_terminal_lt_fixed C W B ep hκlim hη' αe eE he fe small
  -- Uniform bound `B₀ := relKappa α (α * η + 1) < e` on every `relPowerWidthIdx δ` (`δ < η`)
  have hidx_lt : α * η + 1 < e :=
    Elim.add_one_lt ((eps_principal E).2 αe small)
  have hD := below_fixed_data ep he fe hidx_lt
  let B₀ := relKappa α (α * η + 1)
  have hB₀_lt : B₀ < e := hD.2.1
  have hwidth_le : ∀ ξ < relMuVal ρ κ L, relNuWidth ρ κ L ξ ≤ κ * B₀ := by
    intro ξ hξ
    rcases eq_zero_or_pos ξ with rfl | ξp
    · have e : relNuVal ρ κ L 0 + relNuWidth ρ κ L 0 = relNuVal ρ κ L 0 + κ := by
        rw [relNuWidth_endpoint p B hξ, relNuVal_succ_eq_lh2_add_kappa p B hξ,
          relLh2_nuVal_zero p B, relNuVal_zero p B]
      rw [add_left_cancel e]
      have h1B : (1 : O) ≤ B₀ := by
        have := le_relKappa hD.1
        exact (le_add_self : (1 : O) ≤ α * η + 1).trans this
      exact (mul_one κ).symm.trans_le (mul_le_mul_right h1B κ)
    · obtain ⟨σ, δ, hξ_eq, hδ_le⟩ := exists_last_power ξ ξp
      have δη : δ < η := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1
        (hδ_le.trans_lt (hη'.symm ▸ hξ))
      have hδ_lt_μ : (ω : O) ^ δ < relMuVal ρ κ L := hδ_le.trans_lt hξ
      rw [hξ_eq, relNuWidth_shift_power p B (hξ_eq ▸ hξ), ← relPowerWidthIdx_mul p B hδ_lt_μ]
      apply mul_le_mul_right _ κ
      have h1 : relPowerWidthIdx ρ κ L δ ≤ relPowerCap ρ α L δ := Ordinal.le_mul_right _ ap
      have h2 : ridx α (relPowerCap ρ α L δ) < α * η + 1 :=
        (hcap δ δη).trans_lt (Order.lt_add_one_iff.2 (mul_le_mul_right (Order.add_one_le_of_lt δη) α))
      exact h1.trans (lt_relKappa_of_ridx_lt ap hD.1 h2).le
  -- Induct on `ξ ≤ μ`: `ν_ξ ≤ κ + (κ * B₀) * ξ`
  have hν_le : ∀ ξ ≤ relMuVal ρ κ L, relNuVal ρ κ L ξ ≤ κ + (κ * B₀) * ξ := by
    intro ξ
    induction ξ using Ordinal.limitRecOn with
    | zero => intro _; rw [relNuVal_zero p B, mul_zero, add_zero]
    | add_one ξ ih =>
      intro hξ1
      have hξ : ξ < relMuVal ρ κ L := (lt_add_one ξ).trans_le hξ1
      rw [← relNuWidth_endpoint p B hξ, mul_add_one, ← add_assoc]
      exact add_le_add (ih hξ.le) (hwidth_le ξ hξ)
    | limit ξ lim ih =>
      intro hξ
      rw [relNuVal_isLimit_eq_iSup p B lim hξ]
      refine Ordinal.iSup_le fun ζ => ?_
      exact (ih ζ.1 ζ.2 (ζ.2.le.trans hξ)).trans
        ((add_le_add_iff_left κ).2 (mul_le_mul_right ζ.2.le _))
  have hν_lt : relNuVal ρ κ L (relMuVal ρ κ L) < e :=
    (hν_le _ le_rfl).trans_lt
      ((eps_principal E).1 hκ ((eps_principal E).2 ((eps_principal E).2 hκ hB₀_lt) hμlt))
  -- Finally `L < rchart (rlow L + 1) = ν_μ + κ * q' + κ_{r'} < e`
  let c := rlow ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) L
  have hL_lt : L < rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) (c + 1) := by
    by_contra hge
    exact (lt_add_one c).not_ge ((rchart_le_iff p C.hk ap (nuVal_mem_nuSet p B le_rfl).1.2).1 (not_lt.1 hge))
  have hc1_lt : c + 1 < e := Elim.add_one_lt hlow
  have hq_lt : (c + 1) / α < e := by
    by_contra h
    exact hc1_lt.not_ge ((Ordinal.le_mul_right (e) ap).trans
      ((mul_le_mul_right (not_lt.1 h) α).trans (Ordinal.mul_div_le (c + 1) α)))
  have hr_lt : relKappa ρ ((c + 1) % α) < e :=
    (small_kappa C.hk (mod_lt' ap (c + 1))).trans hκ
  refine hL_lt.trans ?_
  unfold rchart
  exact (eps_principal E).1 ((eps_principal E).1 hν_lt ((eps_principal E).2 hκ hq_lt)) hr_lt

#print axioms relPowerCap_ridx_and_terminal_lt_fixed
#print axioms relLh_lt_fixed_of_mu_lt
end LogicUnity.CrossRepo.DotLinkSixFixedCap
