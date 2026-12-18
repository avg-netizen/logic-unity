import LogicUnity.CrossRepo.DotWilkenBridgeFirstVeblenBand
import LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand

namespace LogicUnity.CrossRepo.DotWilkenBridgeWilkenFirstBand
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O)
open RnQ2DirectUpper (unit unit_epsilon_fixed)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local
  bigTheta_std_two_two_zero_eq_gamma0 bigTheta_std_two_two_zero_lt_oneInf)
open Wilken2021W22Witness (theta0_data theta0_argD low_theta_eq_opow)
open DotWilkenBridgeFirstVeblenBand
open RnCarlsonRow2Recurrence (muVal)

theorem unit_lt_wilken_cut : unit < oneInf stdΩ := by
  have uG : unit < Γ₀ :=
    veblen_lt_gamma0_of_lt ((Ordinal.natCast_lt_omega0 2 : (2:O)<ω).trans omega0_lt_gamma0_local)
      (zero_le.trans_lt omega0_lt_gamma0_local)
  exact uG.trans (bigTheta_std_two_two_zero_eq_gamma0 ▸ bigTheta_std_two_two_zero_lt_oneInf)

private theorem omega1_term : TLim stdΩ 1 (stdΩ 1) := by
  rw [←thetaLim_zero stdLadder 1]
  exact .high le_rfl (stdLadder.pos 3) (.lowΩ (stdLadder.pos 1))

private theorem omega1_term_zero : TLim stdΩ 0 (stdΩ 1) := by
  rw [←thetaLim_zero stdLadder 1]
  exact .high (by decide) (stdLadder.pos 3) (.lowΩ (stdLadder.pos 0))

private theorem band_dom (η : O) (e : η < unit) : stdΩ 1+η < thetaLimSup stdΩ 1 := by
  have small := e.trans (unit_lt_wilken_cut.trans (oneInf_lt stdLadder))
  exact dom_add stdLadder omega1_term small
    (stdLadder.principal 2 (stdLadder.lt_succ 1) (small.trans (stdLadder.lt_succ 1)))

private theorem eps_index {x : O} (e : IsEps x) : ∃ η : O, x=ε_ η := by
  have H : x ∈ Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    have e0 := Order.lt_one_iff.1 hb
    subst b
    simpa only [veblen_zero_apply] using (show (ω:O)^x=x from e)
  obtain ⟨η,eq⟩ := H
  exact ⟨η,eq.symm⟩

/-- The first collapsing band exhausts the entire open first
Veblen interval, not just ε-indices through ω. -/
theorem theta_first_veblen_band (η : O) (small : η<unit) :
    thetaLim stdΩ 0 (stdΩ 1+η)=ε_ η := by
  revert small
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro small
    let Ω := stdΩ
    let L := stdLadder
    let e : O := ε_ η
    have eU : e<unit := ((veblen_right_strictMono 1) small).trans_eq unit_epsilon_fixed
    have eΩ : e<Ω 1 := eU.trans (unit_lt_wilken_cut.trans (oneInf_lt L))
    have ηe : η<e := EffectiveSelfIndexedEpsilon.strict_epsilon_below_top small
    have e1 : (1:O)<e := one_lt_omega0.trans (omega0_lt_epsilon _)
    have eE : IsEps e := omega0_opow_epsilon _
    have dom := band_dom η small
    have Qt := ((thetaLim_epsilon_iff L dom).2 le_self_add).1
    obtain ⟨k,K⟩ := eps_index Qt
    have lower : e ≤ thetaLim Ω 0 (Ω 1+η) := by
      change thetaLim stdΩ 0 (stdΩ 1+η)=ε_ k at K
      rw [K]
      refine (veblen_le_veblen_iff_right).2 ?_
      by_contra! lt
      have ηΩ := small.trans (unit_lt_wilken_cut.trans (oneInf_lt L))
      have z := thetaLim_add_lt L (dvd_refl (Ω 1)) lt ηΩ dom
      change thetaLim stdΩ 0 (stdΩ 1+k) < thetaLim stdΩ 0 (stdΩ 1+η) at z
      rw [ih k lt (lt.trans small),K] at z
      exact (lt_irrefl _ z)
    obtain ⟨n,hn,hd⟩ := lt_thetaLimSup_iff.1 dom
    have eq : ∀ ξ≤Ω 1+η, thetaLim Ω 0 ξ=theta Ω n 0 ξ := fun ξ hξ =>
      thetaLim_eq L hn (hξ.trans_lt hd)
    have h0 : Ω 0=1 := rfl
    have cand : Candidate Ω n 0 (theta Ω n) (theta Ω n 0) (Ω 1+η) e := by
      refine ⟨eΩ,?_,?_⟩
      · intro x hx
        induction hx with
        | lowΩ h => exact fun _ => h.trans (h0 ▸ e1)
        | lowβ h => exact fun _ => h
        | add _ _ ih1 ih2 =>
          exact fun hxΩ => principal_of_eps eE (ih1 (le_self_add.trans_lt hxΩ))
            (ih2 (le_add_self.trans_lt hxΩ))
        | @high k ξ hk hkn _ _ _ =>
          exact fun h => (h.not_ge ((L.strictMono.monotone (by omega)).trans
            (Omega_le_theta hkn L))).elim
        | @self ξ hξ _ hs =>
          intro _
          rw [←eq ξ hξ.le]
          by_cases ξΩ : ξ<Ω 1
          · rw [low_theta_eq_opow L 0 ξ ξΩ]
            have hl : log ω (Ω 0)<e := (log_le_self _ _).trans_lt (h0 ▸ e1)
            have xe := hs ξΩ
            have ex : expoT (log ω (Ω 0)) ξ < e := by
              by_cases t : EpsTail (ω ^ log ω (Ω 0)) ξ
              · rw [expoT_of_tail t, ← Order.succ_eq_add_one]
                exact (isSuccLimit_of_eps eE).succ_lt xe
              · rw [expoT_of_not_tail t]
                exact principal_of_eps eE hl xe
            exact ((opow_lt_opow_iff_right one_lt_omega0).2 ex).trans_eq eE
          · have rr : Ω 1 + (ξ - Ω 1)=ξ := Ordinal.add_sub_cancel_of_le (le_of_not_gt ξΩ)
            have dd : ξ-Ω 1<η := (add_lt_add_iff_left _).1 (rr ▸ hξ)
            rw [←rr, ih _ dd (dd.trans small)]
            exact (veblen_right_strictMono 1) dd
      · have hz : Hull Ω n 0 (theta Ω n) (theta Ω n 0) (Ω 1+η) e (theta Ω n 1 0) :=
          Hull.high (by decide) hn (L.pos 3) (Hull.lowΩ (L.pos 0))
        rw [theta_zero hn L] at hz
        exact Hull.add hz (Hull.lowβ ηe)
    exact le_antisymm ((eq _ le_rfl).trans_le (theta_le_of_candidate (by omega) cand)) lower

theorem wilken_mu_eq_omega_below_phi_two {α : O} (αu : α<unit)
    (ep : (ω:O)^α=α) : muBase 1 α=ω := by
  obtain ⟨η,rfl⟩ := eps_index ep
  have hη := (right_le_veblen 1 η).trans_lt αu
  have H := theta_first_veblen_band η hη
  have D := band_dom η hη
  have ηI := hη.trans unit_lt_wilken_cut
  have ηΩ := ηI.trans (oneInf_lt stdLadder)
  have tη : TLim stdΩ 0 η := (TLim_zero_iff_lt_oneInf stdLadder ηΩ).2 ηI
  have a := (theta0_data stdLadder D (.add omega1_term_zero tη)).2
  rw [H] at a
  let M := baseLadder (.inr ep)
  have d := theta0_argD stdLadder D (dvd_refl _) ηΩ
  rw [H] at d
  have ar : argD stdΩ (ε_ η)=stdΩ 1*(0+(1:ℕ)) := by simpa using d
  have it : iotaT stdΩ (baseΩ (ε_ η)) 0=0 := iotaT_eq stdLadder M a (IT.zero M)
  rw [muBase,baseΩ_one]
  change muOp stdΩ (baseΩ (ε_ η)) (ε_ η)=ω
  rw [muOp_eq stdLadder (dvd_zero ω) ar,it,chi_of_lt (M.pos 0)]
  simp [opow_one]

theorem pure_mu_bridge_below_phi_two {R : Rows} (hR : presents (·≤2) false R) {α : O}
    (αu : α<unit) (ep : (ω:O)^α=α) :
    muVal R α=muBase 1 α :=
  (native_mu_eq_omega_below_phi_two hR αu ep).trans (wilken_mu_eq_omega_below_phi_two αu ep).symm

#print axioms theta_first_veblen_band
#print axioms pure_mu_bridge_below_phi_two
end LogicUnity.CrossRepo.DotWilkenBridgeWilkenFirstBand
