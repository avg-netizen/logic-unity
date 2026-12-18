import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand
import LogicUnity.CrossRepo.HeightStopsTerminalCaps

namespace LogicUnity.CrossRepo.DotWilkenBridgeArithmetic
open Ordinal Order Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O)
open HeightStopsTerminalCaps (nextEps nextEps_le_of_lt_eps nextEps_isEps lt_nextEps)
open Wilken2021W22Witness (theta0_data theta0_argD low_theta_eq_opow)

private theorem band_data {Ω : ℕ → O} (L : Ladder Ω) {t : O} (tI : t < oneInf Ω) :
    Ω 1+t < thetaLimSup Ω 1 ∧ IsEps (thetaLim Ω 0 (Ω 1+t)) ∧
     thetaLim Ω 0 (Ω 1+t) < oneInf Ω ∧ t < thetaLim Ω 0 (Ω 1+t) := by
  have tΩ := tI.trans (oneInf_lt L)
  have tT : TLim Ω 0 t := (TLim_zero_iff_lt_oneInf L tΩ).2 tI
  have D : TLim Ω 1 (Ω 1) := by
    rw [←thetaLim_zero L 1]
    exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))
  have dom := dom_add L D tΩ (L.principal 2 (L.lt_succ 1) (tΩ.trans (L.lt_succ 1)))
  have H : TLim Ω 0 (Ω 1) := by
    rw [←thetaLim_zero L 1]
    exact .high (by decide) (L.pos 3) (.lowΩ (L.pos 0))
  have b := (theta0_data L dom (.add H tT)).2
  exact ⟨dom,((thetaLim_epsilon_iff L dom).2 le_self_add).1,b,
    lt_thetaLim_add L (dvd_refl _) tΩ dom⟩

/-- Every ordinary successor epsilon below the Wilken cut has a
representative with collapsing quotient one. No global
`θ₀(Ω₁+η)=ε_η` claim is required. -/
theorem successorEps_band_arg_of_ladder {Ω : ℕ → O} (L : Ladder Ω) {β : O}
    (τβ : Ω 0 ≤ β) (hβ : β < oneInf Ω) :
    ∃ t ≤ β, thetaLim Ω 0 (Ω 1+t)=nextEps β ∧
      argD Ω (nextEps β)=Ω 1 ∧ nextEps β < oneInf Ω := by
  let e := nextEps β
  let F (t : O) := thetaLim Ω 0 (Ω 1+t)
  let S : Set O := {t | t≤β ∧ β<F t}
  have Sh : S.Nonempty := ⟨β,le_rfl,(band_data L hβ).2.2.2⟩
  let t := sInf S
  have tm : t∈S := csInf_mem Sh
  have min (s : O) (st : s<t) : F s ≤ β := by
    by_contra! big
    have sm : s∈S := ⟨st.le.trans tm.1,big⟩
    exact st.not_ge (csInf_le (OrderBot.bddBelow S) sm)
  have tI := tm.1.trans_lt hβ
  obtain ⟨dom,eps,FW,-⟩ := band_data L tI
  have le : e ≤ F t := nextEps_le_of_lt_eps tm.2 eps
  have tΩ := tI.trans (oneInf_lt L)
  have eΩ : e < Ω 1 := le.trans_lt (FW.trans (oneInf_lt L))
  have et : t < e := tm.1.trans_lt (lt_nextEps β)
  have eE : IsEps e := nextEps_isEps β
  have e1 : Ω 0 < e := τβ.trans_lt (lt_nextEps β)
  obtain ⟨n,hn,hd⟩ := lt_thetaLimSup_iff.1 dom
  have eq : ∀ ξ≤Ω 1+t, thetaLim Ω 0 ξ=theta Ω n 0 ξ := fun ξ hξ =>
    thetaLim_eq L hn (hξ.trans_lt hd)
  have cand : Candidate Ω n 0 (theta Ω n) (theta Ω n 0) (Ω 1+t) e := by
    refine ⟨eΩ,?_,?_⟩
    · intro x hx
      induction hx with
      | lowΩ h => exact fun _ => h.trans e1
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
          have hl : log ω (Ω 0)<e := (log_le_self _ _).trans_lt e1
          have xe := hs ξΩ
          have ex : expoT (log ω (Ω 0)) ξ < e := by
            by_cases h : EpsTail (ω ^ log ω (Ω 0)) ξ
            · rw [expoT_of_tail h, ← Order.succ_eq_add_one]
              exact (isSuccLimit_of_eps eE).succ_lt xe
            · rw [expoT_of_not_tail h]
              exact principal_of_eps eE hl xe
          exact ((opow_lt_opow_iff_right one_lt_omega0).2 ex).trans_eq eE
        · have rr : Ω 1 + (ξ - Ω 1)=ξ := Ordinal.add_sub_cancel_of_le (le_of_not_gt ξΩ)
          have st : ξ-Ω 1<t := (add_lt_add_iff_left _).1 (rr ▸ hξ)
          rw [←rr]
          exact (min _ st).trans_lt (lt_nextEps β)
    · have hz : Hull Ω n 0 (theta Ω n) (theta Ω n 0) (Ω 1+t) e (theta Ω n 1 0) :=
        Hull.high (by decide) hn (L.pos 3) (Hull.lowΩ (L.pos 0))
      rw [theta_zero hn L] at hz
      exact Hull.add hz (Hull.lowβ et)
  have eF : F t = e := le_antisymm ((eq _ le_rfl).trans_le (theta_le_of_candidate (by omega) cand)) le
  have d := theta0_argD L dom (dvd_refl _) tΩ
  change argD Ω (F t) = Ω 1 at d
  rw [eF] at d
  have FF : F t < oneInf Ω := FW
  rw [eF] at FF
  exact ⟨t,tm.1,eF,d,FF⟩

theorem successorEps_band_arg {β : O} (hβ : β < oneInf stdΩ) :
    ∃ t ≤ β, thetaLim stdΩ 0 (stdΩ 1+t)=nextEps β ∧
      argD stdΩ (nextEps β)=stdΩ 1 ∧ nextEps β < oneInf stdΩ := by
  by_cases h : (1:O) ≤ β
  · exact successorEps_band_arg_of_ladder stdLadder h hβ
  · have b : β=0 := Order.lt_one_iff.1 (lt_of_not_ge h)
    subst β
    have e : nextEps (0:O) = thetaLim stdΩ 0 (stdΩ 1) := by
      have H := Wilken2021W28FirstEpsilonBand.theta_first_epsilon stdLadder
      refine le_antisymm (nextEps_le_of_lt_eps (zero_lt_one.trans H.1.1) H.1.2) ?_
      exact H.2 ⟨(DotAnswerCoreWall.admissible_epsilon (nextEps_isEps 0)).1,nextEps_isEps _⟩
    have td := Wilken2021W28FirstEpsilonBand.first_theta_data stdLadder
    refine ⟨0,le_rfl,?_,?_,e.symm ▸ td.2⟩
    · rw [add_zero,e]
    · rw [e]
      simpa using theta0_argD stdLadder (s:=0)
        (by simpa using Omega_lt_thetaLimSup stdLadder 0) (dvd_refl _) (stdLadder.pos 1)

theorem muBase_nextEps_at_or_above {τ β : O} (hτ : IsE1 τ) (τβ : τ ≤ β)
    (hβ : β < infOp τ) : muBase τ (nextEps β) = ω := by
  let Ω := baseΩ τ
  let e := nextEps β
  let L := baseLadder hτ
  let M := baseLadder (.inr (nextEps_isEps β))
  obtain ⟨t,_,_,eq,U⟩ := successorEps_band_arg_of_ladder L (by rwa [baseΩ_zero]) hβ
  have ar : argD Ω e = Ω 1*(0+(1:ℕ)) := by simpa using eq
  have it : iotaT Ω (baseΩ e) 0 = 0 := iotaT_eq L M U (IT.zero M)
  rw [muBase, muOp_eq L (dvd_zero ω) ar, it, chi_of_lt (M.pos 0)]
  simp [opow_one]

theorem muBase_one_nextEps {β : O} (hβ : β < infOp 1) :
    muBase 1 (nextEps β) = ω := by
  have hW : β < oneInf stdΩ := by rwa [← baseΩ_one]
  obtain ⟨t,_,_,eq,U⟩ := successorEps_band_arg hW
  let e := nextEps β
  let M := baseLadder (.inr (nextEps_isEps β))
  have ar : argD stdΩ e = stdΩ 1*(0+(1:ℕ)) := by simpa using eq
  have it : iotaT stdΩ (baseΩ e) 0 = 0 := iotaT_eq stdLadder M U (IT.zero M)
  rw [muBase, baseΩ_one, muOp_eq stdLadder (dvd_zero ω) ar, it, chi_of_lt (M.pos 0)]
  simp [opow_one]

#print axioms muBase_nextEps_at_or_above
#print axioms successorEps_band_arg
#print axioms muBase_one_nextEps
end LogicUnity.CrossRepo.DotWilkenBridgeArithmetic
