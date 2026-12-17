import LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
import LogicUnity.CrossRepo.RnLimitAtoms
namespace LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand
open Ordinal Order Set
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W22Witness (low_theta_eq_opow theta0_data theta0_argD)
open scoped Classical
noncomputable section

theorem theta_first_epsilon {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) :
    IsLeast {e : Ordinal.{0} | Ω 0<e ∧ IsEps e} (thetaLim Ω 0 (Ω 1)) := by
  let z := thetaLim Ω 0 (Ω 1)
  have dom := Omega_lt_thetaLimSup L 0
  have ze := (thetaLim_epsilon_iff L dom).2 le_rfl
  let S : Set Ordinal.{0} := {e | Ω 0<e ∧ IsEps e}
  have zS : z∈S := ⟨ze.2,ze.1⟩
  let e := sInf S
  have em : e∈S := csInf_mem ⟨z,zS⟩
  have elo : e≤z := csInf_le' zS
  have ehi : e<Ω 1 := elo.trans_lt (thetaLim_lt L dom)
  have eq : ∀ ξ≤Ω 1, thetaLim Ω 0 ξ=theta Ω 2 0 ξ := by
    intro ξ hξ
    exact thetaLim_eq L (by decide) (hξ.trans_lt (Omega_lt_thetaSup_top L 1))
  have cand : Candidate Ω 2 0 (theta Ω 2) (theta Ω 2 0) (Ω 1) e := by
    refine ⟨ehi,?_,?_⟩
    · intro x hx
      induction hx with
      | lowΩ h => exact fun _ => h.trans em.1
      | lowβ h => exact fun _ => h
      | add _ _ ih1 ih2 =>
        exact fun hxΩ => principal_of_eps em.2 (ih1 (le_self_add.trans_lt hxΩ))
          (ih2 (le_add_self.trans_lt hxΩ))
      | @high k ξ hk hn _ _ _ =>
        exact fun h => (h.not_ge ((L.strictMono.monotone (by omega)).trans
          (Omega_le_theta hn L))).elim
      | @self ξ hξ _ ih =>
        intro _
        have xe := ih hξ
        rw [←eq ξ hξ.le,low_theta_eq_opow L 0 ξ hξ]
        have no : ¬ EpsTail (ω ^ log ω (Ω 0)) ξ := by
          rw [opow_log_Omega0 L]
          rintro ⟨δ,n,hd,ld,ee⟩
          exact ((csInf_le' (s := S) ⟨ld,hd⟩).not_gt
            ((show δ≤ξ from ee.symm ▸ le_self_add).trans_lt xe))
        rw [expoT_of_not_tail no]
        have ll : log ω (Ω 0)<e := (log_le_self _ _).trans_lt em.1
        exact ((opow_lt_opow_iff_right one_lt_omega0).2 (principal_of_eps em.2 ll xe)).trans_eq em.2
    · rw [←theta_zero (Ω := Ω) (n := 2) (m := 1) (by decide) L]
      have h : Hull Ω 2 0 (theta Ω 2) (theta Ω 2 0) (theta Ω 2 1 0) e 0 :=
        .lowΩ (L.pos 0)
      exact Hull.high (by decide) (by decide) (L.pos 3) h
  have le : z≤e := (eq _ le_rfl).trans_le (theta_le_of_candidate (by decide) cand)
  exact ⟨zS,fun x hx => le.trans (csInf_le' hx)⟩

theorem first_theta_data {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) :
    IsTheta0 Ω (thetaLim Ω 0 (Ω 1)) ∧ thetaLim Ω 0 (Ω 1)<oneInf Ω := by
  have h : TLim Ω 0 (Ω 1) := by
    rw [←thetaLim_zero L 1]
    exact .high (by decide) (L.pos 3) (.lowΩ (L.pos 0))
  exact theta0_data L (Omega_lt_thetaLimSup L 0) h

theorem first_theta_mu (τ : Ordinal.{0}) (hτ : IsE1 τ) :
    muBase τ (thetaLim (baseΩ τ) 0 (baseΩ τ 1)) = ω := by
  let Ω := baseΩ τ
  let L := baseLadder hτ
  let a := thetaLim Ω 0 (Ω 1)
  let A := baseΩ a
  have e : IsEps a := (theta_first_epsilon L).1.2
  have M : Ladder A := baseLadder (.inr e)
  have aI : a<oneInf Ω := (first_theta_data L).2
  have d : argD Ω a = Ω 1 := by
    have h := theta0_argD L (s := 0) (by simpa using Omega_lt_thetaLimSup L 0) (dvd_refl _) (L.pos 1)
    simpa [a] using h
  have ar : argD Ω a=Ω 1*(0+(1:ℕ)) := by simpa using d
  have it : iotaT Ω A 0=0 := iotaT_eq L M aI (IT.zero M)
  change muOp Ω A a=ω
  rw [muOp_eq L (dvd_zero ω) ar,it,chi_of_lt (M.pos 0)]
  simp [opow_one]


private theorem eps_index {x : Ordinal.{0}} (e : IsEps x) : ∃ i, x = ε_ i := by
  have hm : x ∈ Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    have hb0 : b = 0 := Order.lt_one_iff.mp hb
    subst b
    simpa [veblen_zero] using (show ω ^ x = x from e)
  obtain ⟨i, hi⟩ := hm
  exact ⟨i, hi.symm⟩

private theorem omega_lt_Omega1 {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) : ω < Ω 1 := by
  rw [← Cardinal.ord_aleph0, ← L.card_ord 0, Cardinal.ord_lt_ord]
  exact L.aleph0_lt 0

private theorem Omega1_term {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) : TLim Ω 1 (Ω 1) := by
  rw [←thetaLim_zero L 1]
  exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))

private theorem band_dom {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) {η : Ordinal.{0}} (hη : η≤ω) :
    Ω 1 + η < thetaLimSup Ω 1 :=
  dom_add L (Omega1_term L) (hη.trans_lt (omega_lt_Omega1 L))
    (L.principal 2 (L.lt_succ 1) (hη.trans_lt ((omega_lt_Omega1 L).trans (L.lt_succ 1))))

private theorem band_eps {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) {η : Ordinal.{0}} (hη : η≤ω) :
    IsEps (thetaLim Ω 0 (Ω 1 + η)) := by
  exact ((thetaLim_epsilon_iff L (band_dom L hη)).2 le_self_add).1

private theorem band_lt {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) {d η : Ordinal.{0}} (h : d<η) (hη : η≤ω) :
    thetaLim Ω 0 (Ω 1 + d) < thetaLim Ω 0 (Ω 1 + η) := by
  refine thetaLim_lt_of_lt L (band_dom L (h.le.trans hη)) (band_dom L hη)
    ((add_lt_add_iff_left _).2 h) ?_
  have z := starLim_add_low L (Omega1_term L) ((h.le.trans hη).trans_lt (omega_lt_Omega1 L))
  rw [starLim_Omega1 L, zero_max] at z
  obtain ⟨i,eq⟩ := eps_index (band_eps L hη)
  exact z.trans_lt ((h.le.trans hη).trans_lt (eq ▸ omega0_lt_epsilon i))

private theorem band_lower {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) (η : Ordinal.{0}) :
    η≤ω → ε_ η ≤ thetaLim Ω 0 (Ω 1 + η) := by
  induction η using Ordinal.lt_wf.induction with
  | h η ih =>
    intro hη
    obtain ⟨i, eq⟩ := eps_index (band_eps L hη)
    rw [eq]
    refine (veblen_le_veblen_iff_right).2 (le_of_not_gt fun lt => ?_)
    exact ((ih i lt (lt.le.trans hη)).trans_lt (band_lt L lt hη)).not_ge eq.le

/-- The whole first band, including ε_ω, has one quotient in the collapsing argument. -/
theorem theta_band (η : Ordinal.{0}) (hη : η≤ω) :
    thetaLim stdΩ 0 (stdΩ 1 + η) = ε_ η := by
  revert hη
  induction η using Ordinal.lt_wf.induction with
  | h η ih =>
    intro hη
    let Ω := stdΩ
    have L : Ladder Ω := stdLadder
    let e : Ordinal.{0} := ε_ η
    have eΩ : e<Ω 1 := ((veblen_le_veblen_iff_right).2 hη).trans_lt
      ((band_lower L ω le_rfl).trans_lt (thetaLim_lt L (band_dom L le_rfl)))
    have we : ω<e := omega0_lt_epsilon η
    have e1 : (1 : Ordinal.{0})<e := one_lt_omega0.trans we
    have eE : IsEps e := omega0_opow_epsilon η
    obtain ⟨n,hn,hd⟩ := lt_thetaLimSup_iff.1 (band_dom L hη)
    have eq : ∀ ξ≤Ω 1+η, thetaLim Ω 0 ξ=theta Ω n 0 ξ := by
      intro ξ hξ
      exact thetaLim_eq L hn (hξ.trans_lt hd)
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
            rw [←rr, ih _ dd (dd.le.trans hη)]
            exact (veblen_right_strictMono 1) dd
      · have hz : Hull Ω n 0 (theta Ω n) (theta Ω n 0) (Ω 1+η) e (theta Ω n 1 0) :=
          Hull.high (by decide) hn (L.pos 3) (Hull.lowΩ (L.pos 0))
        rw [theta_zero hn L] at hz
        exact Hull.add hz (Hull.lowβ (hη.trans_lt we))
    exact le_antisymm ((eq _ le_rfl).trans_le (theta_le_of_candidate (by omega) cand)) (band_lower L η hη)

theorem mu_band (η : Ordinal.{0}) (hη : η≤ω) : muBase 1 (ε_ η) = ω := by
  let Ω := stdΩ
  have L : Ladder Ω := stdLadder
  have D := band_dom L hη
  have et : IsEps (ε_ η : Ordinal.{0}) := omega0_opow_epsilon η
  let M := baseLadder (.inr et)
  have hηΩ := hη.trans_lt (omega_lt_Omega1 L)
  obtain ⟨i, ei⟩ := eps_index ((theta_first_epsilon L).1.2)
  have wI : (ω : Ordinal.{0})<oneInf Ω :=
    (ei ▸ omega0_lt_epsilon i).trans (first_theta_data L).2
  have tη : TLim Ω 0 η := (TLim_zero_iff_lt_oneInf L hηΩ).2 (hη.trans_lt wI)
  have A := (theta0_data L D (TLim.add (by rw [←thetaLim_zero L 1]; exact TLim.high (by decide) (L.pos 3) (TLim.lowΩ (L.pos 0))) tη)).2
  rw [theta_band η hη] at A
  have d := theta0_argD L D (dvd_refl _) hηΩ
  rw [theta_band η hη] at d
  have ar : argD Ω (ε_ η)=Ω 1*(0+(1:ℕ)) := by simpa using d
  have it : iotaT Ω (baseΩ (ε_ η)) 0=0 := iotaT_eq L M A (IT.zero M)
  rw [muBase,baseΩ_one]
  change muOp Ω (baseΩ (ε_ η)) (ε_ η)=ω
  rw [muOp_eq L (dvd_zero ω) ar,it,chi_of_lt (M.pos 0)]
  simp [opow_one]


theorem eps_lt_inf (η : Ordinal.{0}) (hη : η≤ω) : ε_ η < infOp 1 := by
  let Ω := stdΩ
  have L : Ladder Ω := stdLadder
  obtain ⟨i, ei⟩ := eps_index ((theta_first_epsilon L).1.2)
  have wI : (ω : Ordinal.{0})<oneInf Ω :=
    (ei ▸ omega0_lt_epsilon i).trans (first_theta_data L).2
  have tη : TLim Ω 0 η := (TLim_zero_iff_lt_oneInf L (hη.trans_lt (omega_lt_Omega1 L))).2 (hη.trans_lt wI)
  have O1 : TLim Ω 0 (Ω 1) := by
    rw [←thetaLim_zero L 1]; exact TLim.high (by decide) (L.pos 3) (TLim.lowΩ (L.pos 0))
  rw [infOp_one,←theta_band η hη]
  exact (theta0_data L (band_dom L hη) (TLim.add O1 tη)).2

theorem ts_base_band (η : Ordinal.{0}) (hη : η≤ω) : tsBase 1 (ε_ η)=[ε_ η] := by
  let a : Ordinal.{0} := ε_ η
  have h1 : IsE1 (1 : Ordinal.{0}) := .inl rfl
  have a1 : 1<a := one_lt_omega0.trans (omega0_lt_epsilon η)
  have ae : IsEps a := omega0_opow_epsilon η
  have ai : a< infOp 1 := eps_lt_inf η hη
  have A := evalTheta h1 (epsP₁₉ ae) a1.le ai
  have ix : tsIndex 1 a=0 := by
    unfold tsIndex
    rw [Nat.findGreatest_eq_iff]
    refine ⟨Nat.zero_le _,fun h => (h rfl).elim,fun j z _ hj => ?_⟩
    rcases hj with rfl | ⟨jl,hm⟩
    · exact (Nat.lt_irrefl _ z)
    · obtain ⟨ep,_⟩ := loc_pos_eps h1 A z jl
      obtain ⟨i, ei⟩ := eps_index ep
      have lt := loc_strictMono (baseLadder h1) A jl le_rfl
      rw [loc_locLen (baseLadder h1) A,ei] at lt
      have iη : i<η := (veblen_lt_veblen_iff_right).1 lt
      rw [ei, mu_band i (iη.le.trans hη)] at hm
      exact (omega0_lt_epsilon η).not_ge hm
  change tsBase 1 a=[a]
  rw [tsBase_mult h1 (epsMult₁₉ ae) a1 ai,tsMult.eq_def,ix]
  simp

private theorem ts_ext_eq_unit {x : Ordinal.{0}} (h : x< infOp 1) : tsExt x=tsBase 1 x := by
  have seg := upsilonSeg_eq_zero_iff.2 (by rwa [upsilon_one])
  simpa [segPrefix,upsilon_zero] using tsExt_eq_base seg (.inl rfl)

theorem ts_band_top (η : Ordinal.{0}) (hη : η≤ω) :
    tsExt (ε_ η * ω)=[ε_ η,ω] := by
  let a : Ordinal.{0} := ε_ η
  have h1 : IsE1 (1 : Ordinal.{0}) := .inl rfl
  have ae : IsEps a := omega0_opow_epsilon η
  have a1 : 1<a := one_lt_omega0.trans (omega0_lt_epsilon η)
  have al : a<oneInf stdΩ := by rw [←infOp_one]; exact eps_lt_inf η hη
  have eq : a*ω = (ω : Ordinal.{0})^(a+1) := by
    rw [opow_add,opow_one,show ω^a=a from ae]
  have u : a*ω< infOp 1 := by
    rw [eq,infOp_one]
    exact opow_lt_oneInf stdLadder (oneInf_isPrincipal stdLadder al (one_lt_oneInf stdLadder))
  have mul := tsBase_mul_factor h1 (epsP₁₉ ae) a1 isPrincipal_add_one one_ne_zero
    (one_dvd _) (by simpa [opow_one] using u)
  have app : tsJoin 1 (ω : Ordinal.{0}) [a] = [a,ω] :=
    tsJoin_pos (r := []) rfl ⟨ae,a1,(mu_band η hη).ge⟩
  change tsExt (a*ω)=[a,ω]
  rw [ts_ext_eq_unit u,show tsBase 1 (a*ω)=tsJoin 1 ω (tsBase 1 a) by simpa [opow_one] using mul,
    ts_base_band η hη,app]

/-- The repaired syntactic ν endpoint is the exact ordinal tested by pure R₂. -/
theorem nu_band_top (η : Ordinal.{0}) (hη : η≤ω) :
    LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.nuPrincipal [ε_ η] ω = ε_ η * ω := by
  let x : Ordinal.{0} := ε_ η * ω
  have e : (ω : Ordinal.{0}) ^ (ε_ η+1)=x := by rw [opow_add,omega0_opow_epsilon,opow_one]
  have p : IsAddPrincipal x := ⟨e ▸ isPrincipal_add_omega0_opow _,
    (e ▸ opow_pos _ omega0_pos).ne'⟩
  exact ((LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.nu_fiber p).1
    (ts_band_top η hη)).2.symm

open OriginalProblems.Patterns in
theorem nu_band_top_has_R2_successor {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (η : Ordinal.{0}) (hη : η≤ω) :
    rows 2 (LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.nuPrincipal [ε_ η] ω)
      (ε_ η * (ω+1)) := by
  rw [nu_band_top η hη]
  rcases hη.eq_or_lt with eq | lt
  · rw [eq]; exact LogicUnity.CrossRepo.RnLimitAtoms.pair_eps_omega hR
  · obtain ⟨N,rfl⟩ := lt_omega0.1 lt
    exact LogicUnity.CrossRepo.RnLimitAtoms.pair_eps_nat hR N

section Numeric
open R1Calculator
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
theorem r1calc_mu_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_mu_successor : intervalCheck nOmega nOmegaPlus1 = true := by decide
end Numeric

end
end LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand

#print axioms LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.theta_first_epsilon
#print axioms LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.first_theta_mu
#print axioms LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.theta_band
#print axioms LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.mu_band
#print axioms LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.eps_lt_inf
#print axioms LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.ts_base_band
#print axioms LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.ts_band_top
#print axioms LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.nu_band_top
#print axioms LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.nu_band_top_has_R2_successor
#print axioms LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.r1calc_mu_endpoint
#print axioms LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.r1calc_mu_successor
