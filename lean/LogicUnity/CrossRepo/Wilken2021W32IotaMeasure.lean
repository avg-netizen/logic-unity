import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand
import LogicUnity.CrossRepo.Wilken2021W31GreedyResolution

namespace LogicUnity.CrossRepo.Wilken2021W32IotaMeasure
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand (theta_band mu_band eps_lt_inf)
open LogicUnity.CrossRepo.Wilken2021W22Witness (low_theta_eq_opow theta0_argD)

noncomputable section

/-- Under actual IT transport the resolved parameters can be shared. A high
θ node changes level, not its contribution to Definition 3.41 size. -/
theorem iota_code_transport {t a : O} (ht : IsE1 t) (ha : IsE1 a) (hi : a < infOp t)
    {n : ℕ} {x y : O} (h : IT (baseΩ t) (baseΩ a) n x y) :
    ∃ c d : Code, Valid c ∧ Valid d ∧ peak c=0 ∧ peak d=0 ∧ val c=x ∧ val d=y ∧
      termLength c=termLength d := by
  let L := baseLadder ht
  let M := baseLadder ha
  have hi' : baseΩ a 0<oneInf (baseΩ t) := hi
  induction h with
  | @par p hp =>
    obtain ⟨c,v,z,e⟩ := has_closed_representation p
    exact ⟨c,c,v,v,z,z,e,e,rfl⟩
  | @add n m p q p' q' hs pr nq dv np h₁ h₂ dv' i₁ i₂ =>
    obtain ⟨c,c',vc,vc',zc,zc',ec,ec',lc⟩ := i₁
    obtain ⟨d,d',vd,vd',zd,zd',ed,ed',ld⟩ := i₂
    exact ⟨.sum c d,.sum c' d',⟨vc,vd⟩,⟨vc',vd'⟩,by simp [peak,zc,zd],
      by simp [peak,zc',zd'],by simp [val,ec,ed],by simp [val,ec',ed'],
      by simp [termLength,lc,ld]⟩
  | @theta n k p p' hd hp ih =>
    obtain ⟨c,d,vc,vd,zc,zd,ec,ed,lc⟩ := ih
    have s := ((lt_thetaLimSup_iff_TLim (k := k+1) L).1 hd).2
    have tb := ((lt_thetaLimSup_iff_TLim (k := k) M).1 (hp.dom L M hi' hd)).2
    have zz : p=0 ↔ p'=0 := (hp.facts L M hi').2.2.2.2.2.1
    refine ⟨.theta t (k+1) c,.theta a k d,⟨ht,?_,vc⟩,⟨ha,?_,vd⟩,zc,zd,
      by simp [val,ec],by simp [val,ed],?_⟩
    · rwa [ec]
    · rwa [ed]
    · simp only [termLength,ec,ed,lc,zz]

/-- Source argument and translated large part have strictly different sizes:
the translated part uses exactly the size of the source large part, while
the actual enclosing nonzero collapse contributes four. -/
theorem iota_part_smaller {t a Δ η Δ' : O} (ht : IsE1 t) (ha : IsE1 a) (hi : a < infOp t)
    {n : ℕ} (hΔ : IT (baseΩ t) (baseΩ a) n Δ Δ') (pΔ : 0<Δ)
    (hd : Δ+η < baseΩ t 2) :
    ∃ src part : Code, Valid src ∧ Valid part ∧ peak src=0 ∧ peak part=0 ∧
      val src=thetaLim (baseΩ t) 0 (Δ+η) ∧ val part=Δ' ∧ termLength part+4≤termLength src := by
  obtain ⟨c,c',vc,vc',zc,zc',ec,ec',lc⟩ := iota_code_transport ht ha hi hΔ
  by_cases z : η=0
  · subst η
    simp only [add_zero] at hd ⊢
    exact ⟨.theta t 0 c,c',⟨ht,by rwa [ec],vc⟩,vc',zc,zc',by simp [val,ec],ec',
      by simp [termLength,ec,pΔ.ne',lc]⟩
  · obtain ⟨d,vd,zd,ed⟩ := has_closed_representation η
    have nz : Δ+η≠0 := (pΔ.trans_le le_self_add).ne'
    refine ⟨.theta t 0 (.sum c d),c',⟨ht,by simpa [val,ec,ed],⟨vc,vd⟩⟩,vc',
      by simp [peak,zc,zd],zc',by simp [val,ec,ed],ec',?_⟩
    simp only [termLength,val,ec,ed,if_neg nz,lc]
    omega

private theorem omega_lt_Omega : (ω : O)<stdΩ 1 := by
  rw [←Cardinal.ord_aleph0,←stdLadder.card_ord 0,Cardinal.ord_lt_ord]
  exact stdLadder.aleph0_lt 0

private theorem omega_arg_dom : stdΩ 1 + ω < thetaLimSup stdΩ 1 := by
  have h : TLim stdΩ 1 (stdΩ 1) := by
    rw [←thetaLim_zero stdLadder 1]
    exact TLim.high le_rfl (stdLadder.pos 3) (TLim.lowΩ (stdLadder.pos 1))
  exact dom_add stdLadder h omega_lt_Omega
    (stdLadder.principal 2 (stdLadder.lt_succ 1) (omega_lt_Omega.trans (stdLadder.lt_succ 1)))

abbrev eW : O := ε_ ω
def lamW : O := lambdaOp stdΩ (baseΩ eW) eW

theorem lambda_eps_omega : lamW=eW+1 := by
  have h1 : IsE1 (1:O) := .inl rfl
  have ep : IsEps eW := omega0_opow_epsilon ω
  have p : IsAddPrincipal eW := epsP₁₉ ep
  have b : (1:O)<eW := one_lt_omega0.trans (omega0_lt_epsilon ω)
  have hi := eps_lt_inf ω le_rfl
  have A := evalTheta h1 p b.le hi
  rw [baseΩ_one] at A
  have dd := theta0_argD stdLadder omega_arg_dom (dvd_refl _) omega_lt_Omega
  rw [theta_band ω le_rfl] at dd
  change argD stdΩ eW=stdΩ 1 at dd
  have ee : argE stdΩ eW=ω := by
    unfold argE
    change arg0 stdΩ (ε_ ω) % stdΩ 1 = ω
    rw [←theta_band ω le_rfl,arg0_thetaLim stdLadder omega_arg_dom]
    exact (lvl_split0 stdLadder (dvd_refl _) omega_lt_Omega).2
  have rs := (lemma_3_14a stdLadder (baseLadder (.inr ep)) (baseΩ_zero eW) A
    (dd.symm ▸ (stdLadder.pos 1).ne')).2
  change lamW = rhoOp (baseΩ eW) (muOp stdΩ (baseΩ eW) eW) + zetaDeg stdΩ eW at rs
  have mm : muOp stdΩ (baseΩ eW) eW=ω := by
    have k := mu_band ω le_rfl
    simpa [muBase,baseΩ_one] using k
  have logw : logend (ω : O)=1 := by
    simpa only [opow_one] using mu_log_pow 1
  have rr : rhoOp (baseΩ eW) (ω : O) = eW := by
    rw [rhoOp_eq (k := 1) (dvd_zero ω) (by simpa using logw),
      chi_of_lt ((baseLadder (.inr ep)).pos 0)]
    simp
  have zz : zetaDeg stdΩ eW=1 := by
    have hl : (ω : O)<supBelow stdΩ (stdΩ 1) ω := by
      have hθ : thetaLim stdΩ 0 (stdΩ 1+0)=ε₀ := theta_band 0 zero_le
      exact (omega0_lt_epsilon 0).trans_le
        (le_csSup (supBelow_bdd stdLadder (dvd_refl _) omega_lt_Omega omega_arg_dom)
          ⟨0,omega0_pos,hθ⟩)
    rw [zetaDeg_eq stdLadder A,ee,dd,if_pos hl,logw]
  rw [rs,mm,rr,zz]

/-- At ε_ω the literal Definition 3.43(6) λ-argument goes UP as an ordinal. -/
theorem epsilon_depth_ordinal_increases : eW<lamW := by rw [lambda_eps_omega]; exact lt_add_one _

private def zeroCode : Code := .hole 0
private def oneCode : Code := .theta 1 0 zeroCode
private def omegaCode : Code := .theta 1 0 oneCode
private def bigOneCode : Code := .theta 1 1 zeroCode
private def epsilonCode : Code := .theta 1 0 (.sum bigOneCode omegaCode)
private def lambdaCode : Code := .sum (.theta eW 0 zeroCode) oneCode

private theorem one_code : val oneCode=1 := by
  change thetaLim (baseΩ 1) 0 0=1
  rw [thetaLim_zero (baseLadder (.inl rfl)),baseΩ_zero]

private theorem omega_code : val omegaCode=ω := by
  change thetaLim (baseΩ 1) 0 (val oneCode)=ω
  rw [one_code,baseΩ_one,low_theta_eq_opow stdLadder 0 1 (stdLadder.one_lt 0)]
  have hl : log (ω : O) (stdΩ 0)=0 := by
    change log (ω : O) 1=0
    exact log_one_right _
  rw [hl]
  have nt : ¬ EpsTail (ω ^ (0:O)) 1 := by
    rintro ⟨d,k,de,dl,ds⟩
    have hb : d≤(1:O) := ds.symm ▸ le_self_add
    exact (one_lt_of_eps de).not_ge hb
  rw [expoT_of_not_tail nt,zero_add,opow_one]

private theorem big_code : val bigOneCode=stdΩ 1 := by
  change thetaLim (baseΩ 1) 1 0=stdΩ 1
  rw [baseΩ_one,thetaLim_zero stdLadder]

/-- Explicit source/target trees show the λ branch increasing ordinals while
the resolved syntactic size falls from ten to two. -/
theorem resolved_lambda_example :
    Valid epsilonCode ∧ Valid lambdaCode ∧ peak epsilonCode=0 ∧ peak lambdaCode=0 ∧
    val epsilonCode=eW ∧ val lambdaCode=lamW ∧
    termLength epsilonCode=10 ∧ termLength lambdaCode=2 := by
  have ep : IsE1 eW := .inr (omega0_opow_epsilon ω)
  let L := baseLadder (.inl (rfl : (1:O)=1))
  have ps : 0 < stdΩ 1 + ω := (stdLadder.pos 1).trans_le le_self_add
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change IsE1 (1:O) ∧ val (.sum bigOneCode omegaCode)<baseΩ 1 2 ∧
      (Valid bigOneCode ∧ Valid omegaCode)
    refine ⟨.inl rfl,?_,⟨⟨.inl rfl,L.pos 3,trivial⟩,.inl rfl,?_,.inl rfl,L.pos 2,trivial⟩⟩
    · simpa only [val,big_code,omega_code,baseΩ_one] using
        (lt_thetaLimSup_iff_TLim stdLadder).1 omega_arg_dom |>.2
    · rw [one_code]; exact L.one_lt 1
  · exact ⟨⟨ep,(baseLadder ep).pos 2,trivial⟩,.inl rfl,L.pos 2,trivial⟩
  · simp [epsilonCode,omegaCode,oneCode,bigOneCode,zeroCode,peak]
  · simp [lambdaCode,oneCode,zeroCode,peak]
  · change thetaLim (baseΩ 1) 0 (val bigOneCode+val omegaCode)=_
    rw [big_code,omega_code,baseΩ_one,theta_band ω le_rfl]
  · rw [lambda_eps_omega]
    change thetaLim (baseΩ eW) 0 0+val oneCode=eW+1
    rw [one_code,thetaLim_zero (baseLadder ep),baseΩ_zero]
  · change (if val (.sum bigOneCode omegaCode)=0 then 1 else termLength (.sum bigOneCode omegaCode)+4)=10
    have nn : val (.sum bigOneCode omegaCode)≠0 := by
      change val bigOneCode+val omegaCode≠0
      rw [big_code,omega_code]; exact ps.ne'
    rw [if_neg nn]
    change termLength bigOneCode + (if val oneCode=0 then 1 else termLength oneCode+4) +4=10
    rw [one_code,if_neg one_ne_zero]
    norm_num [bigOneCode,oneCode,zeroCode,termLength,val]
  · simp [lambdaCode,oneCode,zeroCode,termLength,val]

end
end LogicUnity.CrossRepo.Wilken2021W32IotaMeasure


#print axioms LogicUnity.CrossRepo.Wilken2021W32IotaMeasure.iota_code_transport
#print axioms LogicUnity.CrossRepo.Wilken2021W32IotaMeasure.iota_part_smaller
#print axioms LogicUnity.CrossRepo.Wilken2021W32IotaMeasure.lambda_eps_omega
#print axioms LogicUnity.CrossRepo.Wilken2021W32IotaMeasure.epsilon_depth_ordinal_increases
#print axioms LogicUnity.CrossRepo.Wilken2021W32IotaMeasure.resolved_lambda_example
