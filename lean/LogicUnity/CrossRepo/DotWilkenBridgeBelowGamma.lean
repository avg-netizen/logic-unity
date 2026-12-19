import LogicUnity.CrossRepo.DotWilkenBridgeVeblenAnchors
import LogicUnity.CrossRepo.DotWilkenBridgeVeblenCofinality
import LogicUnity.CrossRepo.Wilken2021W22Witness

namespace LogicUnity.CrossRepo.DotWilkenBridgeBelowGamma
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCanonicalValueLimit DotWilkenHeight
open HeightThetaGammaZero (gamma0_lt_stdΩ_one theta_std_two_one_Omega1
  theta_std_two_zero_veblen veblenShift_zero veblen_lt_gamma0_of_lt
  isSuccLimit_gamma0_local bigTheta_std_two_two_zero_eq_gamma0
  bigTheta_std_two_two_zero_lt_oneInf lt_veblen_zero_of_lt_gamma0 omega0_lt_gamma0_local)
open DotWilkenBridgeExactP3 DotWilkenBridgeVeblenLower DotWilkenBridgeVeblenCofinality
open DotWilkenBridgeFiniteVeblenUpper (forkBase)
open DotWilkenBridgeLimitVeblenUpper (limitForkBase)
open HeightThetaGammaZero (isVeblenFixAddNat veblenShift le_veblenShift gamma0_lt_stdΩ_one)
open RnGammaZero (gamma0_lt_canonicalAnswer)
open DotAnswerCoreWall (A)
open Wilken2021W22Witness (theta0_argD)

theorem wilken_mu_at_shifted_veblen {γ t : O} (gp : 0<γ) (gΓ : γ<Γ₀)
    (eg : veblen γ (veblenShift γ t)<Γ₀) :
    muBase 1 (veblen γ (veblenShift γ t))=(ω:O)^γ := by
  let e := veblen γ (veblenShift γ t)
  let D := stdΩ 1*γ
  let L := stdLadder
  have Lpos := L.pos 1
  have sq : bigTheta stdΩ 2 2 1=stdΩ 1*stdΩ 1 := by
    rw [bigTheta_top (Ω:=stdΩ) (n:=2) (k:=2) (j:=1) (by omega)]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    rw [theta_zero (by omega) L,theta_std_two_one_Omega1]
  have tb : t<stdΩ 1 := ((le_veblenShift γ t).trans
    (right_le_veblen γ (veblenShift γ t))).trans_lt (eg.trans gamma0_lt_stdΩ_one)
  have Dsmall : D+t<stdΩ 1*stdΩ 1 := by
    exact ((add_lt_add_iff_left D).2 tb).trans_le (by
      rw [←mul_add_one]
      exact mul_le_mul_right (Order.add_one_le_of_lt (gΓ.trans gamma0_lt_stdΩ_one)) _)
  have d2 : D+t<thetaSup stdΩ 2 1 :=
    Dsmall.trans (sq ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 2)
  have dom : D+t<thetaLimSup stdΩ 1 :=
    d2.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have eval : thetaLim stdΩ 0 (D+t)=e := by
    rw [thetaLim_eq L (by decide) d2]
    exact theta_std_two_zero_veblen _ gΓ _ tb
  have arg : argD stdΩ e = stdΩ 1*γ := by
    rw [←eval]
    exact theta0_argD L dom (dvd_mul_right _ _) tb
  have ep : IsEps e := (veblen_zero_apply _).symm.trans
    (veblen_veblen_of_lt gp (veblenShift γ t))
  have cut : e<oneInf stdΩ := eg.trans
      (bigTheta_std_two_two_zero_eq_gamma0 ▸ bigTheta_std_two_two_zero_lt_oneInf)
  let M := baseLadder (.inr ep)
  have low : limPart γ < e :=
    (Ordinal.mul_div_le γ ω).trans_lt ((lt_veblen_zero_of_lt_gamma0 gΓ).trans_le
      (veblen_le_veblen_iff_right.2 zero_le))
  have low' : limPart γ<baseΩ e 0 := by simpa only [baseΩ_zero] using low
  have A : iotaT stdΩ (baseΩ e) (limPart γ)=limPart γ :=
    iotaT_eq L M cut (IT.par low')
  have C := chi_of_lt low'
  unfold muBase
  rw [baseΩ_one]
  unfold muOp
  rw [arg,Ordinal.mul_div_cancel _ Lpos.ne']
  change (ω:O)^(iotaT stdΩ (baseΩ e) (limPart γ)+
    ↑(chi (baseΩ e) (iotaT stdΩ (baseΩ e) (limPart γ)))+γ%ω)=(ω:O)^γ
  rw [A,C,Nat.cast_zero,add_zero,limPart_add_mod]

theorem exists_veblenShift_of_not_fixed {γ t : O} (h : veblen γ t≠t) :
    ∃ s,veblenShift γ s=t := by
  by_cases H : isVeblenFixAddNat γ t
  · obtain ⟨ξ,hξ,k,hk⟩ := H
    cases k with
    | zero =>
      simp only [Nat.cast_zero,add_zero] at hk
      exact (h (hk ▸ hξ)).elim
    | succ k =>
      refine ⟨ξ+(k:O),?_⟩
      have Y : isVeblenFixAddNat γ (ξ+(k:O)) := ⟨ξ,hξ,k,rfl⟩
      rw [veblenShift,if_pos Y,hk,Nat.cast_succ,add_assoc]
  · exact ⟨t,by rw [veblenShift,if_neg H]⟩

theorem last_veblen_level_of_eps_below_gamma {α : O} (ag : α<Γ₀) (ep : IsEps α) :
    ∃ γ<Γ₀, 0<γ ∧ ∃ t, veblen γ (veblenShift γ t)=α ∧
      α ∉ Set.range (veblen (γ+1)) := by
  have r1 : α∈Set.range (veblen (1:O)) :=
    (mem_range_veblen one_ne_zero).2 (by
      intro j hj
      rw [show j=0 from Order.lt_one_iff.1 hj,veblen_zero_apply,ep])
  have no : α∉Set.range (veblen α) := by
    rintro ⟨t,ht⟩
    exact ((lt_veblen_zero_of_lt_gamma0 ag).trans_le (veblen_le_veblen_iff_right.2
      (zero_le : 0≤t))).ne ht.symm
  have step : ∀ δ≤α, α∉Set.range (veblen δ) →
      ∃ γ<δ, 0<γ ∧ α∈Set.range (veblen γ) ∧ α∉Set.range (veblen (γ+1)) := by
    intro δ
    induction δ using Ordinal.limitRecOn with
    | zero =>
      intro _ hn
      exact (hn ⟨α,by rw [veblen_zero_apply,ep]⟩).elim
    | add_one n IH =>
      intro na hn
      by_cases H : α∈Set.range (veblen n)
      · have p : 0<n := by
          by_contra! B
          have N : n=0 := nonpos_iff_eq_zero.1 B
          exact hn (by simpa [N] using r1)
        exact ⟨n,lt_add_one n,p,H,hn⟩
      · obtain ⟨γ,hγ,p,r,hs⟩ := IH ((lt_add_one n).le.trans na) H
        exact ⟨γ,hγ.trans (lt_add_one n),p,r,hs⟩
    | limit δ L IH =>
      intro da hn
      by_contra! h
      apply hn
      apply (mem_range_veblen L.ne_bot).2
      intro j jd
      have jd' := L.add_one_lt jd
      have V : α∈Set.range (veblen (j+1)) := by
        by_contra H
        obtain ⟨γ,hγ,p,r,hs⟩ := IH _ jd' (jd'.le.trans da) H
        exact hs (h γ (hγ.trans jd') p r)
      exact (mem_range_veblen (zero_le.trans_lt (lt_add_one j)).ne').1 V j (lt_add_one j)
  obtain ⟨γ,gα,gp,⟨t,gt⟩,H⟩ := step α le_rfl no
  have non : veblen γ t≠t := by
    intro fix
    apply H
    apply (mem_range_veblen (zero_le.trans_lt (lt_add_one γ)).ne').2
    intro j hj
    rcases (Order.lt_add_one_iff.1 hj).lt_or_eq with jl|rfl
    · rw [←gt,veblen_veblen_of_lt jl]
    · have ht : t=α := fix.symm.trans gt
      simpa only [←ht] using fix
  obtain ⟨s,hs⟩ := exists_veblenShift_of_not_fixed non
  exact ⟨γ,gα.trans ag,gp,s,by rw [hs,gt],H⟩

/-- There is no first disagreement below Γ₀ in which the native μ
is too small. This covers every epsilon below Γ₀, not just named anchors. -/
theorem wilken_mu_le_native_below_gamma {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (ag : α<Γ₀) (ep : IsEps α) :
    muBase 1 α≤muVal R α := by
  obtain ⟨γ,gΓ,gp,t,eq,_⟩ := last_veblen_level_of_eps_below_gamma ag ep
  rw [←eq]
  exact (wilken_mu_at_shifted_veblen gp gΓ (eq.trans_lt ag)).trans_le
    (native_mu_ge_veblen_below_A hR γ gp (veblenShift γ t)
      (eq.trans_lt (ag.trans gamma0_lt_canonicalAnswer)))

set_option pp.fullNames true in
#print axioms wilken_mu_at_shifted_veblen
set_option pp.fullNames true in
#print axioms last_veblen_level_of_eps_below_gamma
set_option pp.fullNames true in
#print axioms wilken_mu_le_native_below_gamma
end LogicUnity.CrossRepo.DotWilkenBridgeBelowGamma
