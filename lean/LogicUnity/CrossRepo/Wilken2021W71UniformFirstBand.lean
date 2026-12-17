import LogicUnity.CrossRepo.Wilken2021W68SecondVeblenBand
import LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation

namespace LogicUnity.CrossRepo.Wilken2021W71UniformFirstBand
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W22Witness (theta0_data theta0_argD)
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
open LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu (firstLocalNu_nat firstLocalNu_omega nuFinite_eq)
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu agrees_first_mu)
open LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth (kappaDepth_unfold body selectPlan)
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation (coreOps corePair CoreKappaScope CoreNuScope)
open LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture (D D_inside)
open LogicUnity.CrossRepo.Wilken2021W68SecondVeblenBand (D_eq_phi20 full_first_epsilon_band)

noncomputable section
private abbrev O := Ordinal.{0}
private abbrev L := stdLadder
abbrev F : O := veblen 2 0

private theorem F_lt_I : F < infOp 1 := by
  change veblen 2 0 < infOp 1
  rw [← D_eq_phi20]
  exact D_inside
private theorem F_lt_std : F< stdΩ 1 := by
  change veblen 2 0 < stdΩ 1
  rw [← D_eq_phi20]
  exact thetaLim_lt L LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture.bigArg_dom

private theorem omega1_T1 : TLim stdΩ 1 (stdΩ 1) := by
  rw [← thetaLim_zero L 1]
  exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))

private theorem omega1_T0 : TLim stdΩ 0 (stdΩ 1) := by
  rw [← thetaLim_zero L 1]
  exact .high (by decide) (L.pos 3) (.lowΩ (L.pos 0))

private theorem band_arg {i : O} (hi : i< F) : stdΩ 1+i< thetaLimSup stdΩ 1 :=
  dom_add L omega1_T1 (hi.trans F_lt_std)
    (L.principal 2 (L.lt_succ 1) ((hi.trans F_lt_std).trans (L.lt_succ 1)))

theorem epsilon_band_data {i : O} (hi : i< F) :
    IsTheta0 stdΩ (ε_ i) ∧ ε_ i< infOp 1 ∧ argD stdΩ (ε_ i)=stdΩ 1 ∧ argE stdΩ (ε_ i)=i := by
  have T := (TLim_zero_iff_lt_oneInf L (hi.trans F_lt_std)).2
    ((hi.trans F_lt_I).trans_eq infOp_one)
  have S := theta0_data L (band_arg hi) (.add omega1_T0 T)
  rw [full_first_epsilon_band i hi] at S
  have d := theta0_argD L (band_arg hi) (dvd_refl _) (hi.trans F_lt_std)
  rw [full_first_epsilon_band i hi] at d
  have e : argE stdΩ (ε_ i)=i := by
    rw [← full_first_epsilon_band i hi]
    unfold argE
    rw [arg0_thetaLim L (band_arg hi)]
    exact (lvl_split0 L (dvd_refl _) (hi.trans F_lt_std)).2
  exact ⟨S.1,S.2.trans_eq infOp_one.symm,d,e⟩

theorem mu_full_band {i : O} (hi : i< F) : muBase 1 (ε_ i)=ω := by
  have ⟨_,inside,d,_⟩ := epsilon_band_data hi
  have aI := inside.trans_eq infOp_one
  let M := baseLadder (.inr (omega0_opow_epsilon i))
  have ar : argD stdΩ (ε_ i)=stdΩ 1*(0+(1:ℕ)) := by simpa using d
  have it : iotaT stdΩ (baseΩ (ε_ i)) 0=0 := iotaT_eq L M aI (IT.zero M)
  rw [muBase,baseΩ_one,muOp_eq L (dvd_zero ω) ar,it,chi_of_lt (M.pos 0)]
  simp [opow_one]

theorem rho_lambda_full_band {i : O} (hi : i< F) :
    rhoOp (baseΩ (ε_ i)) (muBase 1 (ε_ i))=ε_ i ∧
    lambdaOp stdΩ (baseΩ (ε_ i)) (ε_ i)=ε_ i+zetaDeg stdΩ (ε_ i) := by
  have ⟨T,_,d,_⟩ := epsilon_band_data hi
  have nz : argD stdΩ (ε_ i)≠0 := by rw [d]; exact (L.pos 1).ne'
  have rho : rhoOp (baseΩ (ε_ i)) ω=ε_ i := by
    have lg : logend (ω:O)=0+↑(1:ℕ) := by simpa [opow_one] using mu_log_pow 1
    have pos := (baseLadder (.inr (omega0_opow_epsilon i))).pos 0
    rw [rhoOp_eq (dvd_zero ω) lg,chi_of_lt pos]
    simp [baseΩ_zero]
  refine ⟨by rwa [mu_full_band hi],?_⟩
  rw [(lemma_3_14a L (baseLadder (.inr (omega0_opow_epsilon i))) (baseΩ_zero _) T nz).2]
  have e : muOp stdΩ (baseΩ (ε_ i)) (ε_ i)=ω := by simpa only [muBase,baseΩ_one] using mu_full_band hi
  rw [e,rho]

private theorem eps_index {x : O} (e : IsEps x) : ∃ i, x=ε_ i := by
  have m : x∈Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    rw [Order.lt_one_iff.mp hb,veblen_zero_apply]
    exact e
  obtain ⟨i,h⟩ := m
  exact ⟨i,h.symm⟩

theorem ts_base_full_band {i : O} (hi : i< F) : tsBase 1 (ε_ i)=[ε_ i] := by
  let a := ε_ i
  have h1 : IsE1 (1:O) := .inl rfl
  have a1 : (1:O)< a := one_lt_omega0.trans (omega0_lt_epsilon i)
  have ae : IsEps a := omega0_opow_epsilon i
  have ai : a< infOp 1 := (epsilon_band_data hi).2.1
  have A := evalTheta h1 (epsP₁₉ ae) a1.le ai
  have ix : tsIndex 1 a=0 := by
    unfold tsIndex
    rw [Nat.findGreatest_eq_iff]
    refine ⟨Nat.zero_le _,fun h => (h rfl).elim,fun j z _ hj => ?_⟩
    rcases hj with rfl | ⟨jl,hm⟩
    · exact (Nat.lt_irrefl _ z)
    · obtain ⟨ep,_⟩ := loc_pos_eps h1 A z jl
      obtain ⟨ν,en⟩ := eps_index ep
      have lt := loc_strictMono (baseLadder h1) A jl le_rfl
      rw [loc_locLen (baseLadder h1) A,en] at lt
      have nv : ν< i := (veblen_lt_veblen_iff_right).1 lt
      rw [en,mu_full_band (nv.trans hi)] at hm
      exact (omega0_lt_epsilon i).not_ge hm
  change tsBase 1 a=[a]
  rw [tsBase_mult h1 (epsMult₁₉ ae) a1 ai,tsMult.eq_def,ix]
  simp

private theorem ts_ext_core {a : O} (hi : a< infOp 1) : tsExt a=tsBase 1 a := by
  have s := upsilonSeg_eq_zero_iff.2 (hi.trans_eq upsilon_one.symm)
  simpa [segPrefix,upsilon_zero] using tsExt_eq_base s (Or.inl rfl)

abbrev ev := LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO

theorem eval_full_band_singleton {i : O} (hi : i< F) : ev [ε_ i]=ε_ i := by
  have e : tsExt (ε_ i)=[ε_ i] :=
    (ts_ext_core (epsilon_band_data hi).2.1).trans (ts_base_full_band hi)
  exact e ▸
    (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ (epsP₁₉ (omega0_opow_epsilon i))

theorem kappa_full_band {i : O} (hi : i< F) : kappaPrincipal (ε_ i)=ε_ i := by
  have hi' := (epsilon_band_data hi).2.1
  have lo : upsilon (0+(0:O))<ε_ i := by simp [upsilon_zero]
  have h : ε_ i≤ upsilon (0+(0:O)+1) := by simpa [upsilon_one] using hi'.le
  rw [kappa_equals_segment_eval (m := 0) (.inl rfl) (epsP₁₉ (omega0_opow_epsilon i)) lo h]
  exact eval_full_band_singleton hi

private theorem full_band_ts_omega {i : O} (hi : i< F) :
    tsExt (ε_ i*ω)=[ε_ i,ω] := by
  let a := ε_ i
  have h1 : IsE1 (1:O) := .inl rfl
  have ae : IsEps a := omega0_opow_epsilon i
  have a1 : (1:O)< a := one_lt_of_eps ae
  have ai : a< infOp 1 := (epsilon_band_data hi).2.1
  have mp : IsPrincipal (·*·) (infOp (1:O)) := (epsMult₁₉ (opow_infOp h1)).1
  have aw : a*ω< infOp 1 := mp ai ((omega0_lt_epsilon i).trans ai)
  have step := tsBase_mul_factor h1 (epsP₁₉ ae) a1 isPrincipal_add_one one_ne_zero
    (one_dvd (log ω a)) (by simpa [opow_one] using aw)
  have join : tsJoin 1 (ω:O) [a]=[a,ω] :=
    tsJoin_pos (r := []) rfl ⟨ae,a1,(mu_full_band hi).ge⟩
  rw [ts_ext_core aw,show tsBase 1 (a*ω)=tsJoin 1 ω (tsBase 1 a) from by simpa [opow_one] using step,
     ts_base_full_band hi,join]

theorem nu_full_band {i : O} (hi : i< F) (κ dp : O → O) (k0 : κ 0=0) (d0 : dp 0=0)
    {b : O} (hb : b≤ω) : fullNu [ε_ i] (ε_ i) κ dp b=ε_ i*(1+b) := by
  have w : (ω:O)≤ε_ i := (omega0_lt_epsilon i).le
  rw [agrees_first_mu _ _ (.inr (omega0_opow_epsilon i)) w _ _ hb]
  rcases hb.eq_or_lt with rfl|bω
  · rw [firstLocalNu_omega]
    have e : ω^(ε_ i+1)=ε_ i*ω := by rw [opow_add,omega0_opow_epsilon,opow_one]
    have p : IsAddPrincipal (ε_ i*ω) := ⟨e ▸ isPrincipal_add_omega0_opow _,(e ▸ opow_pos _ omega0_pos).ne'⟩
    have q := ((nu_fiber (r := [ε_ i]) (b := ω) p).1 (full_band_ts_omega hi)).2.symm
    simpa using q
  · obtain ⟨n,rfl⟩ := lt_omega0.1 bω
    rw [firstLocalNu_nat,nuFinite_eq w k0 d0]
    change ev [ε_ i]*((n+1:ℕ):O)=_
    rw [eval_full_band_singleton hi]
    have e : ((n+1:ℕ):O)=1+(n:O) := by rw [Nat.add_comm,Nat.cast_add,Nat.cast_one]
    rw [e]

theorem core_pair_zero (r : List O) : corePair r 0=(0,0) := by
  unfold corePair
  split
  · rw [kappaDepth_unfold,body]
    simp [selectPlan]
  · rfl

theorem actual_nu_whole_first_band {i : O} (hi : i< F) {b : O} (hb : b≤ω) :
    coreOps.nu [ε_ i] b=ε_ i*(1+b) := by
  let a := ε_ i
  have lc : (LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation.stackOf [a]).Legal := by
    have inside := (epsilon_band_data hi).2.1
    exact ⟨trivial,omega0_opow_epsilon i,one_lt_of_eps (omega0_opow_epsilon i),inside,inside.le,inside.le⟩
  have u : CoreNuScope [a] b := by
    refine ⟨by simp,lc,?_⟩
    change b≤ muBase 1 a
    rwa [mu_full_band hi]
  change coreOps.nu [a] b=_
  change (if CoreNuScope [a] b then fullNu [a] a (fun x => (corePair [a] x).1)
    (fun x => (corePair [a] x).2) b else 0)=_
  rw [if_pos u]
  exact nu_full_band hi _ _ (by rw [core_pair_zero]) (by rw [core_pair_zero]) hb

end
end LogicUnity.CrossRepo.Wilken2021W71UniformFirstBand

open LogicUnity.CrossRepo.Wilken2021W71UniformFirstBand
#print axioms epsilon_band_data
#print axioms mu_full_band
#print axioms rho_lambda_full_band
#print axioms ts_base_full_band
#print axioms eval_full_band_singleton
#print axioms kappa_full_band
#print axioms nu_full_band
#print axioms actual_nu_whole_first_band
