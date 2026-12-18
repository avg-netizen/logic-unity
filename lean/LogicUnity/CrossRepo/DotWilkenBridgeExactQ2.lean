import LogicUnity.CrossRepo.Wilken2021W22Witness
import LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails

namespace LogicUnity.CrossRepo.DotWilkenBridgeExactQ2
open Ordinal OriginalProblems.Patterns Wilken2021
open RnCanonicalValueLimit
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenHeight DotWilkenBridgeFirstVeblenBand DotWilkenBridgeFirstBandTails
open DotWilkenBridgeBlockFold (nonterminal_width_of_last_power zero_width)
open RnCarlsonRecurrence (exists_add_opow_last)
open DotWilkenBridgeBlockFold DotWilkenBridgeOmegaTerminal DotWilkenBridgeOmegaCopy
open RnQ2DirectUpper (unit src wing roof unit_pos unit_epsilon_fixed unit_exponential_fixed omega_lt_unit
  subsrc_proper_target_unique)
open NativeMuFirstLevel (eps_limit)
open HeightCoreThetaDichotomy (coreBound_isSuccLimit)

theorem native_phi_two_mu_ne_omega {R : Rows} (hR : presents (·≤2) false R) :
    muVal R unit≠ω := by
  intro M
  have aA := first_veblen_lt_answer
  have ep := unit_exponential_fixed
  have kap := kappa_fixed_below_first_veblen hR le_rfl ep
  have B := terminal_wall_omega_bounds hR aA ep M
  let j := lhVal unit - kappaVal R unit*(ω+1)
  have JE : omegaTail R unit j=lhVal unit := Ordinal.add_sub_cancel_of_le B.1
  have eq : kappaVal R unit*(ω+1)+j=lhVal unit := JE
  have jl : j<unit := by
    have J := B.2
    rw [←eq,show (ω:O)+2=(ω+1)+1 by rw [add_assoc]; norm_num,mul_add_one (kappaVal R unit) (ω+1)] at J
    exact kap ▸ (add_lt_add_iff_left _).1 J
  have lim := eps_limit ep unit_pos
  have W : (ω:O)^(j+1)∣unit := by
    rw [←ep]
    exact opow_dvd_opow_of_le (lim.add_one_lt jl).le
  have D (z : O) (zu : z<unit) :
      ∃ β, z<β ∧ β<unit ∧ (ω:O)^β=β ∧ muVal R β=ω ∧
        omegaTail R β j≤lhVal β := by
    obtain ⟨η,zη,ηu,Y⟩ := cofinal_opow_dvd unit_pos W z zu
    let β : O := ε_ η
    have bu : β<unit := ((veblen_right_strictMono 1) ηu).trans_eq unit_epsilon_fixed
    have ep' : (ω:O)^β=β := omega0_opow_epsilon _
    have Div := Y
    exact ⟨β,zη.trans_le (right_le_veblen 1 η),bu,ep',native_mu_eq_omega_below_phi_two hR bu ep',
      omega_tail_of_index_divisibility hR j η (zero_le.trans_lt zη) ηu Div⟩
  have bc : omegaTail R unit j+1<coreBound := JE.symm ▸
    coreBound_isSuccLimit.add_one_lt (lhVal_lt_coreBound aA)
  have row := omega_tail_succ_of_cofinal_copy hR aA ep M (kap.symm ▸ jl) JE.le D bc
  exact (lt_add_one _).not_ge ((kappaVal_spec hR aA).2.1.2 (JE ▸ row))

theorem native_phi_two_mu_ge_omega_sq {R : Rows} (hR : presents (·≤2) false R) :
    (ω:O)^(2:O)≤muVal R unit := by
  by_contra! hi
  have aA := first_veblen_lt_answer
  obtain ⟨z,zp,E⟩ := muVal_exists_opow hR aA unit_exponential_fixed
  have zl := Order.one_le_iff_pos.2 zp
  have zu : z<(1:O)+1 := (opow_lt_opow_iff_right one_lt_omega0).1 (by
    rw [←(show (2:O)=1+1 by norm_num)]
    exact E ▸ hi)
  exact native_phi_two_mu_ne_omega hR (by rw [E,(Order.lt_add_one_iff.1 zu).antisymm zl,opow_one])

theorem native_phi_two_mu_le_omega_sq {R : Rows} (hR : presents (·≤2) false R) :
    muVal R unit≤(ω:O)^(2:O) := by
  by_contra! big
  have aA := first_veblen_lt_answer
  have ep := unit_exponential_fixed
  have kap := kappa_fixed_below_first_veblen hR le_rfl ep
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let c := nuVal R unit ((ω:O)^(2:O))
  let b := c+kappaVal R unit
  let d := c+kappaVal R unit*2
  let L := lhVal unit
  have ⟨cb,bd,R1,R2⟩ := two_proper_targets_of_mu_ge_omega_sq hR aA ep big.le
  change c<b at cb
  change b<d at bd
  change R 2 c b at R1
  change R 2 c d at R2
  have M := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai big.le).1 R2
  rw [blockJBar,if_pos big] at M
  have dL : d<L := M.1.2.trans_le
    (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt big)).1.2
  let Z : Finset O := {c,b,d}
  have bound (x : O) (hx : x∈Z) : x<L := by
    rcases (by simpa [Z] using hx : x=c ∨ x=b ∨ x=d) with rfl|rfl|rfl
    · exact cb.trans (bd.trans dL)
    · exact bd.trans dL
    · exact dL
  obtain ⟨f,F,fb,_⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 bound
  have C : c∈Z := by simp [Z]
  have B : b∈Z := by simp [Z]
  have D : d∈Z := by simp [Z]
  have cs : f c<src :=
    (fb c C).trans_le (kap.symm ▸ (Ordinal.le_mul_left unit (opow_pos (2:O) omega0_pos)))
  have bc' := F.1 c C b B cb
  have bd' := F.1 b B d D bd
  exact bd'.ne (subsrc_proper_target_unique hR cs bc' (bc'.trans bd')
    (F.2.2 c C b B R1) (F.2.2 c C d D R2))

theorem native_phi_two_mu {R : Rows} (hR : presents (·≤2) false R) :
    muVal R unit=(ω:O)^(2:O) :=
  (native_phi_two_mu_le_omega_sq hR).antisymm (native_phi_two_mu_ge_omega_sq hR)

theorem native_phi_two_nu_omega_sq {R : Rows} (hR : presents (·≤2) false R) :
    nuVal R unit ((ω:O)^(2:O))=unit*(ω:O)^(2:O) := by
  let m : O := (ω:O)^(2:O)
  let k := kappaVal R unit
  have aA := first_veblen_lt_answer
  have ep := unit_exponential_fixed
  have kap := kappa_fixed_below_first_veblen hR le_rfl ep
  have mu : muVal R unit=m := native_phi_two_mu hR
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have mlim : Order.IsSuccLimit m := RnCarlsonRecurrence.isSuccLimit_omega0_opow (by norm_num)
  have low : ∀ x≤m, k*x≤nuVal R unit x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro xm
      by_contra! bad
      have xm' : x≤muVal R unit := mu.symm ▸ xm
      obtain ⟨y,Y⟩ := (nuVal_mem_nuSet hR a1 aA ai xm').2.1
      have yx := (mul_lt_mul_iff_right₀ kp).1 (Y.symm.trans_lt bad)
      have L := ih y yx (yx.le.trans xm)
      have S := (nuVal_lt_nuVal_iff hR a1 aA ai (yx.le.trans xm') xm').2 yx
      exact (L.trans_lt S).ne Y.symm
  have widths (x : O) (xm : x<m) : nuWidth R unit x≤k*(2:O) := by
    have xm' : x<muVal R unit := mu.symm ▸ xm
    rcases eq_zero_or_pos x with rfl|xp
    · rw [zero_width hR aA ep xm']
      exact (mul_one k).symm.le.trans (mul_le_mul_right (by norm_num : (1:O)≤2) k)
    · obtain ⟨σ,η,E,P⟩ := exists_add_opow_last x xp
      have η2 : η<(2:O) := (opow_lt_opow_iff_right one_lt_omega0).1 (P.trans_lt xm)
      have u2 : (2:O)<unit := (Ordinal.natCast_lt_omega0 2).trans omega_lt_unit
      rw [nonterminal_width_of_last_power hR aA ep (η2.trans u2) xm' E]
      exact mul_le_mul_right (Order.add_one_le_of_lt η2) k
  have up : ∀ j≤m, nuVal R unit j≤k+(k*2)*j := by
    intro j
    induction j using Ordinal.limitRecOn with
    | zero => intro _; simp [k,nuVal_zero hR a1 aA ai]
    | add_one j ih =>
      intro jm
      have jt := (lt_add_one j).trans_le jm
      rw [←nuWidth_endpoint hR aA ep (mu.symm ▸ jt),mul_add_one,←add_assoc]
      exact add_le_add (ih jt.le) (widths j jt)
    | limit j jl ih =>
      intro jm
      rw [nuVal_isLimit_eq_iSup hR a1 aA ai jl (mu.symm ▸ jm)]
      exact Ordinal.iSup_le fun g=>(ih _ g.2 (g.2.le.trans jm)).trans
        ((add_le_add_iff_left _).2 (mul_le_mul_right g.2.le _))
  have absorb : (2:O)*m=m := by
    change (2:O)*ω^(2:O)=ω^(2:O)
    simp only [show (2:O)=1+1 by norm_num,opow_add_one,opow_one]
    rw [←mul_assoc,(show (1:O)+1=2 by norm_num),
      (show (2:O)*ω=ω from Ordinal.natCast_mul_omega0 (n:=2) (by decide))]
  have one_m : 1+m=m := (isPrincipal_add_omega0_opow (2:O)).add_eq_right
    ((opow_one (ω:O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 (by norm_num : (1:O)<2))
      |>.trans' one_lt_omega0)
  have ub : nuVal R unit m≤k*m := (up m le_rfl).trans_eq (by
    rw [mul_assoc,absorb]
    calc k + k*m = k*1+k*m := by simp
      _ = _ := by rw [←mul_add,one_m])
  exact (ub.antisymm (low m le_rfl)).trans (congrArg (· * m) kap)

theorem exact_q2_native_atoms {R : Rows} (hR : presents (·≤2) false R) :
    R 2 src wing ∧ R 2 src roof := by
  have ⟨_,_,R1,R2⟩ := two_proper_targets_of_mu_ge_omega_sq hR first_veblen_lt_answer
    unit_exponential_fixed (native_phi_two_mu_ge_omega_sq hR)
  have kap := kappa_fixed_below_first_veblen hR le_rfl unit_exponential_fixed
  rw [native_phi_two_nu_omega_sq hR,kap] at R1 R2
  exact ⟨R1,by simpa only [roof,wing,src,Ordinal.mul_two,add_assoc] using R2⟩

theorem exact_q2_value {R : Rows} (hR : presents (·≤2) false R) :
    RnSigmaRefutation.q2Value=roof :=
  (RnQ2DirectUpper.exact_q2_iff_two_atoms hR).2 (exact_q2_native_atoms hR)

theorem native_phi_two_wall {R : Rows} (hR : presents (·≤2) false R) :
    lhVal unit=roof := by
  let a := RnSharpWilkenLandmarks.q2Canon
  have ax := valueIndex_lt_answer a
  have AV : lhVal (valueIndex a)=roof := (lhVal_valueIndex a).trans (exact_q2_value hR)
  have lo := RnSharpWilkenLandmarks.veblen_two_zero_le_valueIndex_q2
  have M := native_phi_two_mu hR
  have kap := kappa_fixed_below_first_veblen hR le_rfl unit_exponential_fixed
  have I := (rowTwo_nuVal_iff_mem_blockJ_dvd hR (admissible_epsilon unit_exponential_fixed).1
    first_veblen_lt_answer (admissible_epsilon unit_exponential_fixed).2
    M.ge).1 (show R 2 (nuVal R unit (ω^(2:O))) roof by
      rw [native_phi_two_nu_omega_sq hR]
      exact (exact_q2_native_atoms hR).2)
  have L := (nuVal_le_lh2_le_lhVal hR (admissible_epsilon unit_exponential_fixed).1
    first_veblen_lt_answer (admissible_epsilon unit_exponential_fixed).2 M.ge).2.1
  have roofL : roof≤lhVal unit := I.1.2.trans L
  have eq : unit=valueIndex a := by
    apply le_antisymm lo
    by_contra! lt
    exact roofL.not_gt ((lhVal_strictMono lt ax).trans_eq AV)
  exact eq ▸ AV

theorem wilken_phi_two_mu : muBase 1 unit=(ω:O)^(2:O) := by
  let D : O := stdΩ 1*(2:O)
  let L := stdLadder
  have Lpos := L.pos 1
  have cg : (2:O)<Γ₀ := (Ordinal.natCast_lt_omega0 2).trans HeightThetaGammaZero.omega0_lt_gamma0_local
  have dsmall : D<stdΩ 1*stdΩ 1 :=
    (Ordinal.isNormal_mul_right Lpos).strictMono (cg.trans HeightThetaGammaZero.gamma0_lt_stdΩ_one)
  have sq : bigTheta stdΩ 2 2 1=stdΩ 1*stdΩ 1 := by
    rw [bigTheta_top (Ω:=stdΩ) (n:=2) (k:=2) (j:=1) (by omega)]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    rw [theta_zero (by omega) L,HeightThetaGammaZero.theta_std_two_one_Omega1]
  have d2 : D<thetaSup stdΩ 2 1 :=
    dsmall.trans (sq ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 2)
  have dom : D<thetaLimSup stdΩ 1 :=
    d2.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have eval : thetaLim stdΩ 0 D=unit := by
    rw [thetaLim_eq L (by decide) d2,←add_zero D]
    change theta stdΩ 2 0 (stdΩ 1*2+0)=_
    rw [HeightThetaGammaZero.theta_std_two_zero_veblen _ cg _ Lpos,
      HeightThetaGammaZero.veblenShift_zero]
    rfl
  have arg : argD stdΩ unit = stdΩ 1*(0+(2:ℕ)) := by
    rw [←eval]
    have T := Wilken2021W22Witness.theta0_argD L (s:=0) (d:=D)
      (by simpa only [add_zero] using dom) (dvd_mul_right _ _) Lpos
    simpa [D] using T
  have cut : unit<oneInf stdΩ :=
    first_veblen_lt_gamma.trans (HeightThetaGammaZero.bigTheta_std_two_two_zero_eq_gamma0 ▸
      HeightThetaGammaZero.bigTheta_std_two_two_zero_lt_oneInf)
  let M := baseLadder (.inr unit_exponential_fixed)
  have I : iotaT stdΩ (baseΩ unit) 0=0 := iotaT_eq L M cut (IT.zero M)
  rw [muBase,baseΩ_one,muOp_eq L (dvd_zero ω) arg,I,chi_of_lt (M.pos 0)]
  simp

theorem pure_mu_bridge_phi_two {R : Rows} (hR : presents (·≤2) false R) :
    muVal R unit=muBase 1 unit :=
  (native_phi_two_mu hR).trans wilken_phi_two_mu.symm

#print axioms native_phi_two_wall
#print axioms wilken_phi_two_mu
#print axioms pure_mu_bridge_phi_two
#print axioms native_phi_two_nu_omega_sq
#print axioms exact_q2_native_atoms
#print axioms exact_q2_value
#print axioms native_phi_two_mu
end LogicUnity.CrossRepo.DotWilkenBridgeExactQ2
