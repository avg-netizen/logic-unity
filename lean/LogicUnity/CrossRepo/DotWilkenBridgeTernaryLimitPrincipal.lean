import LogicUnity.CrossRepo.DotWilkenBridgeTernaryPrincipalNu
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimit

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimitPrincipal
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O)
open DotWilkenBridgeTernaryLimit
open Wilken2021W22Witness
open Wilken2021W26PrincipalComponents hiding O
open Wilken2021W37FullLocalNu hiding O
open Wilken2021W54TrackingEvaluation
open DotWilkenHeight
open DotWilkenBridgeHighStarts
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnTernaryVeblen (phiOmega00 omega0_opow_phiOmega00)
open HeightThetaSvo (omega0_lt_Ω₁ theta_std_two_one_mul_add bigTheta_std_two_three_one)
open HeightStopsTernaryVeblen (theta_std_two_zero_opow_two_mul_omega)

private theorem argTheta : thetaLim stdΩ 0 d=τ ∧ d<thetaLimSup stdΩ 1 := by
  let L := stdLadder
  have T1 : d=Ω^((2:O))*ω := by
    change Ω*(Ω*ω)=Ω^((2:O))*ω
    rw [show (2:O)=1+1 by norm_num,opow_add,opow_one,←mul_assoc]
  have hlt : d<Ω^Ω := by
    rw [T1]
    have h : (2:O)+1<Ω := (natCast_lt_omega0 3).trans omega0_lt_Ω₁
    have u : Ω^(2:O)*ω<Ω^((2:O)+1) := by
      rw [opow_add_one]
      exact (Ordinal.isNormal_mul_right (opow_pos _ (L.pos 1))).strictMono omega0_lt_Ω₁
    exact u.trans ((opow_lt_opow_iff_right (L.one_lt 0)).2 h)
  have A2 : d<thetaSup stdΩ 2 1 :=
    hlt.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 3)
  have dD : d<thetaLimSup stdΩ 1 := A2.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have eval : thetaLim stdΩ 0 d=τ := by
    rw [thetaLim_eq L (by decide) A2,T1]
    exact theta_std_two_zero_opow_two_mul_omega
  exact ⟨eval,dD⟩

private theorem argClosed : UpperClosed stdΩ 0 d := by
  let L := stdLadder
  have T1 : d=Ω^((2:O))*ω := by
    change Ω*(Ω*ω)=Ω^((2:O))*ω
    rw [show (2:O)=1+1 by norm_num,opow_add,opow_one,←mul_assoc]
  have e0 : thetaLim stdΩ 1 (Ω+1)=d := by
    have A : Ω+1<dom stdΩ 2 1 := by
      rw [dom,if_neg (by decide : ¬ 1+1<(2:ℕ))]
      exact L.add_one_lt (L.lt_succ 1)
    rw [thetaLim_eq_of_lt_dom L (by decide : (1:ℕ)<2) A]
    have U := theta_std_two_one_mul_add (L.one_lt 0) (L.one_lt 0)
    rw [T1]; simpa only [mul_one,opow_one,one_add_one_eq_two] using U
  rw [←e0]
  exact .theta (by decide)
    ((L.add_one_lt (L.lt_succ 1)).trans (Omega_lt_thetaLimSup L 1))
    (.sum (UpperClosed.omega L (m:=0) (k:=1) (by decide)) (.small le_rfl))

private theorem e : IsEps τ := omega0_opow_phiOmega00
private theorem τ1 : (1:O)<τ := one_lt_of_eps e
private theorem τp : (0:O)<τ := zero_lt_one.trans τ1

theorem limit_ts_base : tsBase 1 τ=[τ] := by
  obtain ⟨V,dd⟩ := argTheta
  have T := argClosed.tlimZero stdLadder
  have H := (theta0_data stdLadder dd T).1
  rw [V] at H
  have gt : stdΩ 0<τ := τ1
  have len : locLen stdΩ τ=1 := by
    apply locLen_one_of_next stdLadder H gt
    apply locNext_max stdLadder H gt H.self_mem gt
    intro b hb bl
    rw [←V] at hb
    rcases theta_closed_cases stdLadder argClosed dd hb.1 hb.2.1 hb.2.2.2 with f|f
    · rw [f,V]
    · exact (bl.not_ge f).elim
  rw [tsBase_mult (.inl rfl) (epsMult₁₉ e) τ1]
  · exact tsMult_of_locLen_one (by rwa [baseΩ_one])
  · rw [infOp_one]; exact V ▸ (theta0_data stdLadder dd T).2

private theorem τI : τ < infOp 1 := by
  rw [infOp_one]
  exact argTheta.1 ▸ (theta0_data stdLadder argTheta.2 (argClosed.tlimZero stdLadder)).2

private theorem pow_lt_next : τ^ω < HeightStopsTerminalCaps.nextEps τ := by
  have N := NativeMuFirstLevel.nextEps_spec τ
  have ne := N.2.1
  have W : (ω:O)<HeightStopsTerminalCaps.nextEps τ :=
    ((opow_one (ω:O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2
      (one_lt_of_eps ne))).trans_eq ne
  rw [←show (ω:O)^(τ*ω)=τ^ω by rw [opow_mul,e]]
  exact ((opow_lt_opow_iff_right one_lt_omega0).2 ((epsMult₁₉ ne).1 N.1 W)).trans_eq ne

private theorem limit_mul_pow : τ*τ^ω=τ^ω := by
  rw [←show τ^((1:O)+ω)=τ*τ^ω by rw [opow_add,opow_one],one_add_omega0]

theorem limit_terminal_tracking : tsBase 1 (τ^ω)=[τ,τ^ω] := by
  let b : O := τ^ω
  have B : b≤muBase 1 τ := ternary_limit_wilken_mu.ge
  have bI : b < infOp 1 := by
    have U := (evalMuBounds (.inl rfl : IsE1 (1:O)) e τ1 τI).2
    exact (B.trans_lt U).trans_eq (infOp_eq_of_mem_Ico (.inl rfl) (.inr e) τ1.le τI)
  have L : τ<b := by
    conv_lhs => rw [←opow_one τ]
    exact (opow_lt_opow_iff_right τ1).2 one_lt_omega0
  have Q : b=(ω:O)^(ω^(τ+1)) := by
    rw [opow_add_one,e,opow_mul,e]
  have pb : IsAddPrincipal b := ⟨Q.symm ▸ isPrincipal_add_omega0_opow _,Q.symm ▸ opow_ne_zero _ omega0_pos.ne'⟩
  have mb : IsMultPrincipal b :=
    ⟨Q.symm ▸ isPrincipal_mul_omega0_opow_opow _,τ1.trans L⟩
  obtain ⟨v,vne,S,_⟩ := tsBase_prefix_of_mu (.inl rfl : IsE1 (1:O)) e τ1 b L pb mb bI B
  rw [limit_ts_base] at S
  obtain ⟨r,z,Z,pr,prop⟩ := (lemma_3_21_full (.inl rfl : IsE1 (1:O)) pb
    (τ1.trans L).le bI).2.2.2.1
  have last := ((lemma_3_21_full (.inl rfl : IsE1 (1:O)) pb (τ1.trans L).le bI).2.1 mb).1
  rw [Z] at last
  simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq] at last
  subst z
  have R : r=[τ] := by
    cases r with
    | nil => simp at Z; have := congrArg List.head? (Z.symm.trans S); simp at this; exact (L.ne this.symm).elim
    | cons x r =>
      have E := congrArg List.head? (Z.symm.trans S)
      simp only [List.cons_append,List.head?_cons,Option.some.injEq] at E
      subst x
      cases r with
      | nil => rfl
      | cons y r =>
        have xy := (List.pairwise_cons.1 pr).1 y (by simp)
        have J := prop y (by simp)
        exact ((HeightStopsTerminalCaps.nextEps_le_of_lt_eps xy J.1).trans_lt J.2.2).not_ge pow_lt_next.le |>.elim
  rw [Z,R]
  rfl

theorem limit_arith_terminal_nu : coreOps.nu [τ] (τ^ω)=τ^ω := by
  let b : O := τ^ω
  have B : b≤muBase 1 τ := ternary_limit_wilken_mu.ge
  have H : b < infOp 1 := by
    have U := (evalMuBounds (.inl rfl : IsE1 (1:O)) e τ1 τI).2
    exact (B.trans_lt U).trans_eq (infOp_eq_of_mem_Ico (.inl rfl) (.inr e) τ1.le τI)
  have Q : b=(ω:O)^(τ*ω) := by rw [opow_mul,e]
  have p : IsAddPrincipal b := ⟨Q.symm ▸ isPrincipal_add_omega0_opow _,
    Q.symm ▸ opow_ne_zero _ omega0_pos.ne'⟩
  have b1 : 1<b := one_lt_opow.2 ⟨τ1,omega0_pos.ne'⟩
  have E : tsExt b=tsBase 1 b := by
    have z := upsilonSeg_eq_zero_iff.2 (H.trans_eq upsilon_one.symm)
    simpa [segPrefix,upsilon_zero] using tsExt_eq_base z (Or.inl rfl)
  have C := (nu_fiber (r:=[τ]) (b:=b) p).1 (E.trans limit_terminal_tracking)
  have legal : (stackOf [τ]).Legal := ⟨trivial,e,τ1,τI,τI.le,τI.le⟩
  have S : CoreNuScope [τ] b := ⟨by simp,legal,B⟩
  change (if CoreNuScope [τ] b then fullNu [τ] τ (fun x => (corePair [τ] x).1)
    (fun x => (corePair [τ] x).2) b else 0)=b
  rw [if_pos S,fullNu_principal _ _ _ _ p b1]
  exact C.2.symm

theorem limit_terminal_nu_agrees_when_admitted {R : Rows}
    (hR : presents (·≤2) false R) (H : τ^ω≤muVal R τ) :
    nuVal R τ (τ^ω)=coreOps.nu [τ] (τ^ω) := by
  have aA := RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
    RnTernaryVeblen.phiOmega00_le_valueIndex_chain2 e
  have Q : (ω:O)^(τ*ω)=τ^ω := by rw [opow_mul,e]
  have N := nuVal_power_exact_through_first_cycles hR aA e le_rfl
    (mul_pos τp omega0_pos) (Q.trans_le H)
  rw [Q,K,limit_mul_pow] at N
  exact N.trans limit_arith_terminal_nu.symm

set_option pp.fullNames true in
#print axioms limit_ts_base
set_option pp.fullNames true in
#print axioms limit_terminal_tracking
set_option pp.fullNames true in
#print axioms limit_arith_terminal_nu
set_option pp.fullNames true in
#print axioms limit_terminal_nu_agrees_when_admitted
private theorem factor_le_prod {l : List O} (h : InMNF l) {x : O} (m : x∈l) :
    x≤l.prod := by
  induction l with
  | nil => simp at m
  | cons y l ih =>
    have R : InMNF l := ⟨(List.pairwise_cons.1 h.1).2,
      fun z hz=>h.2 z (List.mem_cons_of_mem _ hz)⟩
    rw [List.prod_cons]
    rcases List.mem_cons.1 m with rfl|M
    · exact Ordinal.le_mul_left _ (mnf_prod_principal R).2.bot_lt
    · have yp : 1≤y := (Order.one_le_iff_pos.2 (h.2 y (by simp)).2.2.bot_lt)
      have T : l.prod≤y*l.prod := by
        simpa only [one_mul] using mul_le_mul_left yp l.prod
      exact (ih R M).trans T

theorem limit_principal_tracking {b : O} (p : IsAddPrincipal b) (b1 : 1<b)
    (B : b≤τ^ω) : tsBase 1 (τ*b)=[τ,b] := by
  rcases B.lt_or_eq with L|h
  · let g := mnfFactors b
    have gp : g.prod=b := mnf_prod p
    have gn : g≠[] := by
      intro h
      rw [h,List.prod_nil] at gp
      exact b1.ne gp
    have G : ∀ y∈g, y≤τ := by
      intro y h
      by_contra! edge
      have P := (mnf_normal b).2 y h
      exact L.not_ge ((mult_ge_powOmega e P.1 edge).trans
        ((factor_le_prod (mnf_normal b) h).trans_eq gp))
    have C := case2_join_base (.inl rfl : IsE1 (1:O))
      (epsP₁₉ e) τ1 τI (c:=[]) limit_ts_base e τ1 τ1 τI
      g gn (mnf_normal b) G (by rw [gp,ternary_limit_wilken_mu]; exact L.le)
    simpa only [gp,limit_ts_base,List.cons_append,List.nil_append] using C
  · rw [h,limit_mul_pow]; exact limit_terminal_tracking

theorem limit_arith_principal_nu {b : O} (p : IsAddPrincipal b) (b1 : 1<b)
    (B : b≤τ^ω) : coreOps.nu [τ] b=τ*b := by
  have BW : b≤muBase 1 τ := B.trans_eq ternary_limit_wilken_mu.symm
  have U := (evalMuBounds (.inl rfl : IsE1 (1:O)) e τ1 τI).2
  have bi := (BW.trans_lt U).trans_eq (infOp_eq_of_mem_Ico (.inl rfl) (.inr e) τ1.le τI)
  have L : τ*b < infOp 1 := (epsMult₁₉ (opow_infOp (.inl rfl))).1 τI bi
  have Z := upsilonSeg_eq_zero_iff.2 (L.trans_eq upsilon_one.symm)
  have E : tsExt (τ*b)=tsBase 1 (τ*b) := by
    simpa [segPrefix,upsilon_zero] using tsExt_eq_base Z (Or.inl rfl)
  have C := (nu_fiber (r:=[τ]) (b:=b) (eval_mul_principal (epsP₁₉ e) p)).1
    (E.trans (limit_principal_tracking p b1 B))
  have legal : (stackOf [τ]).Legal := ⟨trivial,e,τ1,τI,τI.le,τI.le⟩
  have S : CoreNuScope [τ] b := ⟨by simp,legal,BW⟩
  change (if CoreNuScope [τ] b then fullNu [τ] τ (fun x => (corePair [τ] x).1)
    (fun x => (corePair [τ] x).2) b else 0)=τ*b
  rw [if_pos S,fullNu_principal _ _ _ _ p b1]
  exact C.2.symm

theorem limit_native_arith_principal_nu_common_domain {R : Rows}
    (hR : presents (·≤2) false R) {b : O} (p : IsAddPrincipal b) (b1 : 1<b)
    (W : b≤τ^ω) (N : b≤muVal R τ) :
    nuVal R τ b=τ*b ∧ coreOps.nu [τ] b=τ*b := by
  have aA := RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
    RnTernaryVeblen.phiOmega00_le_valueIndex_chain2 e
  have Q : (ω:O)^(τ*ω)=τ^ω := by rw [opow_mul,e]
  have q := opow_logend_of_principal p.1 p.2
  have bp : 0<logend b := (opow_lt_opow_iff_right one_lt_omega0).1 (by rwa [opow_zero,q])
  have E : logend b≤τ*ω := (opow_le_opow_iff_right one_lt_omega0).1
    (q.trans_le (W.trans_eq Q.symm))
  have T := nuVal_power_exact_through_first_cycles hR aA e E bp (q.trans_le N)
  rw [q,K] at T
  exact ⟨T,limit_arith_principal_nu p b1 W⟩

theorem ternary_limit_lambda_exact : lambdaOp stdΩ (baseΩ τ) τ=τ*(τ*ω) := by
  obtain ⟨V,dd⟩ := argTheta
  have H := (theta0_data stdLadder dd (argClosed.tlimZero stdLadder)).1
  rw [V] at H
  have D : Ω∣d := dvd_mul_right _ _
  have arg : argD stdΩ τ=d := by
    rw [←V]
    simpa only [add_zero] using theta0_argD stdLadder (s:=0) (d:=d)
      (by simpa only [add_zero] using dd) D (stdLadder.pos 1)
  have zarg : arg0 stdΩ τ%stdΩ 1=0 := by
    rw [←V,arg0_thetaLim stdLadder dd]
    exact (Ordinal.dvd_iff_mod_eq_zero).1 D
  have nz : argD stdΩ τ≠0 := by
    rw [arg]
    exact (mul_pos (stdLadder.pos 1) (mul_pos (stdLadder.pos 1) omega0_pos)).ne'
  have z : zetaDeg stdΩ τ=0 := zetaDeg_eq_zero_iff.2 (.inr (.inl zarg))
  rw [(lemma_3_14a stdLadder (baseLadder (.inr e)) (baseΩ_zero τ) H nz).2,z,add_zero]
  have M : muOp stdΩ (baseΩ τ) τ=τ^ω := by
    simpa only [muBase,baseΩ_one] using ternary_limit_wilken_mu
  rw [M]
  have E : logend (τ^ω)=τ*ω := by
    rw [←show (ω:O)^(τ*ω)=τ^ω by rw [opow_mul,e],mu_log_pow]
  have W : (ω:O)∣τ*ω := dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (principal_of_eps e)
      τp.ne' (omega0_le_of_opow_self e)) _
  have Y := rhoOp_eq (Ω:=baseΩ τ) (k:=0) W (by simpa only [Nat.cast_zero,add_zero] using E)
  simpa only [Nat.zero_sub,Nat.cast_zero,add_zero,baseΩ_zero] using Y

set_option pp.fullNames true in
#print axioms limit_principal_tracking
set_option pp.fullNames true in
#print axioms limit_native_arith_principal_nu_common_domain
set_option pp.fullNames true in
#print axioms ternary_limit_lambda_exact
end LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimitPrincipal
