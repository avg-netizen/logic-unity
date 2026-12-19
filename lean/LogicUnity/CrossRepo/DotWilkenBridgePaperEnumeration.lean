import LogicUnity.CrossRepo.DotWilkenBridgePaperWall
import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryArithMinimal

namespace LogicUnity.CrossRepo.DotWilkenBridgePaperEnumeration
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open Wilken2021W54TrackingEvaluation
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence
open HeightStopsTerminalCaps (nextEps nextEps_le_of_lt_eps)

/-- The semantic statement needed from the paper: the arithmetic map
enumerates just the divisible pure row-two minima of the component.
These are hypotheses, not axioms silently asserted in this file. -/
structure PaperNuEnumeration (R : Rows) (a : O) : Prop where
  image : ∀ b≤muBase 1 a, coreOps.nu [a] b∈NuSet R a
  strict : ∀ b c, b<c → c≤muBase 1 a → coreOps.nu [a] b<coreOps.nu [a] c
  onto : ∀ v∈NuSet R a, ∃ b≤muBase 1 a, coreOps.nu [a] b=v

theorem arith_enumeration_implies_mu_eq {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (e : IsEps a) (B : PaperNuEnumeration R a) :
    muVal R a=muBase 1 a := by
  obtain ⟨a1,ai⟩ := admissible_epsilon e
  let m := muBase 1 a
  let f : Set.Iio (m+1) → NuSet R a := fun x =>
    ⟨coreOps.nu [a] x.val,B.image _ (Order.lt_add_one_iff.1 x.2)⟩
  have S : StrictMono f := by
    intro x y h
    exact B.strict _ _ h (Order.lt_add_one_iff.1 y.2)
  have sur : Function.Surjective f := by
    intro v
    obtain ⟨b,H,E⟩ := B.onto _ v.2
    exact ⟨⟨b,H.trans_lt (lt_add_one _)⟩,Subtype.ext E⟩
  let F : Set.Iio (m+1) ≃o NuSet R a :=
    { Equiv.ofBijective f ⟨S.injective,sur⟩ with
      map_rel_iff' := by
        intro x y
        change f x≤f y ↔ x≤y
        exact S.le_iff_le }
  let g : Set.Iio (muVal R a+1) → NuSet R a := fun x =>
    ⟨nuVal R a x.val,nuVal_mem_nuSet hR a1 aA ai (Order.lt_add_one_iff.1 x.2)⟩
  have gS : StrictMono g := by
    intro x y h
    exact (nuVal_lt_nuVal_iff hR a1 aA ai (Order.lt_add_one_iff.1 x.2)
      (Order.lt_add_one_iff.1 y.2)).2 h
  have gsur : Function.Surjective g := by
    intro v
    obtain ⟨c,H,E⟩ := nuVal_surj hR a1 aA ai v.2
    exact ⟨⟨c,H.trans_lt (lt_add_one _)⟩,Subtype.ext E⟩
  let G : Set.Iio (muVal R a+1) ≃o NuSet R a :=
    { Equiv.ofBijective g ⟨gS.injective,gsur⟩ with
      map_rel_iff' := by
        intro x y
        change g x≤g y ↔ x≤y
        exact gS.le_iff_le }
  have W := G.ordinalType_congr.trans F.ordinalType_congr.symm
  rw [Ordinal.type_lt_Iio,Ordinal.type_lt_Iio] at W
  exact Order.add_one_inj.1 (Ordinal.lift_inj.1 W)

/-- The arithmetic cap stays before the next epsilon whenever its
μ does; the hypothesis is proved below the first Wilken tower anchor. -/
theorem lambda_lt_nextEps_of_mu_lt_nextEps {a : O} (e : IsEps a) (aI : a<oneInf stdΩ)
    (μ : muBase 1 a<nextEps a) : lambdaOp stdΩ (baseΩ a) a<nextEps a := by
  let L := stdLadder
  let M := baseLadder (.inr e)
  have a1 := one_lt_of_eps e
  have H := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ e) a1.le
    (show a < infOp 1 by rwa [infOp_one])
  rw [baseΩ_one] at H
  have D := Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) e a1
    (by simpa only [baseΩ_one] using H)
  rw [baseΩ_one] at D
  have N := NativeMuFirstLevel.nextEps_spec a
  have ep := N.2.1
  have h := (lemma_3_14a L M (baseΩ_zero a) H D).2
  have J := lemma_3_12 (Ω:=baseΩ a) (muBase 1 a)
  rw [baseΩ_zero] at J
  have E : logend (muBase 1 a)<nextEps a := by
    have K : (muBase 1 a)≠0 := (opow_pos _ omega0_pos).ne'
    exact ((right_le_opow _ one_lt_omega0).trans
      ((opow_logend K).trans_le (tEnd_le K))).trans_lt μ
  have U := (epsMult₁₉ ep).1 N.1 E
  have T := (zetaDeg_le_argE a).trans_lt (argE_lt_self L H)
  have Q := (principal_of_eps ep) (J.trans_lt U) (T.trans N.1)
  have hμ : muOp stdΩ (baseΩ a) a=muBase 1 a := by simp only [muBase,baseΩ_one]
  rw [hμ] at h
  exact h.trans_lt Q

theorem all_earlier_arith_caps_lt_epsilon_below_BHO {b a : O}
    (eb : IsEps b) (ea : IsEps a) (L : b<a)
    (H : a≤DotWilkenHeight.towerID 1) :
    muBase 1 b<a ∧ lambdaOp stdΩ (baseΩ b) b<a := by
  have G := L.trans_le H
  have ar := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one eb G
  have bi := G.trans (DotWilkenHeight.towerID_lt_W 1)
  have cap := lambda_lt_nextEps_of_mu_lt_nextEps eb bi ar
  have Th := nextEps_le_of_lt_eps L ea
  exact ⟨ar.trans_le Th,cap.trans_le Th⟩

set_option pp.fullNames true in
#print axioms arith_enumeration_implies_mu_eq
set_option pp.fullNames true in
#print axioms lambda_lt_nextEps_of_mu_lt_nextEps
set_option pp.fullNames true in
#print axioms all_earlier_arith_caps_lt_epsilon_below_BHO


theorem arith_enumeration_implies_nu_eq {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (e : IsEps a) (B : PaperNuEnumeration R a) :
    ∀ b≤muVal R a, nuVal R a b=coreOps.nu [a] b := by
  obtain ⟨a1,ai⟩ := admissible_epsilon e
  have E := arith_enumeration_implies_mu_eq hR aA e B
  intro b
  induction b using Ordinal.lt_wf.induction with
  | h b IH =>
    intro H
    have HB : b≤muBase 1 a := E ▸ H
    apply le_antisymm
    · by_contra! wrong
      obtain ⟨c,C,M⟩ := nuVal_surj hR a1 aA ai (B.image b HB)
      have T : c<b := (nuVal_lt_nuVal_iff hR a1 aA ai C H).1 (M.symm ▸ wrong)
      have ct : c≤muBase 1 a := E ▸ C
      have K := B.strict _ _ T HB
      rw [←IH c T C, M] at K
      exact (lt_irrefl _ K)
    · by_contra! wrong
      obtain ⟨c,C,M⟩ := B.onto _ (nuVal_mem_nuSet hR a1 aA ai H)
      have T : c<b := by
        by_contra! k
        rcases k.lt_or_eq with q|r
        · exact wrong.not_ge (M ▸ (B.strict b c q C).le)
        · exact wrong.ne (r ▸ M.symm)
      have ct : c≤muVal R a := T.le.trans H
      have K := (nuVal_lt_nuVal_iff hR a1 aA ai ct H).2 T
      rw [IH c T ct,M] at K
      exact (lt_irrefl _ K)

set_option pp.fullNames true in
#print axioms arith_enumeration_implies_nu_eq


theorem relative_lambda_below_nextEps_of_mu_lt_nextEps {t a : O}
    (te : IsE1 t) (ea : IsEps a) (lt : t<a) (ai : a < infOp t)
    (M : muBase t a<nextEps a) :
    lambdaOp (baseΩ t) (baseΩ a) a<nextEps a := by
  let L := baseLadder te
  let G := baseLadder (.inr ea)
  have H := evalTheta te (epsP₁₉ ea) lt.le ai
  have D := Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero te ea lt H
  have N := NativeMuFirstLevel.nextEps_spec a
  have ep := N.2.1
  have h := (lemma_3_14a L G (baseΩ_zero a) H D).2
  have J := lemma_3_12 (Ω:=baseΩ a) (muBase t a)
  rw [baseΩ_zero] at J
  have E : logend (muBase t a)<nextEps a := by
    have K : (muBase t a)≠0 := (opow_pos _ omega0_pos).ne'
    exact ((right_le_opow _ one_lt_omega0).trans
      ((opow_logend K).trans_le (tEnd_le K))).trans_lt M
  have U := (epsMult₁₉ ep).1 N.1 E
  have T := (zetaDeg_le_argE a).trans_lt (argE_lt_self L H)
  exact h.trans_lt ((principal_of_eps ep) (J.trans_lt U) (T.trans N.1))

theorem all_earlier_relative_caps_lt_epsilon_below_BHO {t b a : O}
    (te : IsE1 t) (eb : IsEps b) (ea : IsEps a) (tb : t<b) (L : b<a)
    (H : a≤DotWilkenHeight.towerID 1) :
    muBase t b<a ∧ lambdaOp (baseΩ t) (baseΩ b) b<a := by
  have G := L.trans_le H
  have bi : b < infOp 1 := by rw [infOp_one]; exact G.trans (DotWilkenHeight.towerID_lt_W 1)
  have tb1 : 1≤t := te.elim (fun h=>h.ge) (fun h=>(one_lt_of_eps h).le)
  have ti := tb.trans bi
  have same := infOp_eq_of_mem_Ico (.inl rfl : IsE1 (1:O)) te tb1 ti
  have eq : muBase t b=muBase 1 b := by
    rcases te with te|te
    · rw [te]
    · exact (muBase_between (.inl rfl) te eb (one_lt_of_eps te) tb bi).symm
  have ar0 := HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one eb G
  have ar := eq.trans_lt ar0
  have C := relative_lambda_below_nextEps_of_mu_lt_nextEps te eb tb (bi.trans_eq same.symm) ar
  have Th := nextEps_le_of_lt_eps L ea
  exact ⟨ar.trans_le Th,C.trans_le Th⟩

/-- Nonzero increments smaller than a principal grid unit can never
restore divisibility on that grid. -/
theorem nongrid_of_positive_small_suffix {a x d : O}
    (P : IsPrincipal (·+·) a) (ap : 0<a) (dp : 0<d) (da : d<a) :
    ¬a∣x+d := by
  have X := Ordinal.div_add_mod x a
  have R := P (Ordinal.mod_lt x ap.ne') da
  have F : 0<x%a+d := dp.trans_le le_add_self
  intro H
  have M := Ordinal.mod_eq_zero_of_dvd H
  rw [←X,add_assoc,Ordinal.mul_add_mod_self,Ordinal.mod_eq_of_lt R] at M
  exact F.ne' M

set_option pp.fullNames true in
#print axioms all_earlier_relative_caps_lt_epsilon_below_BHO
set_option pp.fullNames true in
#print axioms nongrid_of_positive_small_suffix

open DotWilkenBridgeTernaryLimit (τ Ω d ternary_limit_wilken_mu)
open Wilken2021W22Witness (UpperClosed theta0_data)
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


theorem ternary_limit_lt_BHO : τ<DotWilkenHeight.towerID 1 := by
  let L := stdLadder
  have T := argClosed.tlimZero L
  have S := UpperClosed.star_le L argClosed (TLim_mono L T 1 (by decide))
  have I : d<Ω^Ω := by
    change Ω*(Ω*ω)<Ω^Ω
    rw [←mul_assoc,←show Ω^(2:O)=Ω*Ω by rw [show (2:O)=1+1 by norm_num,opow_add,opow_one]]
    have t : Ω^(2:O)*ω<Ω^((2:O)+1) := by
      rw [opow_add_one]
      exact (Ordinal.isNormal_mul_right (opow_pos _ (L.pos 1))).strictMono omega0_lt_Ω₁
    exact t.trans ((opow_lt_opow_iff_right (L.one_lt 0)).2
      ((natCast_lt_omega0 3).trans omega0_lt_Ω₁))
  have B : Ω^Ω<thetaSup stdΩ 2 1 :=
    bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 3
  have C : Ω^Ω<thetaLimSup stdΩ 1 := B.trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have g : (1:O)<thetaLim stdΩ 0 (Ω^Ω) := by
    have u : Ω≤Ω^Ω := (right_le_opow Ω (L.one_lt 0))
    exact one_lt_of_eps ((thetaLim_epsilon_iff L C).2 u).1
  have V := thetaLim_lt_of_lt L argTheta.2 C I (S.trans_lt g)
  rw [argTheta.1,thetaLim_eq L (by decide) B,←bigTheta_std_two_three_one,
    ←bigTheta_of_lt (by decide : (0:ℕ)+1<2)] at V
  rw [DotWilkenHeight.towerID_eq_thetaSup]
  exact V.trans (lt_thetaSup (n:=2) (j:=0) L (by decide) 3)

set_option pp.fullNames true in
#print axioms ternary_limit_lt_BHO

theorem all_first_carry_hosts_of_paper_enumeration {R : Rows}
    (hR : presents (·≤2) false R)
    (W : ∀ a≤τ, a<A → IsEps a → PaperNuEnumeration R a) :
    (∀ n : ℕ, DotWilkenBridgeFiniteFanMin.FanHost R (n+1) (DotWilkenBridgeTernaryFinite.α n)) ∧
    IsLeast {a | DotWilkenBridgePureLimitTail.TailHost R a} τ := by
  constructor
  · intro n
    obtain ⟨t,b,_,_,F⟩ := DotWilkenBridgeFiniteFanMin.fanHost_exists hR (Nat.succ_pos n)
    let a := DotWilkenBridgeTernaryFinite.α n
    have atτ : a<τ := RnTernaryVeblen.sec_lt_phiOmega00 (n+1)
    have aA := atτ.trans RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
    have ea := DotWilkenBridgeTernaryFinite.finite_ternary_fixed n
    have K := arith_enumeration_implies_mu_eq hR aA ea (W a atτ.le aA ea)
    have N := DotWilkenBridgeFiniteFanMin.fanHost_first_admitted_power hR (Nat.succ_pos n) F
    have X := DotWilkenBridgeTernaryArithMinimal.wilken_first_epsilon_at_each_finite_carry_threshold n
    have ba : b≤a := N.2 ⟨aA,ea,X.1.2.trans_eq K.symm⟩
    have M := arith_enumeration_implies_mu_eq hR N.1.1 N.1.2.1
      (W b (ba.trans atτ.le) N.1.1 N.1.2.1)
    have ab : a≤b := X.2 ⟨N.1.2.1,N.1.2.2.trans_eq M⟩
    change DotWilkenBridgeFiniteFanMin.FanHost R (n+1) a
    exact (ba.antisymm ab) ▸ F
  · have aA := RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
    have e := RnTernaryVeblen.omega0_opow_phiOmega00
    have D := DotWilkenBridgeTernaryArithMinimal.wilken_first_epsilon_at_cycle_limit
    have M := arith_enumeration_implies_mu_eq hR aA e (W τ le_rfl aA e)
    refine ⟨⟨aA,e,(DotWilkenBridgePureLimitTail.grid_root_pure_limit_tail_gate hR aA e).1
      (D.1.2.trans_eq M.symm)⟩,?_⟩
    intro b H
    by_contra! L
    have K := arith_enumeration_implies_mu_eq hR H.1 H.2.1 (W b L.le H.1 H.2.1)
    have P := (DotWilkenBridgePureLimitTail.grid_root_pure_limit_tail_gate hR H.1 H.2.1).2 H.2.2
    exact L.not_ge (D.2 ⟨H.2.1,P.trans_eq K⟩)

theorem first_three_chain_host_is_BHO_of_paper_enumeration {R : Rows}
    (hR : presents (·≤2) false R)
    (BA : DotWilkenHeight.towerID 1<A)
    (W : ∀ a≤DotWilkenHeight.towerID 1, IsEps a → PaperNuEnumeration R a) :
    DotWilkenHeight.nativeChainIndex 1=DotWilkenHeight.towerID 1 := by
  have e : IsEps (DotWilkenHeight.towerID 1) := by
    rw [DotWilkenHeight.towerID_eq_thetaSup]
    exact HeightTowerLocChains.isEps_thetaSup 1
  have H := arith_enumeration_implies_mu_eq hR BA e (W _ le_rfl e)
  exact (HeightRichWilkenMuTowerExact.nativeChainIndex_one_eq_towerID_one_of_mu_match hR
    (fun a hb aA ea => (arith_enumeration_implies_mu_eq hR aA ea (W _ hb.le ea)).le) H.ge).1

set_option pp.fullNames true in
#print axioms all_first_carry_hosts_of_paper_enumeration
set_option pp.fullNames true in
#print axioms first_three_chain_host_is_BHO_of_paper_enumeration

end LogicUnity.CrossRepo.DotWilkenBridgePaperEnumeration
