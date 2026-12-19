import LogicUnity.CrossRepo.DotWilkenBridgePairedFanLandmarks
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryRepairedWall

namespace LogicUnity.CrossRepo.DotWilkenBridgePairedWall
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgeExactRelativeGridFan DotWilkenBridgeExactNativeGridFanCut
open DotWilkenBridgePairedFanLandmarks DotWilkenBridgeWilkenExactFanLandmarks
open DotWilkenBridgeBHOArithmeticDonors DotWilkenBridgeEpsilonGridIdentity
open DotWilkenBridgeNextEpsilonCone DotWilkenBridgeTernaryRepairedWall
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W40ReferencePolicy (reference_policy)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
noncomputable section
set_option maxHeartbeats 2450000

private theorem root_monotone_one {b : O} (E : IsEps b) (j : Nat) : b<rootPower b (j+1) := by
  change b < b*(ω:O)^rootPower b j
  calc
    b=b*1 := (mul_one _).symm
    _ < b*(ω:O)^rootPower b j :=
      mul_lt_mul_of_pos_left (one_lt_opow.2 ⟨one_lt_omega0,(rootPower_pos E j).ne'⟩)
        (one_lt_of_eps E).pos

theorem singleton_root_pair {b : O} (E : IsEps b) (H : b≤towerID 1) :
    ∀ j (s : State primaryBlock), s.stack=.push .unit b → s.x=rootPower b j →
      localCountableFix s=(rootPower b j, if j=0 then 0 else leastRack b (j-1)) := by
  intro j
  induction j with
  | zero =>
    intro s S X
    change localCountableFix s=(b,0)
    exact repaired_singleton_base E H s S X
  | succ j IH =>
    intro s S X
    have base : s.stack.base=b := by rw [S]; rfl
    have up : b < s.x := X.symm ▸ root_monotone_one E j
    have B : s.x < nextEps b := X.symm ▸ rootPower_below E (j+1)
    have P : IsAddPrincipal s.x := by
      rw [X,show rootPower b (j+1)=b*(ω:O)^rootPower b j from rfl,←E,←opow_add]
      exact ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
    have N : ¬IsEps s.x := fun e=>B.not_ge (nextEps_le_of_lt_eps up e)
    have U : s.stack.base<s.x := base ▸ up
    let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
      (s.stack.baseE s.legal) (s.stack.countable_base s.legal) U s.inside P N
    let t := cutCall s _ J.1 J.2
    have Y : t.dst.x=rootPower b j := by
      change log ω (s.x/s.stack.base)=_
      rw [X,base,show rootPower b (j+1)=b*(ω:O)^rootPower b j from rfl,
        Ordinal.mul_div_cancel _ (one_lt_of_eps E).pos.ne',log_opow one_lt_omega0]
    have K := epsilon_scope_local_principal_before_next (C:=primaryBlock) (s:=s)
      rfl rfl S E H P up B
    have D := congrArg Prod.snd (fixed_log (fun y h=>(globalFix y (h.trans primaryBlock.small)).2) s P U N)
    change (localCountableFix s).2=(localCountableFix t.dst).total at D
    rw [IH t.dst S Y] at D
    refine Prod.ext (K.trans X) (D.trans ?_)
    simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
    cases j with
    | zero => simp [Pair.total,leastRack_zero E,rootPower]
    | succ j => simp [Pair.total,leastRack_succ E]

theorem actual_named_lambda (n : Nat) :
    let b := donor (n+2)
    lambdaOp stdΩ (baseΩ b) b=rootPower b (n+1) := by
  let b := donor (n+2)
  let D := arg (n+2)
  let e := (ω:O)^rootPower b n
  have B : IsEps b := (wilken_first_exact_grid_fan_cut n).1.2.1
  let M := baseLadder (.inr B)
  have bW := (donor_lt_BHO (n+2)).trans (towerID_lt_W 1)
  have bT : IsTheta0 stdΩ b :=
    ⟨(TLim_zero_iff_lt_oneInf stdLadder (bW.trans (oneInf_lt stdLadder))).2 bW,
      principal_of_eps B,stdΩ_zero ▸ (one_lt_of_eps B).le,bW.trans (oneInf_lt stdLadder)⟩
  have Dd : D<thetaLimSup stdΩ 1 :=
    (lt_thetaSup stdLadder (by decide : 1<2) (n+2)).trans_le
      (Ordinal.le_iSup (fun d=>thetaSup stdΩ (d+2) 1) 0)
  have DD : b=thetaLim stdΩ 0 D := by
    unfold b D donor arg
    rw [bigTheta_of_lt (by decide : 0+1<2),thetaLim_eq stdLadder (by decide : 0+1<2)
      (lt_thetaSup stdLadder (by decide : 1<2) (n+2))]
  have Z : arg0 stdΩ b=D := by rw [DD,arg0_thetaLim stdLadder Dd]
  have Dstep : D=theta stdΩ 2 1 (arg (n+1)) := by
    show arg (n+1+1)=_
    rw [arg,arg,bigTheta_top (by decide : ¬1+1<2),bigTheta_top (by decide : ¬1+1<2),
      Function.iterate_succ_apply']
  have P : IsPrincipal (·+·) D := Dstep ▸ (theta_principal (by decide : 1<2) stdLadder :
    IsPrincipal (·+·) (theta stdΩ 2 1 (arg (n+1))))
  have h1 : arg 1=Ω := by
    rw [arg,bigTheta_top (by decide : ¬1+1<2),Function.iterate_one,theta_zero (by decide : 1<2) stdLadder]
  have p : Ω < D := h1.symm.trans_lt (argStrict (show 1<n+2 by omega))
  have dvd : Ω∣D := principal_dvd_of_le (stdLadder.principal 1) (stdLadder.pos 1).ne'
    P ((stdLadder.pos 1).trans p).ne' p.le
  have mod0 : arg0 stdΩ b%Ω=0 := by rw [Z,Ordinal.mod_eq_zero_of_dvd dvd]
  have DN : argD stdΩ b=D := by
    have F := lvl_add_mod0 (Ω:=stdΩ) (arg0 stdΩ b)
    change argD stdΩ b+arg0 stdΩ b%Ω=arg0 stdΩ b at F
    rwa [mod0,add_zero,Z] at F
  have dz : zetaDeg stdΩ b=0 := zetaDeg_eq_zero_iff.2 (.inr (.inl mod0))
  change lambdaOp stdΩ (baseΩ b) b=rootPower b (n+1)
  rw [(lemma_3_14a stdLadder M (baseΩ_zero b) bT (fun Z0 => ((stdLadder.pos 1).trans p).ne' (DN.symm.trans Z0))).2,dz,add_zero]
  have Mu : muOp stdΩ (baseΩ b) b=(ω:O)^(e+1) := by
    simpa only [muBase,baseΩ_one,e] using wilken_fan_threshold_at_donor n
  have ed : (ω:O)∣e := by
    have L : (1:O) ≤ rootPower b n := one_le_iff_pos.2 (rootPower_pos B n)
    have ep : IsPrincipal (·+·) e := isPrincipal_add_omega0_opow _
    have pos : 0<e := opow_pos _ omega0_pos
    have le : (ω:O)≤e := by
      simpa only [opow_one,e] using ((isNormal_opow one_lt_omega0).monotone L)
    exact principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' ep pos.ne' le
  have C : ∀ j, chi (baseΩ b) (rootPower b j)=1 := by
    intro j
    induction j with
    | zero =>
      change chi (baseΩ b) b=1
      simpa only [baseΩ_zero] using (chi_Omega0 (Ω:=baseΩ b))
    | succ j IH =>
      have Lt := rootPower_below B (j+1)
      have PE : rootPower b (j+1)=(ω:O)^(b+rootPower b j) := by
        change b*(ω:O)^rootPower b j=(ω:O)^(b+rootPower b j)
        rw [opow_add,show (ω:O)^b=b from B]
      have N := (principal_of_eps (nextEps_isEps b)) (lt_nextEps b) (rootPower_below B j)
      have Cb : nextEps b < (baseΩ b) 1 := by
        rw [←HeightRichWilkenMuTowerExact.thetaSup_baseΩ_one_eq_nextEps B]
        exact thetaSup_lt M (by decide : 0<1)
      rw [PE,chi_opow M (show (ω:O)^baseΩ b 0=baseΩ b 0 by rw [baseΩ_zero]; exact B) (N.trans Cb),
        chi_add M _ (rootPower_pos B j).ne',IH]
  have Cb : nextEps b < (baseΩ b) 1 := by
    rw [←HeightRichWilkenMuTowerExact.thetaSup_baseΩ_one_eq_nextEps B]
    exact thetaSup_lt M (by decide : 0<1)
  have Ce : chi (baseΩ b) e=1 :=
    (chi_opow M (show (ω:O)^baseΩ b 0=baseΩ b 0 by rw [baseΩ_zero]; exact B)
      ((rootPower_below B n).trans Cb)).trans (C n)
  rw [Mu,rhoOp_eq ed (by rw [Nat.cast_one,mu_log_pow]),Ce]
  simp only [Nat.sub_self,Nat.cast_zero,add_zero,baseΩ_zero]
  rfl

theorem actual_named_local_total (n : Nat) :
    let b := donor (n+2)
    (trackingPair [b] (lambdaOp stdΩ (baseΩ b) b)).total=leastRack b (n+1) := by
  let b := donor (n+2)
  let cap := rootPower b (n+1)
  have E : IsEps b := (wilken_first_exact_grid_fan_cut n).1.2.1
  have H := (donor_lt_BHO (n+2)).le
  have ai : b < infOp 1 := eps_first_sector_bho_inf H
  let T := singletonScope b E ai
  have L : T.stack.cap=cap := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ b) b=cap
    rw [DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one]
    exact actual_named_lambda n
  have inside : cap < infOp b := by
    rw [←show lambdaOp stdΩ (baseΩ b) b=cap from actual_named_lambda n]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  let s : State primaryBlock := ⟨T.stack,cap,T.legal,L.ge,inside⟩
  have F := tracking_pair_from_state s (by change [b]≠[]; simp)
  change trackingPair [b] cap=localCountableFix s at F
  have J := singleton_root_pair E H (n+1) s rfl rfl
  have JT := congrArg Pair.total J
  change (trackingPair [b] (lambdaOp stdΩ (baseΩ b) b)).total=leastRack b (n+1)
  rw [show lambdaOp stdΩ (baseΩ b) b=cap from actual_named_lambda n,F,JT]
  simpa only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,Pair.total] using (leastRack_succ E (n:=n)).symm

theorem matched_landmark_full_wall {R : Rows} (hR : presents (·≤2) false R) (n : Nat)
    (J : DotWilkenBridgeFirstHostFanSupremum.fanIndex R (n+1)=donor (n+2)) :
    lhVal (donor (n+2))=(trackingPair [] (donor (n+2))).total := by
  let b := donor (n+2)
  let q := fanCut b n
  obtain ⟨M,hb⟩ := DotWilkenBridgeFirstHostFanSupremum.minimum_fan_host hR (n+1)
  have J' : DotWilkenBridgeFirstHostFanSupremum.fanIndex R (n+1)=b := J
  have bA : b<A := J' ▸ M.1.1
  have E : IsEps b := (wilken_first_exact_grid_fan_cut n).1.2.1
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR (J' ▸ hb.le) E
  have H := (donor_lt_BHO (n+2)).le
  have I : b < infOp 1 := eps_first_sector_bho_inf H
  have NW : muVal R b=q ∧ lhVal b=nuVal R b q+leastRack b (n+1) := by
    let a := DotWilkenBridgeFirstHostFanSupremum.fanIndex R (n+1)
    have G := native_fan_minimum_cut_and_wall hR n
    change muVal R a=fanCut a n ∧ lhVal a=nuVal R a (fanCut a n)+leastRack a (n+1) at G
    have Q : a=b := J
    rw [Q] at G
    exact G
  have W : muBase 1 b=q := wilken_fan_threshold_at_donor n
  have ow : (ω:O)≤q := by
    change (ω:O)≤(ω:O)^((ω:O)^rootPower b n+1)
    nth_rw 1 [←Ordinal.opow_one (ω:O)]
    exact (isNormal_opow one_lt_omega0).monotone (le_add_self)
  have Mu : 1<muBase 1 b := one_lt_omega0.trans_le (ow.trans_eq W.symm)
  have NV := DotWilkenBridgeFullCommonNu.native_repaired_nu_entire_common_domain hR bA E H K q NW.1.ge W.ge
  have grid := DotWilkenBridgePowerStarts.nuVal_grid_lower hR bA E NW.1.ge
  have vL : b*ω≤nuVal R b q := by
    rw [K] at grid
    exact (mul_le_mul_right ow b).trans grid
  have bAbs : b+b*ω=b*ω := by
    calc
      b+b*ω=b*(1+ω) := by rw [mul_add,mul_one]
      _=b*ω := by rw [one_add_omega0]
  have abs : b+nuVal R b q=nuVal R b q := by
    obtain ⟨d,D⟩ := exists_add_of_le vL
    rw [D,←add_assoc,bAbs]
  change lhVal b=(trackingPair [] b).total
  rw [NW.2,DotWilkenBridgeGlobalWall.global_epsilon_wall_formula E I Mu,
    first_sector_epsilon_grid_identity E H,actual_named_local_total n,
    show muBase 1 b=q from W,←NV,←add_assoc,abs]

#print axioms actual_named_local_total
#print axioms matched_landmark_full_wall

#print axioms singleton_root_pair
#print axioms actual_named_lambda
end
end LogicUnity.CrossRepo.DotWilkenBridgePairedWall

