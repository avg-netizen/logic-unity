import LogicUnity.CrossRepo.DotWilkenBridgeFirstNu
import LogicUnity.CrossRepo.DotWilkenBridgeHighStarts
import LogicUnity.CrossRepo.DotWilkenBridgeExactQ2
import LogicUnity.CrossRepo.Wilken2021W69LocalMultipleKappa

namespace LogicUnity.CrossRepo.DotWilkenBridgeQ2FullNu
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeHighStarts DotWilkenBridgeFirstBandTails DotWilkenBridgeExactQ2
open Wilken2021W22Witness
open Wilken2021W67Q2ArithmeticFixture
open Wilken2021W68SecondVeblenBand (D_eq_phi20)
open Wilken2021W69LocalMultipleKappa (local_finite_multiples)
open Wilken2021W37FullLocalNu (fullNu fullNu_principal fullNu_unique depthOffset queried dualAt)
open Wilken2021W54TrackingEvaluation (coreOps corePair CoreKappaScope CoreNuScope stackOf)
open Wilken2021W26PrincipalComponents (eval nu_fiber)

private theorem D_ts_prefix : tsBase 1 D=[D] := by
  have closed := UpperClosed.sum (UpperClosed.omega stdLadder (m:=0) (k:=1) (by decide))
    (UpperClosed.omega stdLadder (m:=0) (k:=1) (by decide))
  have H := (theta0_data stdLadder bigArg_dom (closed.tlimZero stdLadder)).1
  have gt : stdΩ 0<D := D_one
  have len : locLen stdΩ D=1 := by
    apply locLen_one_of_next stdLadder H gt
    apply locNext_max stdLadder H gt H.self_mem gt
    intro b hb bl
    rcases theta_closed_cases stdLadder closed bigArg_dom hb.1 hb.2.1 hb.2.2.2 with e|e
    · rw [e]
    · exact (bl.not_ge e).elim
  rw [tsBase_mult (.inl rfl) (epsMult₁₉ D_eps) D_one D_inside]
  exact tsMult_of_locLen_one (by rwa [baseΩ_one])

private theorem eval_prefix : eval [D]=D := by
  have S := upsilonSeg_eq_zero_iff.2 (D_inside.trans_eq upsilon_one.symm)
  have ext : tsExt D=tsBase 1 D := by
    simpa [segPrefix,upsilon_zero] using tsExt_eq_base S (Or.inl rfl)
  exact (ext.trans D_ts_prefix) ▸
    (Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ (epsP₁₉ D_eps)

private theorem wle : (ω:O)≤w2 :=
  (opow_one ω).symm.le.trans (opow_le_opow_right omega0_pos (by norm_num : (1:O)≤2))

private theorem arithmetic_nu_omega (κ dp : O → O) : fullNu [D] D κ dp ω=D*ω := by
  have B : D*ω< infOp 1 := (epsMult₁₉ (opow_infOp (.inl rfl))).1 D_inside
    ((omega0_lt_epsilon 0).trans (Wilken2021W28FirstEpsilonBand.eps_lt_inf 0 zero_le))
  have H := tsBase_mul_factor (.inl rfl : IsE1 (1:O)) (epsP₁₉ D_eps) D_one
    isPrincipal_add_one one_ne_zero (one_dvd _) (by rw [opow_one]; exact B)
  rw [opow_one,D_ts_prefix] at H
  have J := tsJoin_pos (t:=1) (c:=ω) (r:=[]) (s:=[D]) rfl
    ⟨D_eps,D_one,mu_D.symm ▸ wle⟩
  have L := upsilonSeg_eq_zero_iff.2 (B.trans_eq upsilon_one.symm)
  have T : tsExt (D*ω)=tsBase 1 (D*ω) := by
    simpa [segPrefix,upsilon_zero] using tsExt_eq_base L (Or.inl rfl)
  have P : IsAddPrincipal (ω:O) := ⟨isPrincipal_add_omega0,omega0_pos.ne'⟩
  rw [fullNu_principal _ _ _ _ P one_lt_omega0]
  exact ((nu_fiber (eval_mul_principal (epsP₁₉ D_eps) P)).1 (T.trans (H.trans J))).2.symm

private theorem coeff_at_D : corePair [D] D=(D,0) := by
  have legal : (stackOf [D]).Legal :=
    ⟨trivial,D_eps,D_one,D_inside,D_inside.le,D_inside.le⟩
  have cap : (stackOf [D]).cap=D+D := by
    change lambdaOp (baseΩ 1) (baseΩ D) D=_
    rw [baseΩ_one,lambda_D]
  have hI : D< infOp (stackOf [D]).base := by
    change D< infOp D
    exact lt_infOp (.inr D_eps)
  have S : CoreKappaScope [D] D := ⟨legal,cap.symm ▸ le_self_add,hI⟩
  rw [corePair,dif_pos S]
  exact (local_finite_multiples D_eps eval_prefix 1 _ rfl (by simp)).trans (by simp)

private theorem offsets_below_w2 {x : O} (hx : x<w2) :
    depthOffset D (fun y => (corePair [D] y).1) (fun y => (corePair [D] y).2) x=
        D*logend x ∧ dualAt D x=1 := by
  have xD := hx.trans omega2_below_D
  have cut : x≠oneInf (baseΩ D) := (xD.trans (lt_infOp (.inr D_eps))).ne
  have Z : logend x<2 := by
    rcases eq_zero_or_pos x with rfl|p
    · simp [logend]
    · exact (opow_lt_opow_iff_right one_lt_omega0).1
        (((opow_logend p.ne').trans_le (tEnd_le p.ne')).trans_lt hx)
  have logD := Z.trans_le (wle.trans omega2_below_D.le |>.trans' ((natCast_lt_omega0 2).le))
  have rho : queried D x=D*logend x := by
    rw [queried,rhoExt_of_ne cut,wilken_rho_at_low_exponent D_eps logD.le]
  have hChi : chi (baseΩ D) x=0 := chi_of_lt (by simpa only [baseΩ_zero] using xD)
  have H : logend x=0 ∨ logend x=1 := by
    have B : logend x≤1 := Order.lt_add_one_iff.1 (by simpa only [one_add_one_eq_two] using Z)
    rcases B.lt_or_eq with l|e
    · exact .inl (Order.lt_one_iff.1 l)
    · exact .inr e
  refine ⟨?_,by rw [dualAt,chiExt_of_ne cut,hChi]⟩
  rcases H with h|h
  · rw [depthOffset,rho,h,mul_zero,Wilken2021W71UniformFirstBand.core_pair_zero,add_zero]
  · rw [depthOffset,rho,h,mul_one,coeff_at_D,add_zero]

theorem q2_native_arithmetic_full_nu {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (hb : b≤w2) : nuVal R D b=coreOps.nu [D] b := by
  have da : D<DotAnswerCoreWall.A := D_eq_phi20.symm ▸ first_veblen_lt_answer
  have M : muVal R D=w2 := D_eq_phi20.symm ▸ native_phi_two_mu hR
  have K : kappaVal R D=D := kappa_fixed_below_first_veblen hR D_eq_phi20.le D_eps
  have Dcycle : (2:O)<D*ω := (natCast_lt_omega0 2).trans
    (wle.trans_lt omega2_below_D |>.trans_le (Ordinal.le_mul_left _ omega0_pos))
  have Legal : (stackOf [D]).Legal := ⟨trivial,D_eps,D_one,D_inside,D_inside.le,D_inside.le⟩
  have S : CoreNuScope [D] b := ⟨by simp,Legal,by change b≤muBase 1 D; rw [mu_D]; exact hb⟩
  change nuVal R D b=(if CoreNuScope [D] b then fullNu [D] D
    (fun x => (corePair [D] x).1) (fun x => (corePair [D] x).2) b else 0)
  rw [if_pos S]
  apply fullNu_unique _ _ _ _ _ w2 _ _ _ _ _ hb
  · obtain ⟨a1,ai⟩ := admissible_epsilon D_eps
    rw [nuVal_zero hR a1 da ai,K]
    exact eval_prefix.symm
  · intro x xb xp x1
    have q := opow_logend_of_principal xp.1 xp.2
    have ep : 0<logend x := by
      apply (opow_lt_opow_iff_right one_lt_omega0).1
      rw [opow_zero,q]
      exact x1
    have hi : logend x≤2 := (opow_le_opow_iff_right one_lt_omega0).1 (q.symm ▸ xb)
    have H := nuVal_power_exact_through_first_cycles hR da D_eps (hi.trans Dcycle.le)
      ep (q.symm ▸ (M.symm ▸ xb))
    rw [q,K] at H
    rw [←fullNu_principal [D] D (fun y => (corePair [D] y).1) (fun y => (corePair [D] y).2) xp x1,H]
    have e : logend x=1 ∨ logend x=2 := by
      rcases hi.lt_or_eq with l|e
      · exact .inl ((Order.lt_add_one_iff.1 (by simpa only [one_add_one_eq_two] using l)).antisymm
          (Order.one_le_iff_pos.2 ep))
      · exact .inr e
    rcases e with h|h
    · rw [h,opow_one] at q
      rw [←q]
      exact (arithmetic_nu_omega _ _).symm
    · rw [h] at q
      change w2=x at q
      rw [←q]
      exact (D_omega2_nu _ _).symm
  · intro g hg
    have gw := (lt_add_one g).trans_le hg
    have G : g<muVal R D := gw.trans_eq M.symm
    have ⟨k,d⟩ := offsets_below_w2 gw
    obtain ⟨a1,ai⟩ := admissible_epsilon D_eps
    have wall : lh2 R (nuVal R D g)=nuVal R D g+D*logend g := by
      rcases eq_zero_or_pos g with rfl|p
      · rw [show logend 0=0 by simp [logend],mul_zero,add_zero,lh2_nuVal_zero hR a1 da ai,
          nuVal_zero hR a1 da ai]
      · exact (native_lh2_before_cycle_limit hR da D_eps p G
          (gw.trans (opow_lt_opow_iff_right one_lt_omega0 |>.2 Dcycle))).trans
            (by rw [K])
    rw [nuVal_succ_eq_lh2_add_kappa hR a1 da ai G,wall,K,k,d,Nat.cast_one,one_mul]
    exact congrArg (fun z : O => nuVal R D g + D*logend g + z) eval_prefix.symm
  · intro x hx g d L h g0
    have G := (add_lt_add_iff_left g).2 (pos_iff_ne_zero.2 h.2.2.1)
    rw [add_zero,←h.1] at G
    have q := opow_logend_of_principal h.2.1 h.2.2.1
    have dp : 0 < logend d := by
      by_contra! z
      have E : d=1 := by rw [nonpos_iff_eq_zero.1 z,opow_zero] at q; exact q.symm
      subst d
      have T := L.add_one_lt G
      exact T.not_ge h.1.le
    have dη : logend d≤2 := (opow_le_opow_iff_right one_lt_omega0).1
      (q.trans_le ((le_add_self : d≤g+d).trans (h.1.symm ▸ hx)))
    have room := (G.trans_le hx).trans (opow_lt_opow_iff_right one_lt_omega0 |>.2 Dcycle)
    have Rec := native_nu_add_power_before_cycle_limit hR da D_eps
      (pos_iff_ne_zero.2 g0) room (dη.trans Dcycle.le) (by rw [q,M,←h.1]; exact hx)
    have H := nuVal_power_exact_through_first_cycles hR da D_eps (dη.trans Dcycle.le) dp
      (by rw [q,M]; exact (le_add_self : d≤g+d).trans (h.1.symm ▸ hx))
    have k := (offsets_below_w2 (G.trans_le hx)).1
    rw [q,K] at Rec H
    rw [h.1,Rec,k,H,mul_add,add_assoc]

set_option pp.fullNames true in
#print axioms q2_native_arithmetic_full_nu
end LogicUnity.CrossRepo.DotWilkenBridgeQ2FullNu
