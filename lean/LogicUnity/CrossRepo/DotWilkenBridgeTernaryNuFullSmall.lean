import LogicUnity.CrossRepo.DotWilkenBridgeTernaryNu

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryNuFullSmall
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open DotWilkenBridgeTernaryFinite (α finite_ternary_fixed finite_ternary_arg
  finite_ternary_wilken_mu native_finite_ternary_bracket)
open DotWilkenBridgeTernaryNu (ternary_ts_base ternary_lambda_exact)
open DotWilkenBridgeHighStarts
open DotWilkenHeight
open Wilken2021W26PrincipalComponents hiding O
open Wilken2021W54TrackingEvaluation
open Wilken2021W45FirstSegmentKappaDepth (Stack)
open Wilken2021W37FullLocalNu hiding O
open Wilken2021W69LocalMultipleKappa (local_finite_multiples)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnTernaryVeblen (sec_lt_phiOmega00)

variable (n : ℕ)
local notation "a" => α n
private theorem e : IsEps a := finite_ternary_fixed n
private theorem a1 : (1:O)<a := one_lt_of_eps (e n)
private theorem ap : 0<a := zero_lt_one.trans (a1 n)
private theorem ai : a < infOp 1 := by
  rw [infOp_one]; exact (finite_ternary_arg n).2
private theorem ωa : (ω:O)<a := by
  have l := omega0_le_of_opow_self (e n)
  apply l.lt_of_ne
  intro N
  have P : (ω:O)^ω=ω := by
    have Q : (ω:O)^a=a := e n
    rwa [←N] at Q
  exact one_lt_omega0.ne ((isNormal_opow one_lt_omega0).strictMono.injective
    ((opow_one (ω:O)).trans P.symm))
private theorem wA : (ω:O)^ω<a := by
  conv_rhs => rw [←e n]
  exact (opow_lt_opow_iff_right one_lt_omega0).2 (ωa n)
private theorem aμ : a≤muBase 1 a := by
  rw [finite_ternary_wilken_mu]
  have U : a≤a^((n+1:ℕ):O) := by
    conv_lhs => rw [←opow_one a]
    exact opow_le_opow_right (ap n) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  exact U.trans (Ordinal.le_mul_left _ omega0_pos)

private theorem legal : (stackOf [a]).Legal :=
  ⟨trivial,e n,a1 n,ai n,(ai n).le,(ai n).le⟩
private theorem prod_room {q : O} (qa : q<a) : a*q < infOp 1 :=
  (epsMult₁₉ (opow_infOp (.inl rfl))).1 (ai n) (qa.trans (ai n))

private theorem eval_a : eval [a]=a := by
  have z := upsilonSeg_eq_zero_iff.2 ((ai n).trans_eq upsilon_one.symm)
  have T : tsExt a=tsBase 1 a := by simpa [segPrefix,upsilon_zero] using tsExt_eq_base z (Or.inl rfl)
  exact (T.trans (ternary_ts_base n)) ▸
    (Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ (epsP₁₉ (e n))

private theorem tracking_finite_powers (j : ℕ) :
    tsBase 1 (a*(ω:O)^(↑(j+1):O))=[a,(ω:O)^(↑(j+1):O)] := by
  have bound (k : ℕ) : (ω:O)^(k:O)<a :=
    ((opow_lt_opow_iff_right one_lt_omega0).2 (natCast_lt_omega0 k)).trans (wA n)
  induction j with
  | zero =>
    have H := tsBase_mul_factor (.inl rfl : IsE1 (1:O)) (epsP₁₉ (e n)) (a1 n)
      isPrincipal_add_one one_ne_zero (one_dvd _) (by rw [opow_one]; exact prod_room n (by simpa using bound 1))
    rw [opow_one,ternary_ts_base n] at H
    have J := tsJoin_pos (t:=1) (c:=ω) (r:=[]) (s:=[a]) rfl
      ⟨e n,a1 n,(by simpa using (bound 1).le.trans (aμ n))⟩
    simpa only [Nat.zero_add,Nat.cast_one,opow_one,List.cons_append,List.nil_append] using H.trans J
  | succ j IH =>
    let x : O := (ω:O)^(↑(j+1):O)
    have xx : x*ω=(ω:O)^(↑(j+1+1):O) := by rw [Nat.cast_succ,opow_add_one]
    have A : a*x=(ω:O)^(a+(↑(j+1):O)) := by rw [opow_add,e n]
    have X : 1<x := one_lt_opow.2 ⟨one_lt_omega0,by exact_mod_cast Nat.succ_ne_zero j⟩
    have P : IsAddPrincipal (a*x) :=
      ⟨A.symm ▸ isPrincipal_add_omega0_opow _,(A.symm ▸ opow_pos _ omega0_pos).ne'⟩
    have H := tsBase_mul_factor (.inl rfl : IsE1 (1:O)) P ((a1 n).trans_le (Ordinal.le_mul_left _ (zero_lt_one.trans X)))
      isPrincipal_add_one one_ne_zero (one_dvd _) (by rw [opow_one,mul_assoc,xx]; exact prod_room n (bound _))
    change tsBase 1 (a*x)=[a,x] at IH
    rw [opow_one,mul_assoc,IH] at H
    have N : ¬ IsEps x := by
      intro h
      have Q : (↑(j+1):O)=x := (isNormal_opow one_lt_omega0).strictMono.injective h.symm
      exact (natCast_lt_omega0 _).not_ge (Q.symm ▸ omega0_le_of_opow_self h)
    have W : (ω:O)≤x := by
      rw [←opow_one (ω:O)]
      exact opow_le_opow_right omega0_pos (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
    have J : tsJoin 1 ω [a,x]=[a,x*ω] := by
      rw [tsJoin_neg (r:=[a]) rfl (fun h => N h.1),tsInsertRev]
      have ok : x*ω≤muBase 1 a := xx ▸ (bound (j+1+1)).le.trans (aμ n)
      simp only [tsCandidate,if_neg (not_lt_of_ge W),List.headD_cons,if_pos ok,
        List.reverse_singleton,List.cons_append,List.nil_append]
    rw [J,xx] at H
    exact H

private theorem tracking_omega_omega :
    tsBase 1 (a*(ω:O)^ω)=[a,(ω:O)^ω] := by
  have G : log ω a=a := (congrArg (log ω) (e n).symm).trans (log_opow one_lt_omega0 a)
  have D : (ω:O)∣log ω a := by
    rw [G]
    exact principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (principal_of_eps (e n))
      (ap n).ne' (omega0_le_of_opow_self (e n))
  have H := tsBase_mul_factor (.inl rfl : IsE1 (1:O)) (epsP₁₉ (e n)) (a1 n)
    isPrincipal_add_omega0 omega0_pos.ne' D (prod_room n (wA n))
  rw [ternary_ts_base n] at H
  exact H.trans (tsJoin_pos (r:=[]) rfl ⟨e n,a1 n,(wA n).le.trans (aμ n)⟩)

private theorem arith_principal {b : O} (p : IsAddPrincipal b) (b1 : 1<b)
    (B : b≤(ω:O)^ω) : nuPrincipal [a] b=a*b := by
  have z := upsilonSeg_eq_zero_iff.2 ((prod_room n (B.trans_lt (wA n))).trans_eq upsilon_one.symm)
  have ext : tsExt (a*b)=tsBase 1 (a*b) := by
    simpa [segPrefix,upsilon_zero] using tsExt_eq_base z (Or.inl rfl)
  have q := opow_logend_of_principal p.1 p.2
  have t : tsBase 1 (a*b)=[a,b] := by
    have E := (opow_le_opow_iff_right one_lt_omega0).1 (q.trans_le B)
    rcases E.lt_or_eq with j|j
    · obtain ⟨k,kj⟩ := lt_omega0.1 j
      have kp : 0<k := by
        by_contra! h
        have N := nonpos_iff_eq_zero.1 h
        rw [kj,N,Nat.cast_zero,opow_zero] at q
        exact b1.ne q
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
      rw [kj] at q
      rw [←q]
      exact tracking_finite_powers n m
    · rw [j] at q
      rw [←q]
      exact tracking_omega_omega n
  exact ((nu_fiber (eval_mul_principal (epsP₁₉ (e n)) p)).1 (ext.trans t)).2.symm

private theorem finite_offsets {g : O} (gB : g<(ω:O)^ω) :
    depthOffset a (fun y => (corePair [a] y).1) (fun y => (corePair [a] y).2) g=a*logend g ∧
      dualAt a g=1 := by
  have ga := gB.trans (wA n)
  have gI := (ga.trans (lt_infOp (.inr (e n)))).ne
  have L : logend g<ω := by
    rcases eq_zero_or_pos g with rfl|P
    · simp [logend]
    · exact (opow_lt_opow_iff_right one_lt_omega0).1
        (((opow_logend P.ne').trans_le (tEnd_le P.ne')).trans_lt gB)
  obtain ⟨m,E⟩ := lt_omega0.1 L
  have R : queried a g=a*logend g := by
    rw [queried,rhoExt_of_ne gI,wilken_rho_at_low_exponent (e n)
      (L.trans_le (omega0_le_of_opow_self (e n))).le]
  have D : chi (baseΩ a) g=0 := chi_of_lt (by simpa only [baseΩ_zero] using ga)
  refine ⟨?_,by rw [dualAt,chiExt_of_ne gI,D]⟩
  have C : a*(m:O)<a*a := (mul_lt_mul_iff_right₀ (ap n)).2
    ((natCast_lt_omega0 m).trans_le (omega0_le_of_opow_self (e n)))
  have cap : a*a≤(stackOf [a]).cap := by
    change a*a≤lambdaOp (baseΩ 1) (baseΩ a) a
    rw [baseΩ_one,ternary_lambda_exact n,←mul_assoc]
    exact Ordinal.le_mul_left _ (by exact_mod_cast Nat.succ_pos n)
  have ai2 : a*(m:O) < infOp (stackOf [a]).base :=
    (prod_room n ((natCast_lt_omega0 m).trans_le (omega0_le_of_opow_self (e n)))).trans_eq
      (Stack.shared_inf (legal n)).symm
  have S : CoreKappaScope [a] (a*(m:O)) := ⟨legal n,C.le.trans cap,ai2⟩
  rw [depthOffset,R,E,corePair,dif_pos S,local_finite_multiples (e n) (eval_a n) m _ rfl rfl,add_zero]


/-- The whole initial ν interval, not just special addresses,
agrees at every positive finite ternary anchor. -/
theorem ternary_full_nu_through_omega_omega {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (hb : b≤(ω:O)^ω) : nuVal R a b=coreOps.nu [a] b := by
  have lt := (sec_lt_phiOmega00 (n+1)).trans_le RnTernaryVeblen.phiOmega00_le_valueIndex_chain2
  have aA := lt.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR lt.le (e n)
  have M : (ω:O)^ω≤muVal R a := (wA n).le.trans
    ((Ordinal.le_mul_left _ omega0_pos).trans (native_finite_ternary_bracket hR n).1)
  have ωcycle : (ω:O)<a*ω := (ωa n).trans_le (Ordinal.le_mul_left _ omega0_pos)
  have S : CoreNuScope [a] b := ⟨by simp,legal n,by
    change b≤muBase 1 a; exact hb.trans ((wA n).le.trans (aμ n))⟩
  change nuVal R a b=(if CoreNuScope [a] b then fullNu [a] a
    (fun x => (corePair [a] x).1) (fun x => (corePair [a] x).2) b else 0)
  rw [if_pos S]
  apply fullNu_unique _ _ _ _ _ ((ω:O)^ω) _ _ _ _ _ hb
  · obtain ⟨a1,aI⟩ := admissible_epsilon (e n)
    rw [nuVal_zero hR a1 aA aI,K]
    exact (eval_a n).symm
  · intro x xb xp x1
    have q := opow_logend_of_principal xp.1 xp.2
    have ep : 0<logend x := by
      apply (opow_lt_opow_iff_right one_lt_omega0).1
      rw [opow_zero,q]
      exact x1
    have hi : logend x≤ω := (opow_le_opow_iff_right one_lt_omega0).1 (q.trans_le xb)
    have H := nuVal_power_exact_through_first_cycles hR aA (e n) (hi.trans ωcycle.le)
      ep (q.trans_le (xb.trans M))
    rw [q,K] at H
    exact H.trans (arith_principal n xp x1 xb).symm
  · intro g hg
    have gw := (lt_add_one g).trans_le hg
    have G : g<muVal R a := gw.trans_le M
    have ⟨k,d⟩ := finite_offsets n gw
    obtain ⟨a1,aI⟩ := admissible_epsilon (e n)
    have wall : lh2 R (nuVal R a g)=nuVal R a g+a*logend g := by
      rcases eq_zero_or_pos g with rfl|p
      · rw [show logend 0=0 by simp [logend],mul_zero,add_zero,lh2_nuVal_zero hR a1 aA aI,
          nuVal_zero hR a1 aA aI]
      · exact (native_lh2_before_cycle_limit hR aA (e n) p G
          (gw.trans ((opow_lt_opow_iff_right one_lt_omega0).2 ωcycle))).trans (by rw [K])
    rw [nuVal_succ_eq_lh2_add_kappa hR a1 aA aI G,wall,K,k,d,Nat.cast_one,one_mul]
    exact congrArg (fun z : O => nuVal R a g + a*logend g + z) (eval_a n).symm
  · intro x hx g d L h g0
    have G := (add_lt_add_iff_left g).2 (pos_iff_ne_zero.2 h.2.2.1)
    rw [add_zero,←h.1] at G
    have q := opow_logend_of_principal h.2.1 h.2.2.1
    have dp : 0 < logend d := by
      by_contra! z
      have E : d=1 := by rw [nonpos_iff_eq_zero.1 z,opow_zero] at q; exact q.symm
      subst d
      exact (L.add_one_lt G).not_ge h.1.le
    have dη : logend d≤ω := (opow_le_opow_iff_right one_lt_omega0).1
      (q.trans_le ((le_add_self : d≤g+d).trans (h.1.symm ▸ hx)))
    have room := (G.trans_le hx).trans ((opow_lt_opow_iff_right one_lt_omega0).2 ωcycle)
    have Rec := native_nu_add_power_before_cycle_limit hR aA (e n)
      (pos_iff_ne_zero.2 g0) room (dη.trans ωcycle.le) (by rw [q,←h.1]; exact hx.trans M)
    have H := nuVal_power_exact_through_first_cycles hR aA (e n) (dη.trans ωcycle.le) dp
      (by rw [q]; exact (le_add_self : d≤g+d).trans (h.1.symm ▸ hx.trans M))
    have k := (finite_offsets n (G.trans_le hx)).1
    rw [q,K] at Rec H
    rw [h.1,Rec,k,H,mul_add,add_assoc]

set_option pp.fullNames true in
#print axioms ternary_full_nu_through_omega_omega

end LogicUnity.CrossRepo.DotWilkenBridgeTernaryNuFullSmall
