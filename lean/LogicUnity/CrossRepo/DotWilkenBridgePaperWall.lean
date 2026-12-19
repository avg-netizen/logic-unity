import LogicUnity.CrossRepo.DotWilkenBridgeRestartPolynomial
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimitRoof

namespace LogicUnity.CrossRepo.DotWilkenBridgePaperWall
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence
open DotWilkenHeight DotWilkenBridgeHighStarts DotWilkenBridgeCriticalOffsets
open DotWilkenBridgeTernaryFinite
open DotWilkenBridgeTernaryNu
open DotWilkenBridgeTernaryLimitRoof
open Wilken2021W45FirstSegmentKappaDepth
open Wilken2021W54TrackingEvaluation
open Wilken2021W37FullLocalNu hiding O
open DotWilkenBridgeMarkedNativeCut (cutGrid)
open DotWilkenBridgeTernaryLimit (τ ternary_limit_wilken_mu)
open DotWilkenBridgeTernaryLimitPrincipal
open Wilken2021W26PrincipalComponents hiding O
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W40ReferencePolicy (reference_policy)
open Wilken2021W69LocalMultipleKappa (local_finite_multiples)
open Wilken2021W73IntrinsicKappaSplit (intrinsic_additive_cut)

/-- If a power in the first cycle corridor is not admitted, the
entire native row-one component stops below its predicted start. -/
theorem native_wall_below_unadmitted_power {R : Rows}
    (hR : presents (·≤2) false R) {a q : O} (aA : a<A) (e : IsEps a)
    (Q : q≤a*ω) (small : muVal R a<(ω:O)^q) :
    lhVal a<kappaVal R a*(ω:O)^q := by
  obtain ⟨a1,ai⟩ := admissible_epsilon e
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA e)
  obtain ⟨η,hη,E⟩ := muVal_exists_opow hR aA e
  have P : (ω:O)^η=muVal R a := E.symm
  have L : η<q := (opow_lt_opow_iff_right one_lt_omega0).1 (P.trans_lt small)
  have H := terminalCap_first_cycles hR aA e (L.trans_le Q) P
  let v := nuVal R a (muVal R a)
  let k := kappaVal R a
  have vL := (nuVal_mem_nuSet hR a1 aA ai (ξ:=muVal R a) le_rfl).1.2
  have roof : lhVal a<v+k*(η+2) := by
    by_contra! U
    have Z : liftChart R a v (a*(η+2))=v+k*(η+2) := by
      rw [←add_zero (a*(η+2)),lift_mul_add ap,kappaVal_zero hR,add_zero]
    have JJ := (chart_adjunction hR aA e vL).1 (Z.symm ▸ U)
    unfold terminalCap at H
    rw [P] at H
    exact H.not_ge JJ
  have VP := nuVal_power_exact_through_first_cycles hR aA e (L.trans_le Q).le hη P.le
  have V : v=k*muVal R a := by
    change nuVal R a (muVal R a)=_
    simpa only [P] using VP
  have qP := isPrincipal_add_omega0_opow q
  have qL : Order.IsSuccLimit ((ω:O)^q) :=
    isSuccLimit_omega0_opow (zero_le.trans_lt L)
  have ηB : η<(ω:O)^q := L.trans_le (right_le_opow _ one_lt_omega0)
  have BB : η+2<(ω:O)^q := by
    simpa only [add_assoc,one_add_one_eq_two] using qL.add_one_lt (qL.add_one_lt ηB)
  rw [V,←mul_add] at roof
  exact lt_trans roof ((mul_lt_mul_iff_right₀ kp).2 (qP small BB))

/-- Conversely an overshoot past a finite successor power puts
the next ν start strictly after the computed paper wall. -/
theorem finite_wall_strictly_exceeded_on_overshoot {R : Rows}
    (hR : presents (·≤2) false R) {a q : O} (aA : a<A) (e : IsEps a)
    (Q : q+1≤a*ω) (Z : 0<q+1) (high : (ω:O)^(q+1)<muVal R a) :
    kappaVal R a*(ω:O)^(q+1)+kappaVal R a*(q+1)<lhVal a := by
  obtain ⟨a1,ai⟩ := admissible_epsilon e
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA e)
  let ξ : O := (ω:O)^(q+1)
  have nt : (ω:O)^q<muVal R a :=
    ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one q)).trans high
  have C := powerCap_first_cycles hR aA e ((lt_add_one q).trans_le Q) nt
  have I : powerWidthIdx R a q=q+1 := mul_left_cancel₀ ap.ne' C
  have W : nuWidth R a (ω^q)=kappaVal R a*(q+1) := by
    rw [←powerWidthIdx_mul hR aA e nt,I]
  have N := successor_power_exact_width_nonterminal hR aA e high
  have Y := nuWidth_endpoint hR aA e high
  rw [N,W,←add_assoc] at Y
  have V := nuVal_power_exact_through_first_cycles hR aA e Q Z high.le
  rw [V] at Y
  exact ((lt_add_of_pos_right _ kp).trans_eq Y).trans_le
    (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt high)).1.2

theorem native_mu_eq_at_finite_wall {R : Rows} (hR : presents (·≤2) false R)
    {a q : O} (aA : a<A) (e : IsEps a) (Q : q+1≤a*ω)
    (W : lhVal a=kappaVal R a*(ω:O)^(q+1)+kappaVal R a*(q+1)) :
    muVal R a=(ω:O)^(q+1) := by
  apply le_antisymm
  · by_contra! high
    exact (finite_wall_strictly_exceeded_on_overshoot hR aA e Q
      (zero_le.trans_lt (lt_add_one _)) high).ne W.symm
  · by_contra! small
    exact (native_wall_below_unadmitted_power hR aA e Q small).not_ge (W.symm ▸ le_self_add)

theorem finite_arith_paper_wall_exact (n : ℕ) :
    let a := α n
    let μ := muBase 1 a
    let lcap := lambdaOp stdΩ (baseΩ a) a
    a + (coreOps.nu [a] μ + ((corePair [a] lcap).1+(corePair [a] lcap).2)) =
      a*μ+a*(a*((n+1:ℕ):O)+1) := by
  let a := α n
  let μ := muBase 1 a
  have e := finite_ternary_fixed n
  have a1 := one_lt_of_eps e
  have ap := zero_lt_one.trans a1
  have ai : a < infOp 1 := by rw [infOp_one]; exact (finite_ternary_arg n).2
  have q : (ω:O)^(a*((n+1:ℕ):O)+1)=μ := by
    rw [opow_add_one,opow_mul,e]
    exact (finite_ternary_wilken_mu n).symm
  have p : IsAddPrincipal μ :=
    ⟨q ▸ isPrincipal_add_omega0_opow _,q ▸ opow_ne_zero _ omega0_pos.ne'⟩
  have b1 : 1<μ := q ▸ one_lt_opow.2 ⟨one_lt_omega0, (zero_le.trans_lt (lt_add_one _)).ne'⟩
  have ν := DotWilkenBridgeTernaryPrincipalNu.ternary_arith_principal_nu_full_domain n p b1 le_rfl
  have lcap : lambdaOp stdΩ (baseΩ a) a=a*a*((n+1:ℕ):O) := by rw [ternary_lambda_exact,←mul_assoc]
  have cap : a*a*((n+1:ℕ):O)≤(stackOf [a]).cap := by change _≤lambdaOp (baseΩ 1) (baseΩ a) a; rw [baseΩ_one,lcap]
  have Off := (critical_restart_offset e ai cap (ternary_square_arithmetic_pair n)).1
  let g := a^((n+1:ℕ):O)
  have r : g < infOp a := by
    have s := lt_infOp (.inr e)
    have w := (omega0_le_of_opow_self e).trans_lt s
    have G : a^ω < infOp a := by
      rw [←show (ω:O)^(a*ω)=a^ω by rw [opow_mul,e]]
      exact ((opow_lt_opow_iff_right one_lt_omega0).2 ((epsMult₁₉ (opow_infOp (.inr e))).1 s w)).trans_eq
        (opow_infOp (.inr e))
    change a^((n+1:ℕ):O) < infOp a
    exact ((opow_lt_opow_iff_right a1).2 (natCast_lt_omega0 (n+1))).trans G
  have log : logend g=a*((n+1:ℕ):O) := by
    rw [←show (ω:O)^(a*((n+1:ℕ):O))=g by rw [opow_mul,e],mu_log_pow]
  have G := wilken_rho_cycle_ordinal e n (σ:=0) ap (by simpa only [add_zero] using log)
  simp only [Ordinal.zero_sub,add_zero,←mul_assoc] at G
  unfold depthOffset queried at Off
  change rhoOp (baseΩ a) g=_ at G
  rw [rhoExt_of_ne r.ne,G] at Off
  change a+(coreOps.nu [a] μ+((corePair [a] (lambdaOp stdΩ (baseΩ a) a)).1+
    (corePair [a] (lambdaOp stdΩ (baseΩ a) a)).2))=_
  rw [lcap,ν,Off,mul_add,mul_one,←mul_assoc]
  have pp : IsPrincipal (·+·) (a*μ) := (eval_mul_principal (epsP₁₉ e) p).1
  have lt : a<a*μ := by simpa only [mul_one] using (Ordinal.isNormal_mul_right ap).strictMono b1
  rw [←add_assoc,pp.add_eq_right lt]

/-- Precise machine-checked handoff from Wilken Corollary 4.6(b):
if its arithmetic wall is identified with the native wall, both
directions of μ equality at the named anchor follow. -/
theorem finite_ternary_mu_eq_of_paper_wall {R : Rows}
    (hR : presents (·≤2) false R) (n : ℕ)
    (W : let a := α n
         let lcap := lambdaOp stdΩ (baseΩ a) a
         lhVal a=a + (coreOps.nu [a] (muBase 1 a) + ((corePair [a] lcap).1+(corePair [a] lcap).2))) :
    muVal R (α n)=muBase 1 (α n) := by
  let a := α n
  have e := finite_ternary_fixed n
  have ap := zero_lt_one.trans (one_lt_of_eps e)
  have lt := (RnTernaryVeblen.sec_lt_phiOmega00 (n+1)).trans_le RnTernaryVeblen.phiOmega00_le_valueIndex_chain2
  have aA := lt.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR lt.le e
  have q : (ω:O)^(a*((n+1:ℕ):O)+1)=muBase 1 a := by
    rw [opow_add_one,opow_mul,e,finite_ternary_wilken_mu]
  have L : a*((n+1:ℕ):O)+1≤a*ω := by
    have t : a*((n+1:ℕ):O)+1<a*((n+1+1:ℕ):O) := by
      rw [show ((n+1+1:ℕ):O)=((n+1:ℕ):O)+1 from Nat.cast_succ (n+1),mul_add_one]
      exact (add_lt_add_iff_left _).2 (one_lt_of_eps e)
    exact t.le.trans ((Ordinal.isNormal_mul_right ap).monotone (natCast_lt_omega0 _).le)
  have H := W.trans (finite_arith_paper_wall_exact n)
  exact (native_mu_eq_at_finite_wall hR aA e L (by rwa [K,q])).trans q

set_option pp.fullNames true in
#print axioms native_wall_below_unadmitted_power
set_option pp.fullNames true in
#print axioms finite_arith_paper_wall_exact
set_option pp.fullNames true in
#print axioms finite_ternary_mu_eq_of_paper_wall


private theorem eval_one : eval [1]=(1:O) := by
  have T : tsExt (1:O)=[1] := by
    have zs : upsilonSeg (1:O)=(0,0) := upsilonSeg_eq_zero_iff.2
      ((lt_infOp (.inl rfl : IsE1 (1:O))).trans_eq upsilon_one.symm)
    unfold tsExt
    rw [zs]
    simp [upsilon_zero,tsBase,tsAt]
  exact T ▸ (Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ ⟨isPrincipal_add_one,one_ne_zero⟩

private theorem local_one {a : O} (e : IsEps a) (s : State)
    (S : s.stack=.push .unit a) (X : s.x=1) : kappaDepth s=(1,0) := by
  have P : IsAddPrincipal s.x := X.symm ▸ ⟨isPrincipal_add_one,one_ne_zero⟩
  have E : s.x=1 ∨ s.x=s.stack.base := .inl X
  rw [kappaDepth_unfold,body]
  simp only [selectPlan,P.2,P,dif_pos,E]
  have seg : upsilonSeg (1:O)=(0,0) :=
    upsilonSeg_eq_zero_iff.2 ((lt_infOp (.inl rfl : IsE1 (1:O))).trans_eq upsilon_one.symm)
  have G : kappaCut 0 0 [a] 1=[] := by
    simp [kappaCut,segPrefix,evalLast,upsilon_zero,seg,(one_lt_of_eps e).not_gt]
  change (principalκ s,0)=(1,0)
  rw [principalκ,S,X]
  change (localKappaPrincipal 0 0 [a] 1,0)=(1,0)
  unfold localKappaPrincipal
  rw [G]
  simp [eval_one]

private theorem local_base_plus_one {a : O} (e : IsEps a) (ev : eval [a]=a)
    (s : State) (S : s.stack=.push .unit a) (X : s.x=a+1) :
    kappaDepth s=(a+1,0) := by
  have a1 := one_lt_of_eps e
  have nz : s.x≠0 := by rw [X]; exact (zero_le.trans_lt (lt_add_one a)).ne'
  have N : ¬ IsAddPrincipal s.x := by
    intro h
    have L := lt_add_one a
    have P : a<s.x := X.symm ▸ L
    have Q : 1<s.x := a1.trans P
    exact (h.1 P Q).ne X.symm
  have L : log ω s.x=a := by
    apply (log_eq_iff one_lt_omega0 nz a).2
    rw [e,X,opow_add_one,e]
    refine ⟨le_self_add,?_⟩
    have T : a+1<a*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 a1
    exact T.trans ((Ordinal.isNormal_mul_right (zero_lt_one.trans a1)).strictMono (natCast_lt_omega0 2))
  let C := chosenCut s nz N
  have G := intrinsic_additive_cut s nz N
  change C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x at G
  rw [L,e] at G
  have D : C.d=1 := G.2.trans (by rw [X,Ordinal.add_sub_cancel])
  have H := local_finite_multiples e ev 1 (s.cut C.g C.gle) S (by change C.g=a*((1:ℕ):O); rw [Nat.cast_one,mul_one]; exact G.1)
  have F := local_one e (s.cut C.d C.dle) S D
  rw [kappaDepth_sum s nz N]
  change ((kappaDepth (s.cut C.g C.gle)).total+(kappaDepth (s.cut C.d C.dle)).1,
    (kappaDepth (s.cut C.d C.dle)).2)=_
  rw [H,F]
  simp [Pair.total]

theorem limit_lambda_arithmetic_pair {R : Rows} (hR : presents (·≤2) false R) :
    corePair [τ] (τ*(τ*ω))=(τ*(τ*ω),τ+1) := by
  let a := τ
  let cap := a*(a*ω)
  have A := DotWilkenBridgeRestartPolynomial.limit_ternary_anchor hR
  have e := A.eps
  have a1 := one_lt_of_eps e
  have ap := zero_lt_one.trans a1
  have ai := A.room
  have wI : (ω:O) < infOp 1 := (omega0_lt_epsilon 0).trans
    (Wilken2021W28FirstEpsilonBand.eps_lt_inf 0 zero_le)
  have ip := (epsMult₁₉ (opow_infOp (.inl rfl : IsE1 (1:O)))).1
  have legal : (stackOf [a]).Legal := ⟨trivial,e,a1,ai,ai.le,ai.le⟩
  have vI := (ip ai (ip ai wI)).trans_eq (Stack.shared_inf legal).symm
  have L : (stackOf [a]).cap=cap := by
    change lambdaOp (baseΩ 1) (baseΩ a) a=cap
    rw [baseΩ_one,ternary_limit_lambda_exact]
  have S : CoreKappaScope [a] cap := ⟨legal,L.ge,vI⟩
  rw [corePair,dif_pos S]
  let s : State := ⟨stackOf [a],cap,legal,S.2.1,vI⟩
  change kappaDepth s=(cap,a+1)
  have t : s.stack.base=a := rfl
  have x : s.x=cap := rfl
  have E : (ω:O)^(a+(a+1))=cap := by
    rw [opow_add,opow_add_one,e]
  have P : IsAddPrincipal s.x := by
    rw [x,←E]; exact ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
  have a2 : a<a*a := by
    simpa only [mul_one] using (Ordinal.isNormal_mul_right ap).strictMono a1
  have ac : a*a<cap := by
    change a*a<a*(a*ω)
    apply (mul_lt_mul_iff_right₀ ap).2
    simpa only [mul_one] using (Ordinal.isNormal_mul_right ap).strictMono one_lt_omega0
  have l : s.stack.base<s.x := by rw [t,x]; exact a2.trans ac
  have N : ¬ IsEps s.x := by
    intro ep
    have J : a+(a+1)=cap := (isNormal_opow one_lt_omega0).strictMono.injective
      (E.trans (show ω^cap=cap from x ▸ ep).symm)
    have B : a+a+1<a*((3:O)) := by
      rw [show (3:O)=2+1 by norm_num,mul_add_one,Ordinal.mul_two]
      exact (add_lt_add_iff_left _).2 a1
    have T : a*3<a*a := (Ordinal.isNormal_mul_right ap).strictMono
      ((natCast_lt_omega0 3).trans_le (omega0_le_of_opow_self e))
    exact ((by simpa only [add_assoc] using B.trans (T.trans ac) : a+(a+1)<cap)).ne J
  have C : log ω (s.x/s.stack.base)=a+1 := by
    rw [x,t,show cap=a*(a*ω) from rfl,Ordinal.mul_div_cancel _ ap.ne',
      ←show (ω:O)^(a+1)=a*ω by rw [opow_add_one,e],log_opow one_lt_omega0]
  have ev : eval [a]=a := by
    have z := upsilonSeg_eq_zero_iff.2 (ai.trans_eq upsilon_one.symm)
    have T : tsExt a=tsBase 1 a := by
      simpa [segPrefix,upsilon_zero] using tsExt_eq_base z (Or.inl rfl)
    exact (T.trans limit_ts_base) ▸ (Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ (epsP₁₉ e)
  have G := kappaDepth_log s P l N
  dsimp only at G
  rw [G]
  have F := local_base_plus_one e ev
    (s.cut _ (current_quotient_guard
      (reference_policy s.stack.bases (s.stack.bases_E s.legal))
      (s.stack.baseE s.legal) (s.stack.countable_base s.legal) l s.inside P N).1) rfl C
  rw [F]
  have K : principalκ s=cap := by
    change localKappaPrincipal 0 0 [a] cap=cap
    have cut : kappaCut 0 0 [a] cap=[a] := by
      have H : a<cap := a2.trans ac
      simp [kappaCut,segPrefix,evalLast,H]
    have mp : IsMultPrincipal (ω:O) := by
      refine ⟨?_,one_lt_omega0⟩
      simpa only [opow_zero,opow_one] using (isPrincipal_mul_omega0_opow_opow (0:O))
    have MNF : mnfFactors cap=[a,a,ω] := by
      apply mnf_unique (mnf_normal _)
      · refine ⟨by simp [show (ω:O)≤a from omega0_le_of_opow_self e],?_⟩
        intro y hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl|rfl|rfl
        · exact ⟨epsMult₁₉ e,epsP₁₉ e⟩
        · exact ⟨epsMult₁₉ e,epsP₁₉ e⟩
        · exact ⟨mp,⟨isPrincipal_add_omega0,omega0_pos.ne'⟩⟩
      · simpa [cap] using mnf_prod (show IsAddPrincipal cap from x ▸ P)
    unfold localKappaPrincipal
    rw [cut]
    simp [mnfHead,mnfTail,MNF,evalLast,ev,cap]
  rw [K]
  simp [Pair.total,a]

set_option pp.fullNames true in
#print axioms limit_lambda_arithmetic_pair


theorem ternary_limit_arith_paper_wall_exact {R : Rows}
    (hR : presents (·≤2) false R) :
    let a := τ
    let lcap := lambdaOp stdΩ (baseΩ a) a
    a + (coreOps.nu [a] (muBase 1 a) + ((corePair [a] lcap).1+(corePair [a] lcap).2)) =
      a^ω+a*(a*ω+1)+1 := by
  change τ+(coreOps.nu [τ] (muBase 1 τ) + ((corePair [τ] (lambdaOp stdΩ (baseΩ τ) τ)).1+
    (corePair [τ] (lambdaOp stdΩ (baseΩ τ) τ)).2))=_
  rw [ternary_limit_wilken_mu,limit_arith_terminal_nu,ternary_limit_lambda_exact,
    limit_lambda_arithmetic_pair hR,mul_add,mul_one]
  have e := RnTernaryVeblen.omega0_opow_phiOmega00
  have ap := zero_lt_one.trans (one_lt_of_eps e)
  have lt : τ<τ^ω := by
    simpa only [opow_one] using (opow_lt_opow_iff_right (one_lt_of_eps e)).2 one_lt_omega0
  have P : IsPrincipal (·+·) (τ^ω) := by
    rw [←show (ω:O)^(τ*ω)=τ^ω by rw [opow_mul,e]]
    exact isPrincipal_add_omega0_opow _
  rw [←add_assoc,P.add_eq_right lt]
  simp only [add_assoc]

theorem ternary_limit_mu_eq_of_paper_wall {R : Rows}
    (hR : presents (·≤2) false R)
    (W : let a := τ
         let lcap := lambdaOp stdΩ (baseΩ a) a
         lhVal a=a + (coreOps.nu [a] (muBase 1 a) + ((corePair [a] lcap).1+(corePair [a] lcap).2))) :
    muVal R τ=muBase 1 τ := by
  let a := τ
  have e := RnTernaryVeblen.omega0_opow_phiOmega00
  have ap := zero_lt_one.trans (one_lt_of_eps e)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
    RnTernaryVeblen.phiOmega00_le_valueIndex_chain2 e
  have aA := RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
  have E : (ω:O)^(a*ω)=a^ω := by rw [opow_mul,e]
  have M : a^ω=muBase 1 a := ternary_limit_wilken_mu.symm
  have top : lhVal a=a^ω+a*(a*ω+1)+1 :=
    W.trans (ternary_limit_arith_paper_wall_exact hR)
  have A : (ω:O)^(a*ω)≤muVal R a := by
    by_contra! small
    have H := native_wall_below_unadmitted_power hR aA e le_rfl small
    have V : a*a^ω=a^ω := by
      rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
    rw [K,E,V] at H
    exact H.not_ge (top.symm ▸ le_self_add.trans le_self_add)
  apply ternary_limit_exact_if_carry_and_wall_gap hR ((E.trans M).symm.trans_le A)
  have n := nuVal_power_exact_through_first_cycles hR aA e le_rfl
    (mul_pos ap omega0_pos) A
  have V : a*a^ω=a^ω := by
    rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
  rw [E,K,V] at n
  change lhVal a<cutGrid R a (muBase 1 a) (a*ω+2)
  rw [←M,cutGrid,n,K,top]
  have H : a*(a*ω+1)+1<a*(a*ω+2) := by
    have U : a*ω+2=(a*ω+1)+1 := by rw [add_assoc,one_add_one_eq_two]
    rw [U,show a*((a*ω+1)+1)=a*(a*ω+1)+a from mul_add_one _ _]
    exact (add_lt_add_iff_left _).2 (one_lt_of_eps e)
  rw [add_assoc]
  exact (add_lt_add_iff_left _).2 H

set_option pp.fullNames true in
#print axioms ternary_limit_arith_paper_wall_exact
set_option pp.fullNames true in
#print axioms ternary_limit_mu_eq_of_paper_wall

end LogicUnity.CrossRepo.DotWilkenBridgePaperWall
