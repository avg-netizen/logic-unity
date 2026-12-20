import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
import LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope
import LogicUnity.CrossRepo.DotWilkenBridgeNativeRestartGrid
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeRestartSingleEdge
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenBridgeSecondTowerTheta (point point_lt_BHO point_lt_smallVeblen)
open DotWilkenBridgeFirstRestartUpper DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeLowKappaLinear (singletonScope singleton_scope_mu primaryBlock)
open DotWilkenBridgeGlobalWall
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open RnKappaRecursion RnCarlsonRow2Recurrence RnKappaIndex DotWilkenHeight
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2700000

theorem earlier_repaired_wall_below_first_restart_edge {b : O}
    (E : IsEps b) (B : b<point) :
    (trackingPair [] b).total<b^ω*ω := by
  let d := b^ω
  let L := stdLadder
  let M := baseLadder (.inr E)
  have b1 := one_lt_of_eps E
  have bp := b1.pos
  have bh : b<towerID 1 := B.trans point_lt_BHO
  have bI : b < infOp 1 := eps_first_sector_bho_inf bh.le
  have bD : b<d := by
    calc
      b=b^((1:O)) := (opow_one b).symm
      _<b^ω := (isNormal_opow b1).strictMono one_lt_omega0
  have dp : 0<d := opow_pos _ bp
  have dEq : (ω:O)^(b*ω)=d := by rw [opow_mul,E]
  have dP : IsAddPrincipal d := dEq ▸ ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩
  have dh : d<nextEps b := by
    have ad := lt_nextEps b
    have e := nextEps_isEps b
    rw [←dEq]
    exact ((isNormal_opow one_lt_omega0).strictMono
      ((epsMult₁₉ e).1 ad ((omega0_le_of_opow_self E).trans_lt ad))).trans_eq e
  have θ := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) b1.le bI
  rw [baseΩ_one] at θ
  have nz := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E b1
    (by simpa only [baseΩ_one] using θ)
  rw [baseΩ_one] at nz
  let u := muBase 1 b
  have me : muOp stdΩ (baseΩ b) b=u := by simp only [u,muBase,baseΩ_one]
  have uD : u≤d := earlier_arithmetic_does_not_restart E B
  have u1 : 1<u := me ▸ one_lt_muOp L M (baseΩ_zero b) θ nz
  have up := u1.pos
  have logle : logend u≤b*ω := by
    apply (opow_le_opow_iff_right one_lt_omega0).1
    exact (((opow_logend up.ne').trans_le (tEnd_le up.ne')).trans uD).trans_eq dEq.symm
  have ρ : rhoOp (baseΩ b) u≤b*(b*ω) := by
    have R := lemma_3_12 (Ω:=baseΩ b) u
    rw [baseΩ_zero] at R
    exact R.trans (mul_le_mul_right logle b)
  have ζ : zetaDeg stdΩ b<b := (zetaDeg_le_argE b).trans_lt (argE_lt_self L θ)
  let c := lambdaOp stdΩ (baseΩ b) b
  have cEq : c=rhoOp (baseΩ b) u+zetaDeg stdΩ b :=
    ((lemma_3_14a L M (baseΩ_zero b) θ nz).2).trans (by rw [me])
  have bl : ω<b := by
    have T := (isNormal_opow one_lt_omega0).strictMono b1
    rwa [opow_one,E] at T
  have bω1 : b*ω+1<b*b := by
    calc
      b*ω+1<b*ω+b := (add_lt_add_iff_left _).2 b1
      _=b*(ω+1) := (mul_add_one _ _).symm
      _≤b*b := mul_le_mul_right ((E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow bp : IsSuccLimit b).add_one_lt bl).le _
  have cD : c<d := by
    rw [cEq]
    have R := add_le_add ρ ζ.le
    have T : b*(b*ω)+b<b^(3:O) := by
      rw [←mul_add_one]
      have K := mul_lt_mul_of_pos_left bω1 bp
      rw [show b^(3:O)=b*(b*b) by
        rw [show (3:O)=2+1 by norm_num,opow_add,opow_one,show (2:O)=1+1 by norm_num,
          opow_add,opow_one,mul_assoc]]
      exact K
    exact R.trans_lt (T.trans ((isNormal_opow b1).strictMono
      (by simpa only [Nat.cast_ofNat] using natCast_lt_omega0 3)))
  let S := singletonScope b E bI
  have C : S.stack.cap=c := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ b) b=c
    rw [DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one]
  let s : State primaryBlock := ⟨S.stack,c,S.legal,C.ge,by
    change c < infOp b
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E b1 bI⟩
  have P := tracking_pair_from_state s (by change [b]≠[]; simp)
  change trackingPair [b] c=localCountableFix s at P
  have T := local_singleton_total_before_next_epsilon rfl rfl E bh.le bD dP dh.le s rfl cD
  have N := repaired_principal_nu_next_epsilon E bh.le (muBase_principal 1 b) u1 le_rfl
    (uD.trans dh.le) S (singleton_scope_mu E bI)
  have abs : b+d=d := dP.1.add_eq_right bD
  have abs' : b*d=d := by
    change b*b^ω=b^ω
    rw [←show b^((1:O)+ω)=b*b^ω by rw [opow_add,opow_one],one_add_omega0]
  have nu_le : b*u≤d := (mul_le_mul_right uD b).trans_eq abs'
  have W : (trackingPair [] b).total<d*2 := by
    rw [global_epsilon_wall_formula E bI u1,first_sector_epsilon_grid_identity E bh.le,N,
      show lambdaOp stdΩ (baseΩ b) b=c from rfl,P,←add_assoc,Ordinal.mul_two]
    calc
      (b+b*u)+(localCountableFix s).total ≤ d+(localCountableFix s).total :=
        add_le_add_left ((add_le_add_right nu_le b).trans_eq abs) _
      _ < d+d := (add_lt_add_iff_left d).2 T
  exact W.trans ((Ordinal.isNormal_mul_right dp).strictMono
    (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))

theorem earlier_native_restart_forces_single_edge_gap {R : Rows}
    (hR : presents (·≤2) false R) (B : FirstChartBeyondCycle R<point) :
    let b := FirstChartBeyondCycle R
    R 1 b (b^ω*ω) ∧ (trackingPair [] b).total < b^ω*ω := by
  let b := FirstChartBeyondCycle R
  have E := (firstChartBeyondCycle_spec hR).1.2.1
  have bA := (firstChartBeyondCycle_spec hR).1.1
  have H : b^ω*ω≤lhVal b := by
    have V : lhVal b=b^ω*ω+b*(b*ω+2) := first_native_restart_wall_closed_form hR
    rw [V]
    exact le_self_add
  have K : kappaVal R b=b := (firstChartBeyondCycle_is_native_wall hR).1
  have W := (kappaVal_spec hR bA).2.1.1
  rw [K] at W
  have Q : b≤b^ω*ω := ((Ordinal.le_mul_left b (opow_pos ω (one_lt_of_eps E).pos)).trans_eq
    (show b*b^ω=b^ω from by rw [←show b^((1:O)+ω)=b*b^ω by rw [opow_add,opow_one],one_add_omega0])).trans
      (Ordinal.le_mul_left _ omega0_pos)
  exact ⟨(laws hR).between W Q H,earlier_repaired_wall_below_first_restart_edge E B⟩

theorem native_restart_iff_single_edge {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a) :
    a^ω<muVal R a ↔ R 1 a (a^ω*ω) := by
  let d := a^ω
  have a1 := one_lt_of_eps E
  have a0 := a1.pos
  have dP := opow_pos ω a0
  have ae : (ω:O)<a := by
    have T := (isNormal_opow one_lt_omega0).strictMono a1
    rwa [opow_one,E] at T
  have dEq : (ω:O)^(a*ω)=d := by rw [opow_mul,E]
  have abs : a*d=d := by
    change a*a^ω=a^ω
    rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
  obtain ⟨η,η0,J⟩ := muVal_exists_opow hR aA E
  constructor
  · intro H
    have L : a*ω<η := (opow_lt_opow_iff_right one_lt_omega0).1 (dEq.trans_lt (H.trans_eq J))
    have M : (ω:O)^(a*ω+1)≤muVal R a :=
      ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt L)).trans_eq J.symm
    have V := native_first_restart_grid_start hR aA E M
    rw [K,opow_add_one,dEq,←mul_assoc,abs] at V
    obtain ⟨z,az⟩ := DotAnswerCoreWall.admissible_epsilon E
    have B := (nuVal_mem_nuSet hR z aA az M).1
    rw [opow_add_one,dEq,V] at B
    have B1 : a≤d*ω := K ▸ B.1
    have R := (kappaVal_spec hR aA).2.1.1
    rw [K] at R
    exact (laws hR).between R B1 B.2
  · intro edge
    by_contra! H
    have L : η≤a*ω := (opow_le_opow_iff_right one_lt_omega0).1
      (J.symm.trans_le (H.trans_eq dEq.symm))
    let v := nuVal R a (muVal R a)
    have V := DotWilkenBridgeHighStarts.nuVal_power_exact_through_first_cycles hR
      aA E L η0 J.ge
    rw [←J,K] at V
    have Vb : v≤d := ((show v=a*muVal R a from V).trans_le (mul_le_mul_right H a)).trans_eq abs
    let c := a*(a*ω+2)
    have C : terminalCap R a η<c := by
      rcases L.lt_or_eq with N|N
      · exact (terminalCap_first_cycles hR aA E N J.symm).trans_le
          (mul_le_mul_right (add_le_add_left N.le 2) a)
      · rw [N]
        exact (terminalCap_cycle_limit_exact_bounds hR aA E (N ▸ J.symm)).2
    obtain ⟨z,az⟩ := DotAnswerCoreWall.admissible_epsilon E
    have vL := (nuVal_mem_nuSet hR z aA az (show muVal R a≤muVal R a from le_rfl)).1.2
    have Cl : liftChart R a v c=v+c := by
      conv_lhs => rw [show c=a*(a*ω+2)+0 from (add_zero c).symm]
      rw [lift_mul_add a0,kappaVal_zero hR,add_zero,K]
    have W : lhVal a<v+c := by
      rw [←Cl]
      by_contra! N
      have B := (chart_adjunction hR aA E vL).1 N
      apply C.not_ge
      change c≤lowerChart R a (nuVal R a ((ω:O)^η)) (lhVal a)
      rw [←J]
      exact B
    have Aω : a*ω+2<a*a := by
      calc
        a*ω+2<a*ω+a := (add_lt_add_iff_left _).2
          (by simpa only [Nat.cast_two] using (natCast_lt_omega0 2).trans ae)
        _=a*(ω+1) := (mul_add_one _ _).symm
        _≤a*a := mul_le_mul_right ((E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow a0 : IsSuccLimit a).add_one_lt ae).le _
    have cD : c<d := by
      have P : a^(3:O)=a*(a*a) := by
        rw [show (3:O)=2+1 by norm_num,opow_add,opow_one,
          show (2:O)=1+1 by norm_num,opow_add,opow_one,mul_assoc]
      exact ((mul_lt_mul_of_pos_left Aω a0).trans_eq P.symm).trans
        ((isNormal_opow a1).strictMono (by simpa only [Nat.cast_ofNat] using natCast_lt_omega0 3))
    have W' : lhVal a<d*ω := W.trans (((add_le_add_left Vb c).trans_lt
      ((add_lt_add_iff_left d).2 cD)).trans_le (by
        rw [←Ordinal.mul_two]
        exact mul_le_mul_right (by simpa only [Nat.cast_two] using (natCast_lt_omega0 2).le) d))
    have RR : R 1 (kappaVal R a) (d*ω) := K.symm ▸ edge
    exact W'.not_ge ((kappaVal_spec hR aA).2.1.2 RR)

theorem first_restart_match_iff_no_earlier_single_edge {R : Rows}
    (hR : presents (·≤2) false R) :
    FirstChartBeyondCycle R=point ↔ ∀ b<point, IsEps b → ¬ R 1 b (b^ω*ω) := by
  constructor
  · intro J b B E H
    have L : b<FirstChartBeyondCycle R := B.trans_eq J.symm
    have N : b<nativeChainIndex 1 := L.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
    have bA := N.trans (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR N.le E
    have T := (native_restart_iff_single_edge hR bA E K).2 H
    have Q : (ω:O)^(b*ω)=b^ω := by rw [opow_mul,E]
    exact L.not_ge ((firstChartBeyondCycle_spec hR).2 ⟨bA,E,Q.trans_lt T⟩)
  · intro H
    rcases (first_native_restart_le_point hR).lt_or_eq with B|B
    · exact ((H _ B (firstChartBeyondCycle_spec hR).1.2.1)
        (earlier_native_restart_forces_single_edge_gap hR B).1).elim
    · exact B

theorem earlier_native_restart_forces_successor_kappa_gap {R : Rows}
    (hR : presents (·≤2) false R) (B : FirstChartBeyondCycle R<point) :
    let b := FirstChartBeyondCycle R
    fixedOps.kappa [] (b+1)<kappaVal R (b+1) := by
  let b := FirstChartBeyondCycle R
  have E := (firstChartBeyondCycle_spec hR).1.2.1
  have bA := (firstChartBeyondCycle_spec hR).1.1
  have b1A : b+1<A := by
    have N := (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
    have He := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
    have S : IsSuccLimit (nativeChainIndex 1) := He ▸
      RnCarlsonRecurrence.isSuccLimit_omega0_opow (one_lt_of_eps He).pos
    exact (S.add_one_lt N).trans (nativeChainIndex_lt_A 1)
  have bc : b+1<(ω₁:O) := by
    have I : b < infOp 1 := eps_first_sector_bho_inf (B.trans point_lt_BHO).le
    have Q := opow_infOp (.inl rfl : IsE1 (1:O))
    have L : IsSuccLimit (infOp (1:O)) := Q ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (one_lt_of_eps Q).pos
    exact (L.add_one_lt I).trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  obtain ⟨edge,W⟩ := earlier_native_restart_forces_single_edge_gap hR B
  have K : kappaVal R b=b := (firstChartBeyondCycle_is_native_wall hR).1
  have RR : R 1 (kappaVal R b) (b^ω*ω) := K.symm ▸ edge
  have V := (kappaVal_spec hR bA).2.1.2 RR
  change fixedOps.kappa [] (b+1)<kappaVal R (b+1)
  rw [Wilken2021W208NonmaximalEnvelope.public_kappa_successor_exact (x:=b)
    (one_lt_of_eps E).pos.ne' (.inl ⟨rfl,bc⟩),kappaVal_succ hR b1A]
  exact (Order.add_one_le_of_lt (W.trans_le V)).trans_lt (lt_add_one _)

#print axioms native_restart_iff_single_edge
#print axioms first_restart_match_iff_no_earlier_single_edge
#print axioms earlier_native_restart_forces_successor_kappa_gap

#print axioms earlier_repaired_wall_below_first_restart_edge
#print axioms earlier_native_restart_forces_single_edge_gap
end
end LogicUnity.CrossRepo.DotWilkenBridgeRestartSingleEdge

