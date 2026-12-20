import LogicUnity.CrossRepo.DotWilkenBridgeRestartCofinalDisagreement
import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
import LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitAssembly
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeRestartStrictArithWall
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenBridgeSecondTowerTheta (point point_lt_BHO point_lt_smallVeblen)
open DotWilkenBridgeFirstRestartUpper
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

theorem repaired_wall_strict_below_cycle_roof {b : O}
    (E : IsEps b) (B : b<point) (J : muBase 1 b<b^ω) :
    (trackingPair [] b).total<b^ω := by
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
  have abs' : b*d=d := by
    change b*b^ω=b^ω
    rw [←show b^((1:O)+ω)=b*b^ω by rw [opow_add,opow_one],one_add_omega0]
  have nu_le : b*u≤d := (mul_le_mul_right uD b).trans_eq abs'
  have U : b*u<d := (mul_lt_mul_of_pos_left J bp).trans_eq abs'
  rw [global_epsilon_wall_formula E bI u1,first_sector_epsilon_grid_identity E bh.le,N,
    show lambdaOp stdΩ (baseΩ b) b=c from rfl,P]
  exact dP.1 bD (dP.1 U T)

open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly

theorem strict_mu_shortfall_forces_successor_kappa_shortfall {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (E : IsEps a) (B : a<point)
    (H : a<nativeChainIndex 1) (M : muVal R a=a^ω) (Q : muBase 1 a<muVal R a) :
    fixedOps.kappa [] (a+1)<kappaVal R (a+1) := by
  have aA := H.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR H.le E
  have J : idx a≤muVal R a := by rw [idx_power E,M]
  have N := nu_limit_power hR aA E K J
  have U : a^ω≤lhVal a := by
    rw [←N]
    exact (nuVal_mem_nuSet hR (one_lt_of_eps E) aA ⟨(one_lt_of_eps E).pos,fun x X=>(epsP₁₉ E).1.add_eq_right X⟩ J).1.2
  have HH := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
  have HL : IsSuccLimit (nativeChainIndex 1) :=
    HH ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (one_lt_of_eps HH).pos
  have a1A : a+1<A := (HL.add_one_lt H).trans (nativeChainIndex_lt_A 1)
  have ac : a+1<(ω₁:O) := by
    have I : a < infOp 1 := eps_first_sector_bho_inf (B.trans point_lt_BHO).le
    have JJ := opow_infOp (.inl rfl : IsE1 (1:O))
    have LL : IsSuccLimit (infOp (1:O)) :=
      JJ ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (one_lt_of_eps JJ).pos
    exact (LL.add_one_lt I).trans
      (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  rw [Wilken2021W208NonmaximalEnvelope.public_kappa_successor_exact (x:=a)
    (one_lt_of_eps E).pos.ne' (.inl ⟨rfl,ac⟩),kappaVal_succ hR a1A]
  exact (Order.add_one_le_of_lt ((repaired_wall_strict_below_cycle_roof E B
    (Q.trans_eq M)).trans_le U)).trans_lt (lt_add_one _)


open DotWilkenBridgeRestartCofinalDisagreement

theorem early_restart_forces_cofinally_strict_successor_kappa {R : Rows}
    (hR : presents (·≤2) false R) (B : FirstChartBeyondCycle R < point) :
    ∀ z < FirstChartBeyondCycle R, ∃ a,z<a ∧ a<FirstChartBeyondCycle R ∧ IsEps a ∧
      muVal R a=a^ω ∧ fixedOps.kappa [] (a+1)<kappaVal R (a+1) := by
  intro z Z
  obtain ⟨a,za,ab,E,M,U⟩ := hypothetical_early_restart_has_cofinal_disagreement hR B z Z
  refine ⟨a,za,ab,E,M,U.elim (fun Q=>?_) id⟩
  exact strict_mu_shortfall_forces_successor_kappa_shortfall hR E (ab.trans B)
    (ab.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)) M Q

/-- Only a final interval of genuine native cycle-limit hosts needs a
one-sided comparison; no comparison at the speculative restart itself. -/
theorem first_restart_eq_of_eventual_cycle_host_successor_kappa {R : Rows}
    (hR : presents (·≤2) false R)
    (H : ∃ z < FirstChartBeyondCycle R,∀ a,z<a → a<FirstChartBeyondCycle R → IsEps a →
      muVal R a=a^ω → kappaVal R (a+1)≤fixedOps.kappa [] (a+1)) :
    FirstChartBeyondCycle R=point := by
  refine (first_native_restart_le_point hR).antisymm (le_of_not_gt fun B=>?_)
  obtain ⟨z,Z,T⟩ := H
  obtain ⟨a,za,ab,E,M,C⟩ := early_restart_forces_cofinally_strict_successor_kappa hR B z Z
  exact C.not_ge (T a za ab E M)

#print axioms repaired_wall_strict_below_cycle_roof
#print axioms strict_mu_shortfall_forces_successor_kappa_shortfall
#print axioms early_restart_forces_cofinally_strict_successor_kappa
#print axioms first_restart_eq_of_eventual_cycle_host_successor_kappa
end
end LogicUnity.CrossRepo.DotWilkenBridgeRestartStrictArithWall
