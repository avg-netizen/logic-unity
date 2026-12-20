import LogicUnity.CrossRepo.DotWilkenBridgeTernaryCutoffExact
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteFanWall
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryRepairedWall
import LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteTernaryRepairedWalls
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeTernaryFinite
open DotWilkenBridgeTernaryNu (ternary_lambda_exact)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope singleton_square_kappa_depth)
open Wilken2021W211KappaPrincipalRays (public_same_principal_band_sum)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W87CheckedTrackingOperands (ValidKappa)
open Wilken2021W82CountableBlockKappaDepth
open RnTernaryVeblen
open DotWilkenBridgeTernaryCutoffExact DotWilkenBridgeFiniteFanMin
open DotWilkenBridgeFiniteFanWall
noncomputable section
set_option maxHeartbeats 1800000

theorem finite_ternary_repaired_lambda (n : ℕ) :
    let a := α n
    (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total=a*(a*((n+1:ℕ):O)+1) := by
  let a := α n
  let b := a*a
  let c := b*((n+1:ℕ):O)
  have E : IsEps a := finite_ternary_fixed n
  have H : a≤towerID 1 := (sec_lt_phiOmega00 (n+1)).le.trans
    DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le
  let S := singletonScope a E (eps_first_sector_bho_inf H)
  have C : S.stack.cap=c := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a=c
    rw [DotWilkenBridgeLowKappaLinear.primary_floor,baseΩ_one,ternary_lambda_exact,←mul_assoc]
  have ap := (one_lt_of_eps E).pos
  have bp : 0<b := mul_pos ap ap
  have P : IsAddPrincipal b := eval_mul_principal (epsP₁₉ E) (epsP₁₉ E)
  have cin : c < infOp a := by
    have I := lt_infOp (.inr E)
    have F := epsMult₁₉ (opow_infOp (.inr E))
    exact F.1 (F.1 I I) ((natCast_lt_omega0 _).trans
      ((omega0_le_of_opow_self E).trans_lt I))
  have cb : b≤c := by
    change b≤b*((n+1:ℕ):O)
    nth_rw 1 [←mul_one b]
    exact mul_le_mul_right (by exact_mod_cast Nat.succ_pos n) b
  have B := singleton_square_kappa_depth E H (show b≤S.stack.cap by rwa [C])
  have calcPair (j : ℕ) (J : j≤n) :
      trackingPair [a] (b*((j+1:ℕ):O))=(b*((j+1:ℕ):O),a) := by
    induction j with
    | zero => simpa using B
    | succ j IH =>
      have Cj : b*((j+1+1:ℕ):O)≤c := mul_le_mul_right
        (by exact_mod_cast Nat.succ_le_succ J) b
      have sum : b+b*((j+1:ℕ):O)=b*((j+1+1:ℕ):O) := by
        rw [←mul_one b, mul_one]
        calc
          _ = b*(1+((j+1:ℕ):O)) := by rw [mul_add,mul_one]
          _ = _ := by rw [←Nat.cast_one,←Nat.cast_add]; congr 2; omega
      have V : ValidKappa [a] (b+b*((j+1:ℕ):O)) := by
        apply Or.inr
        refine ⟨S,?_,Or.inl ⟨?_,?_⟩⟩
        · simp
        · change b+b*((j+1:ℕ):O)≤S.stack.cap
          rwa [sum,C]
        · exact (sum.trans_le Cj).trans_lt cin
      have ad : a+b*((j+1:ℕ):O)=b*((j+1:ℕ):O) := by
        have x : a<b := by simpa only [mul_one] using
          ((isNormal_mul_right ap).strictMono (one_lt_of_eps E) : a*1<a*a)
        have y := P.1.add_eq_right x
        rw [show j+1=1+j by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one,←add_assoc,y]
      have F := public_same_principal_band_sum P (mul_pos bp (by exact_mod_cast Nat.succ_pos j))
        (sum.trans_lt ((isNormal_mul_right bp).strictMono (natCast_lt_omega0 _))) V
      rw [←sum,F,B,IH ((Nat.le_succ j).trans J)]
      simp only [Pair.total]
      rw [add_assoc,ad]
  change (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total=_
  rw [ternary_lambda_exact,←mul_assoc,calcPair n le_rfl,mul_add,mul_one,mul_assoc]

theorem finite_ternary_full_repaired_comparison {R : Rows}
    (hR : presents (·≤2) false R) (n : ℕ) :
    let a := α n
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ ξ≤muVal R a,nuVal R a ξ=fixedOps.nu [a] ξ) ∧
      lhVal a=(trackingPair [] a).total := by
  let a := α n
  have E : IsEps a := finite_ternary_fixed n
  have lt : a<phiOmega00 := sec_lt_phiOmega00 (n+1)
  have H : a≤towerID 1 := lt.le.trans DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le
  have h := lt.trans_le phiOmega00_le_valueIndex_chain2
  have aA := h.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR h.le E
  have KF := first_sector_epsilon_grid_identity E H
  have M := native_mu_matches_finite_ternary_anchors hR n
  have N ξ (L : ξ≤muVal R a) := DotWilkenBridgeFullCommonNu.native_repaired_nu_entire_common_domain
    hR aA E H K ξ L (L.trans_eq M)
  obtain ⟨_,b,_,_,F⟩ := fanHost_exists hR (Nat.succ_pos n)
  have J : b=a := finite_fan_hosts_exact_sections hR F
  rw [J] at F
  obtain ⟨W,_⟩ := fanHost_explicit_native_wall hR (Nat.succ_pos n) F
  have P : (ω:O)^(a*((n+1:ℕ):O)+1)=muBase 1 a := by
    rw [opow_add_one,opow_mul,E,finite_ternary_wilken_mu]
  have a1 := one_lt_of_eps E
  have L : a<muBase 1 a := by
    rw [←P]
    apply E.symm.trans_lt
    apply (opow_lt_opow_iff_right one_lt_omega0).2
    exact lt_of_le_of_lt (by
      nth_rw 1 [←mul_one a]
      exact mul_le_mul_right (show (1:O)≤((n+1:ℕ):O) by exact_mod_cast Nat.succ_pos n) a) (lt_add_one _)
  have Q : a*((n+1:ℕ):O)+1≤a*ω := by
    have X : a*((n+1:ℕ):O)+1<a*((n+1+1:ℕ):O) := by
      rw [show ((n+1+1:ℕ):O)=((n+1:ℕ):O)+1 from Nat.cast_succ (n+1),mul_add_one]
      exact (add_lt_add_iff_left _).2 a1
    exact X.le.trans (mul_le_mul_right (natCast_lt_omega0 _).le a)
  have U := DotWilkenBridgeHighStarts.nuVal_power_exact_through_first_cycles hR aA E Q
    (lt_add_one _).pos (P.trans_le M.ge)
  rw [K,P,←M] at U
  have AS : a+a*muVal R a=a*muVal R a := by
    rw [←mul_one a, mul_one]
    calc
      _ = a*(1+muVal R a) := by rw [mul_add,mul_one]
      _ = _ := by
        have Y : (1:O)<(ω:O)^(a*((n+1:ℕ):O)+1) := (a1.trans L).trans_eq P.symm
        rw [M,←P,(isPrincipal_add_omega0_opow _).add_eq_right Y]
  refine ⟨K.trans KF.symm,M,N,?_⟩
  change lhVal a=(trackingPair [] a).total
  rw [DotWilkenBridgeGlobalWall.global_epsilon_wall_formula E (eps_first_sector_bho_inf H) (a1.trans L),
    KF,←M,←N _ le_rfl,U,←add_assoc,AS,finite_ternary_repaired_lambda]
  exact W

#print axioms finite_ternary_repaired_lambda
#print axioms finite_ternary_full_repaired_comparison
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteTernaryRepairedWalls
