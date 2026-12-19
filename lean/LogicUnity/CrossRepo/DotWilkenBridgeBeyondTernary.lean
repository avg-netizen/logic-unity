import LogicUnity.CrossRepo.DotWilkenBridgeRawTopComparison
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryCutoffExact

namespace LogicUnity.CrossRepo.DotWilkenBridgeBeyondTernary
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgeFirstHostFanSupremum DotWilkenBridgePairedCofinality
open DotWilkenBridgePairedFanLandmarks DotWilkenBridgeExactRelativeGridFan
open DotWilkenBridgeTernaryCutoffExact DotWilkenBridgeTernaryLimit
open RnTernaryVeblen (sec phiOmega00)
open HeightStopsTerminalCaps (nextEps nextEps_le_of_lt_eps)
noncomputable section

private theorem first_nested_jump {a : O} (E : IsEps a) :
    a*ω<(ω:O)^rootPower a 1 := by
  have a1 := one_lt_of_eps E
  have a0 := a1.pos
  have F : a+1<a*a := by
    calc
      a+1<a+a := (add_lt_add_iff_left a).2 a1
      _=a*(1+1) := by rw [mul_add,mul_one]
      _≤a*a := mul_le_mul_right (by
        have H := ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)).le
        simpa only [Nat.cast_two,one_add_one_eq_two] using H) a
  have P : rootPower a 1=a*a := by
    change a*(ω:O)^a=a*a
    rw [show (ω:O)^a=a from E]
  rw [P,←show (ω:O)^(a+1)=a*ω by rw [opow_add_one,show (ω:O)^a=a from E]]
  exact (isNormal_opow one_lt_omega0).strictMono F

theorem second_native_landmark_strictly_beyond_ternary {R : Rows}
    (hR : presents (·≤2) false R) : phiOmega00<nBase R 1 := by
  let a := nBase R 1
  have M := minimum_fan_host hR 2
  have E : IsEps a := M.1.1.2.1
  have aA : a<A := M.1.1.1
  have Q : muVal R a=fanCut a 1 := (native_fan_minimum_cut_and_wall hR 1).1
  have F : phiOmega00≤a := by
    rw [←sup_positive_sections_exact]
    apply Ordinal.iSup_le
    intro n
    apply section_le_of_native_power hR aA E
    rw [Q]
    apply (isNormal_opow one_lt_omega0).monotone
    exact (mul_le_mul_right (natCast_lt_omega0 (n+1)).le a).trans
      ((first_nested_jump E).le.trans le_self_add)
  refine F.lt_of_ne ?_
  intro J
  have T : muVal R phiOmega00=fanCut phiOmega00 1 := J.symm ▸ Q
  rw [native_mu_matches_ternary_limit hR,ternary_limit_wilken_mu] at T
  let b := phiOmega00
  have B : IsEps b := RnTernaryVeblen.omega0_opow_phiOmega00
  have V : b^ω=(ω:O)^(b*ω) := by rw [opow_mul,show (ω:O)^b=b from B]
  have W : b^ω<fanCut b 1 := by
    rw [V,fanCut]
    exact (isNormal_opow one_lt_omega0).strictMono
      ((first_nested_jump B).trans (lt_add_one _))
  exact W.ne T

theorem all_higher_native_nested_landmarks_beyond_ternary {R : Rows}
    (hR : presents (·≤2) false R) {n : Nat} (N : 1≤n) : phiOmega00<nBase R n :=
  (second_native_landmark_strictly_beyond_ternary hR).trans_le ((nBase_strict hR).monotone N)

def afterTernary : Nat→O
  | 0 => phiOmega00
  | k+1 => nextEps (afterTernary k)

theorem no_higher_native_nested_landmark_in_finite_epsilon_tail {R : Rows}
    (hR : presents (·≤2) false R) {n : Nat} (N : 1≤n) (k : Nat) :
    afterTernary k<nBase R n := by
  let a := nBase R n
  have M := minimum_fan_host hR (n+1)
  have E : IsEps a := M.1.1.2.1
  have aA : a<A := M.1.1.1
  have L : (ω:O)<fanCut a n := by
    change (ω:O)<(ω:O)^((ω:O)^rootPower a n+1)
    nth_rw 1 [←opow_one (ω:O)]
    apply (isNormal_opow one_lt_omega0).strictMono
    have P : (1:O)≤(ω:O)^rootPower a n := one_le_iff_pos.2 (opow_pos _ omega0_pos)
    exact P.trans_lt (lt_add_one _)
  have Q : muVal R a=fanCut a n := (native_fan_minimum_cut_and_wall hR n).1
  induction k with
  | zero => exact all_higher_native_nested_landmarks_beyond_ternary hR N
  | succ k IH =>
    have le : nextEps (afterTernary k)≤a := nextEps_le_of_lt_eps IH E
    refine le.lt_of_ne ?_
    intro J
    have W : muVal R (nextEps (afterTernary k))=ω :=
      DotWilkenBridgeNativeMu.pureMu_eq_omega_at_nextEps hR (IH.trans aA)
    rw [J,Q] at W
    exact L.ne W.symm

theorem first_epsilon_limit_after_ternary_le_all_higher_native_landmarks {R : Rows}
    (hR : presents (·≤2) false R) {n : Nat} (N : 1≤n) :
    (⨆ k : Nat,afterTernary k)≤nBase R n :=
  Ordinal.iSup_le fun k=>(no_higher_native_nested_landmark_in_finite_epsilon_tail hR N k).le

#print axioms no_higher_native_nested_landmark_in_finite_epsilon_tail
#print axioms first_epsilon_limit_after_ternary_le_all_higher_native_landmarks

#print axioms second_native_landmark_strictly_beyond_ternary
#print axioms all_higher_native_nested_landmarks_beyond_ternary
end
end LogicUnity.CrossRepo.DotWilkenBridgeBeyondTernary

