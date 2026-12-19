import LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimit
import LogicUnity.CrossRepo.DotWilkenHeightCycleLimitNative

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimitRoof
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeMarkedNativeCut
open DotWilkenBridgeTernaryLimit

/-- At the first cycle-limit power, the wall of the native row-one component
contains the second grid after the limit exactly on strict μ-overshoot. -/
theorem first_cycle_limit_strict_gate {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) (hμ : (ω:O)^(a*ω)≤muVal R a) :
    let q := a*ω
    let ξ : O := ω^q
    ξ<muVal R a ↔ cutGrid R a ξ (q+2)≤lhVal a := by
  intro q ξ
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  let v := nuVal R a ξ
  let k := kappaVal R a
  constructor
  · intro nt
    have C := powerCap_cycle_limit_exact hR aA ep nt
    have I : powerWidthIdx R a q=q+2 := mul_left_cancel₀ ap.ne' C
    have Y := nuWidth_endpoint hR aA ep nt
    rw [←powerWidthIdx_mul hR aA ep nt,I] at Y
    exact Y.trans_le (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt nt)).1.2
  · intro H
    by_contra! nt
    have t : ξ=muVal R a := hμ.antisymm nt
    have P := (terminalCap_cycle_limit_exact_bounds hR aA ep t).2
    have V : liftChart R a v (a*(q+2))=cutGrid R a ξ (q+2) := by
      rw [←add_zero (a*(q+2)),lift_mul_add ap,kappaVal_zero hR,add_zero,cutGrid]
    have C := (chart_adjunction hR aA ep
      (nuVal_mem_nuSet hR a1 aA ai hμ).1.2).1 (V.symm ▸ H)
    exact P.not_ge C

theorem ternary_limit_exact_if_carry_and_wall_gap {R : Rows}
    (hR : presents (·≤2) false R)
    (lo : muBase 1 τ≤muVal R τ)
    (wall : lhVal τ<cutGrid R τ (muBase 1 τ) (τ*ω+2)) :
    muVal R τ=muBase 1 τ := by
  have ep := RnTernaryVeblen.omega0_opow_phiOmega00
  have E : (ω:O)^(τ*ω)=muBase 1 τ :=
    (opow_mul _ _ _).trans ((congrArg (·^ω) ep).trans ternary_limit_wilken_mu.symm)
  refine le_antisymm ?_ lo
  by_contra! ht
  have H := (first_cycle_limit_strict_gate hR RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
      ep (E.symm ▸ lo)).1 (E.symm ▸ ht)
  rw [E] at H
  exact wall.not_ge H

set_option pp.fullNames true in
#print axioms first_cycle_limit_strict_gate
set_option pp.fullNames true in
#print axioms ternary_limit_exact_if_carry_and_wall_gap
end LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimitRoof
