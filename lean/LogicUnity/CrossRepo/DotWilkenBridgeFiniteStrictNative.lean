import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictPlant

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictNative
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeFiniteStrictIndex DotWilkenBridgeFiniteStrictWall
open DotWilkenBridgeFiniteStrictAdvance DotWilkenBridgeFiniteStrictPlant
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily DotWilkenBridgeWideRestartSeed
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2300000

def finiteStrict (n : Nat) : O := deriv G (n:O)

theorem finiteStrict_zero : finiteStrict 0=point := rfl

theorem finiteStrict_strictMono : StrictMono finiteStrict := fun i j H=>
  (isNormal_deriv G).strictMono (by exact_mod_cast H)

theorem finiteStrict_fixed (n : Nat) : G (finiteStrict n)=finiteStrict n := deriv_fp G_normal n

theorem finiteStrict_eps (n : Nat) : IsEps (finiteStrict n) := finiteStrict_fixed n ▸ G_eps (finiteStrict n)

structure NativeStrictData (R : Rows) (n : Nat) where
  below : finiteStrict n<nativeChainIndex 1
  strict : (finiteStrict n)^ω<muVal R (finiteStrict n)
  seed : WideSeed R (finiteStrict n)
  anchor : RestartAnchor R (finiteStrict n)
  mu : let a := finiteStrict n; muVal R a=(ω:O)^(a*ω+1)
  wall : let a := finiteStrict n; lhVal a=a^ω*ω+a*(a*ω+2)

theorem native_finite_strict_data {R : Rows} (hR : presents (·≤2) false R) :
    ∀ n,Nonempty (NativeStrictData R n) := by
  intro n
  induction n with
  | zero =>
    have B := firstChartBeyondCycle_lt_nativeChainIndex_one hR
    have Eq := DotWilkenBridgeTransfiniteOrdinaryAdvance.first_strict_native_restart_eq_arithmetic hR
    have S := (firstChartBeyondCycle_spec hR).1.2.2
    have M := (firstChartBeyondCycle_muVal_eq hR).1
    have W := first_native_restart_wall_closed_form hR
    dsimp only at M W
    rw [Eq] at B S M W
    rw [opow_mul,point_eps] at S
    obtain ⟨Q⟩ := initial_restart_anchor hR
    obtain ⟨P⟩ := physical_seed_at_first_restart_below_three_chain hR
    exact ⟨⟨B,S,P,Q,M,W⟩⟩
  | succ n IH =>
    obtain ⟨C⟩ := IH
    have M : IsLeast {b : O | NextStrictAfter R (finiteStrict n) b} (finiteStrict (n+1)) := by
      simpa only [finiteStrict,Nat.cast_succ] using
        native_next_strict_after_derivative hR C.below C.strict ⟨C.seed⟩ ⟨C.anchor⟩
    have H := next_strict_below_first_three_chain hR M
    obtain ⟨Q,P⟩ := plant_next_strict_with_cofinal_wide_seed hR M (finiteStrict_fixed n) C.strict ⟨C.seed⟩ C.anchor
    obtain ⟨U,W⟩ := next_strict_native_wall_exact hR M
    let a := finiteStrict (n+1)
    have E : IsEps a := finiteStrict_eps _
    have aA := H.trans (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR H.le E
    have N := native_first_restart_grid_start hR aA E U.ge
    rw [N,K,opow_add_one,opow_mul,E,←mul_assoc,
      ←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0] at W
    exact ⟨⟨H,M.1.2.2,P,Q,U,W⟩⟩

theorem native_consecutive_finite_strict {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    IsLeast {b : O | NextStrictAfter R (finiteStrict n) b} (finiteStrict (n+1)) := by
  obtain ⟨C⟩ := native_finite_strict_data hR n
  simpa only [finiteStrict,Nat.cast_succ] using
    native_next_strict_after_derivative hR C.below C.strict ⟨C.seed⟩ ⟨C.anchor⟩

#print axioms native_finite_strict_data
#print axioms native_consecutive_finite_strict
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictNative
