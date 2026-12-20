import LogicUnity.CrossRepo.DotWilkenBridgeRestartStrictArithWall
import LogicUnity.CrossRepo.DotWilkenBridgeNativeBarTowerBounds
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleFromFiniteCarry
import LogicUnity.CrossRepo.DotWilkenBridgeHighStarts
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteCarryGapIfEarlyCycle

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeFiniteCycleWallBound
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence DotWilkenHeight
open DotWilkenBridgeHighStarts DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeCycleLimitAssembly DotWilkenBridgeNativeCycleFromFiniteCarry
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePureLimitTail
open DotWilkenBridgeEpsilonHullReach DotWilkenBridgePowerCapBaseChange
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open AnswerCoreFirstChainThreshold RelativeBelowEpsilonCaps RelativeKappaWallRecurrence
noncomputable section
set_option maxHeartbeats 2150000

private theorem cube_bound {a : O} (E : IsEps a) :
    a*(a*ω)+a<a^(3:O) ∧ IsAddPrincipal (a^(3:O)) ∧ a^(3:O)<nextEps a := by
  have a1 := one_lt_of_eps E
  have A := a1.pos
  have wa : (ω:O)<a := by
    have J := (isNormal_opow one_lt_omega0).strictMono a1
    rwa [opow_one,E] at J
  have lim : IsSuccLimit a := E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow A
  have C : a*ω+1<a*a := calc
    a*ω+1<a*ω+a := (add_lt_add_iff_left _).2 a1
    _=a*(ω+1) := (mul_add_one _ _).symm
    _≤a*a := mul_le_mul_right (lim.add_one_lt wa).le _
  have V : a^(3:O)=a*(a*a) := by
    rw [show (3:O)=2+1 by norm_num,opow_add,opow_one,show (2:O)=1+1 by norm_num,
      opow_add,opow_one,mul_assoc]
  have D : (ω:O)^(a*3)=a^(3:O) := by rw [opow_mul,E]
  have e := nextEps_isEps a
  have aq := lt_nextEps a
  have t3 : (3:O)<ω := by simpa only [Nat.cast_ofNat] using natCast_lt_omega0 3
  have tq : (3:O)<nextEps a := t3.trans_le (omega0_le_of_opow_self e)
  refine ⟨?_,D ▸ ⟨isPrincipal_add_omega0_opow _,opow_ne_zero _ omega0_pos.ne'⟩,?_⟩
  · rw [←mul_add_one,V]
    exact mul_lt_mul_of_pos_left C A
  · rw [←D]
    exact ((isNormal_opow one_lt_omega0).strictMono ((epsMult₁₉ e).1 aq tq)).trans_eq e

/-- The actual native terminal remainder is bounded by one fixed
finite power on the whole pre-cycle regime. -/
theorem native_terminal_before_cycle_below_cube {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (E : IsEps a)
    (K : kappaVal R a=a) (U : muVal R a<a^ω) :
    lhVal a<nuVal R a (muVal R a)+a^(3:O) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have p := a1.pos
  obtain ⟨T,D,DN⟩ := cube_bound E
  have Dadd := D.1
  have aD : a<a^(3:O) := (opow_one a).symm.trans_lt
    ((isNormal_opow a1).strictMono (by norm_num : (1:O)<3))
  obtain ⟨e,ep,H⟩ := muVal_exists_opow hR aA E
  have eA : e < a*ω := by
    apply (opow_lt_opow_iff_right one_lt_omega0).1
    rw [opow_mul,E,←H]
    exact U
  let v := nuVal R a (muVal R a)
  have V := (nuVal_mem_nuSet hR a1 aA ai le_rfl).1.2
  rcases Ordinal.zero_or_succ_or_isSuccLimit e with Z|⟨g,Z⟩|L
  · rw [Z,opow_zero] at H
    exact False.elim (one_lt_omega0.not_ge ((omega0_le_muVal hR aA E).trans_eq H))
  · subst e
    rw [Order.succ_eq_add_one] at H eA
    have J := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one g)).trans_eq H.symm
    obtain ⟨r,Z,T0⟩ := successor_power_terminal_residue hR aA E H.symm
    have W := powerWidthIdx_mul hR aA E J
    rw [K,←powerCap] at W
    rw [H.symm,←W] at T0
    rw [K] at Z
    have Q := powerCap_first_cycles hR aA E ((lt_add_one g).trans eA) J
    change lhVal a=v+powerCap R a g+r at T0
    rw [T0,Q,add_assoc]
    exact (add_lt_add_iff_left _).2 ((add_le_add (mul_le_mul_right eA.le a) Z.le).trans_lt T)
  · let w := relativeWallIndex a (a*e)
    have Wa : a*e<a^(3:O) := ((Ordinal.isNormal_mul_right p).strictMono eA).trans
      (le_self_add.trans_lt T)
    have EqD : (ω:O)^(a*3)=a^(3:O) := by rw [opow_mul,E]
    have W : w<a^(3:O) := (wall_below_principal E (Wa.trans_eq EqD.symm)
      (EqD.trans_le DN.le)).trans_eq EqD
    -- The terminal chart bound uses the relative wall at this cut.
    obtain ⟨u,U',_,B'⟩ := terminal_limit_root_wall hR aA E L H.symm
    rw [U'] at B'
    have J : w+a=a*(w/a+1) := by
      calc
        _=(a*(w/a)+w%a)+a := congrArg (·+a) (Ordinal.div_add_mod w a).symm
        _=_ := by rw [add_assoc,(principal_of_eps E).add_eq_right (Ordinal.mod_lt w p.ne'),mul_add_one]
    have Eq : liftChart R a v (w+a)=v+(w+a) := by
      rw [J,←add_zero (a*(w/a+1)),lift_mul_add p,kappaVal_zero hR,add_zero,K]
      simp only [add_zero]
    have G : lhVal a<v+(w+a) := by
      rw [←Eq]
      apply lt_of_not_ge
      intro F
      have F' := (chart_adjunction hR aA E V).1 F
      change w+a≤lowerChart R a v (lhVal a) at F'
      rw [show v=nuVal R a ((ω:O)^e) from congrArg (nuVal R a) H] at F'
      exact B'.not_ge F'
    exact G.trans ((add_lt_add_iff_left _).2 (Dadd W aD))

theorem native_wall_strictly_below_cycle_iff_mu_below_cycle {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (E : IsEps a)
    (K : kappaVal R a=a) :
    lhVal a < a^ω ↔ muVal R a<a^ω := by
  have a1 := one_lt_of_eps E
  constructor
  · intro W
    by_contra! H
    have D : idx a≤muVal R a := (idx_power E).trans_le H
    have V := (nuVal_mem_nuSet hR a1 aA (admissible_epsilon E).2 D).1.2
    rw [nu_limit_power hR aA E K D] at V
    exact W.not_ge V
  · intro H
    have C := native_terminal_before_cycle_below_cube hR aA E K H
    obtain ⟨η,ηp,J⟩ := muVal_exists_opow hR aA E
    have L : (ω:O)^η < idx a := J.symm.trans_lt (H.trans_eq (idx_power E).symm)
    have et : η ≤ a*ω := ((opow_lt_opow_iff_right one_lt_omega0).1 L).le
    have N := nuVal_power_exact_through_first_cycles hR aA E et ηp J.ge
    have V : nuVal R a (muVal R a)=a*muVal R a := by rwa [K,←J] at N
    have A : a*a^ω=a^ω := by
      rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
    have Q : nuVal R a (muVal R a)<a^ω := V.trans_lt
      ((mul_lt_mul_of_pos_left H a1.pos).trans_eq A)
    have D : a^(3:O)<a^ω := (isNormal_opow a1).strictMono
      (by simpa only [Nat.cast_ofNat] using natCast_lt_omega0 3)
    have ep : IsPrincipal (·+·) (a^ω) := by
      rw [←idx_power E,idx]
      exact isPrincipal_add_omega0_opow _
    exact C.trans (ep Q D)


theorem first_native_cycle_is_first_single_row_edge {R : Rows}
    (hR : presents (·≤2) false R) :
    IsLeast {a | a≤nativeChainIndex 1 ∧ IsEps a ∧ R 1 a (a^ω)} (firstNativeCycle R) := by
  let a := firstNativeCycle R
  obtain ⟨F,aH,M⟩ := first_native_cycle_is_first_tail hR
  have E := F.1.2.1
  have aA := F.1.1
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have D : idx a≤muVal R a := (idx_power E).trans_le M.ge
  have V := nu_limit_power hR aA E K D
  have top := (nuVal_mem_nuSet hR (one_lt_of_eps E) aA (admissible_epsilon E).2 D).1.2
  have left := (nuVal_mem_nuSet hR (one_lt_of_eps E) aA (admissible_epsilon E).2 D).1.1
  rw [V] at left top
  have edge := (RnKappaIndex.laws hR).between (kappaVal_spec hR aA).2.1.1 left top
  have edge' : R 1 (kappaVal R a) (a^ω) := edge
  rw [K] at edge'
  refine ⟨⟨aH.le,E,edge'⟩,?_⟩
  intro b B
  obtain ⟨bH,Eb,U⟩ := B
  have bA := bH.trans_lt (nativeChainIndex_lt_A 1)
  have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bH Eb
  have U' : R 1 (kappaVal R b) (b^ω) := by rw [Kb]; exact U
  have W := (kappaVal_spec hR bA).2.1.2 U'
  have D' := le_of_not_gt (fun C=>W.not_gt ((native_wall_strictly_below_cycle_iff_mu_below_cycle
    hR bA Eb Kb).2 C))
  exact F.2 ⟨bA,Eb,(grid_root_pure_limit_tail_gate hR bA Eb).1 ((idx_power Eb).trans_le D')⟩

theorem native_finite_mu_gives_finite_entire_wall {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (E : IsEps a)
    (K : kappaVal R a=a) (n : Nat) (U : muVal R a≤a^((n+1:ℕ):O)) :
    lhVal a < a^((n+4:ℕ):O) := by
  have a1 := one_lt_of_eps E
  have H := U.trans_lt ((isNormal_opow a1).strictMono (natCast_lt_omega0 (n+1)))
  have C := native_terminal_before_cycle_below_cube hR aA E K H
  obtain ⟨η,ηp,J⟩ := muVal_exists_opow hR aA E
  have L : (ω:O)^η < idx a := J.symm.trans_lt (H.trans_eq (idx_power E).symm)
  have et : η≤a*ω := ((opow_lt_opow_iff_right one_lt_omega0).1 L).le
  have N := nuVal_power_exact_through_first_cycles hR aA E et ηp J.ge
  have V : nuVal R a (muVal R a)=a*muVal R a := by rwa [K,←J] at N
  have B : a*a^((n+1:ℕ):O)=a^((n+2:ℕ):O) := by
    calc
      _=a^((1:O)+((n+1:ℕ):O)) := by rw [opow_add,opow_one]
      _=_ := congrArg (a^·) (by exact_mod_cast (show 1+(n+1)=n+2 by omega))
  have N' : nuVal R a (muVal R a)<a^((n+4:ℕ):O) :=
    (V.trans_le ((mul_le_mul_right U _).trans_eq B)).trans_lt ((isNormal_opow a1).strictMono
      (by exact_mod_cast (show n+2<n+4 by omega)))
  have D : a^(3:O)<a^((n+4:ℕ):O) := (isNormal_opow a1).strictMono
    (by exact_mod_cast (show 3<n+4 by omega))
  have A : IsPrincipal (·+·) (a^((n+4:ℕ):O)) := by
    rw [←show (ω:O)^(a*((n+4:ℕ):O))=a^((n+4:ℕ):O) by rw [opow_mul,E]]
    exact isPrincipal_add_omega0_opow _
  exact C.trans (A N' D)

theorem native_first_cycle_has_uniform_finite_whole_wall_bound_below {R : Rows}
    (hR : presents (·≤2) false R) {s : O} (S : s<firstNativeCycle R) :
    ∃ n : Nat, ∀ a≤s, IsEps a → lhVal a < a^((n+4:ℕ):O) := by
  obtain ⟨n,N⟩ := native_cycle_has_uniform_finite_bound_on_each_proper_prefix hR S
  have h := S.trans (first_native_cycle_is_first_tail hR).2.1
  refine ⟨n,fun a A E=>?_⟩
  have aH := A.trans_lt h
  exact native_finite_mu_gives_finite_entire_wall hR (aH.trans (nativeChainIndex_lt_A 1)) E
    (HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E)
    n ((N a A E).le)


open DotWilkenBridgeRestartStrictArithWall DotWilkenBridgeTernaryArithMinimal
open DotWilkenBridgeSecondTowerTheta (point)
open DotWilkenBridgeFirstRestartUpper (first_native_restart_le_point)
open DotWilkenBridgeFirstRestartRawTest (first_native_restart_strictly_after_tau)
open RnTernaryVeblen (phiOmega00)
open Wilken2021W98RecursiveEmptyScopeKappa

theorem both_actual_walls_below_cycle_on_entire_earlier_prefix {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (E : IsEps a) (A : a<firstNativeCycle R) :
    lhVal a < a^ω ∧ (trackingPair [] a).total < a^ω := by
  have aH := A.trans (first_native_cycle_is_first_tail hR).2.1
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have N : muVal R a < a^ω := lt_of_not_ge fun H=>A.not_ge
    ((first_native_cycle_is_first_tail hR).1.2
      ⟨aA,E,(grid_root_pure_limit_tail_gate hR aA E).1 ((idx_power E).trans_le H)⟩)
  have aτ := A.trans_le (first_native_cycle_le_tau hR)
  have τp := (first_native_restart_strictly_after_tau hR).trans_le (first_native_restart_le_point hR)
  have W : muBase 1 a < a^ω := lt_of_not_ge fun H=>aτ.not_ge
    (wilken_first_epsilon_at_cycle_limit.2 ⟨E,(idx_power E).trans_le H⟩)
  exact ⟨(native_wall_strictly_below_cycle_iff_mu_below_cycle hR aA E K).2 N,
    repaired_wall_strict_below_cycle_roof E (aτ.trans τp) W⟩

theorem early_first_cycle_forces_strict_successor_kappa_gap {R : Rows}
    (hR : presents (·≤2) false R) (B : firstNativeCycle R<phiOmega00) :
    let a := firstNativeCycle R
    fixedOps.kappa [] (a+1) < kappaVal R (a+1) := by
  obtain ⟨L,H,M⟩ := first_native_cycle_is_first_tail hR
  have τp := (first_native_restart_strictly_after_tau hR).trans_le (first_native_restart_le_point hR)
  exact strict_mu_shortfall_forces_successor_kappa_shortfall hR L.1.2.1 (B.trans τp) H M
    (early_first_cycle_is_strict_mu_gap hR B)

#print axioms native_terminal_before_cycle_below_cube
#print axioms native_wall_strictly_below_cycle_iff_mu_below_cycle
#print axioms first_native_cycle_is_first_single_row_edge
#print axioms native_first_cycle_has_uniform_finite_whole_wall_bound_below
#print axioms both_actual_walls_below_cycle_on_entire_earlier_prefix
#print axioms early_first_cycle_forces_strict_successor_kappa_gap
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeFiniteCycleWallBound
