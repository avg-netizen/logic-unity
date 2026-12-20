import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleFromFiniteCarry

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteCarryGapIfEarlyCycle
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnTernaryVeblen FiniteArityVeblen
open LogicUnity.Lanes.AstraA6 (mem_range_finiteVeblen_leading leadingCoordinates)
open DotWilkenBridgeNativeCycleFromFiniteCarry DotWilkenBridgeFiniteFanMin
open DotWilkenBridgeTernaryArithMinimal
open DotWilkenBridgeTernaryFinite (α)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 1500000

private theorem finite_section_start_mono : Monotone (fun n : Nat=>sec n 0) := by
  intro n m L
  rcases L.lt_or_eq with H|rfl
  · have M : (m:O)≠0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le n |>.trans_lt H))
    have Q : sec m 0 ∈ Set.range (Sec 1 F (m:O)) := ⟨0,rfl⟩
    have T := (mem_range_finiteVeblen_leading 0 F_normal F_pos M).1 Q
      (n:O) (by exact_mod_cast H)
    have D : tveb n (sec m 0) 0=sec m 0 := by
      simpa [tveb,sec,Sec,leadingCoordinates,LogicUnity.Lanes.AstraA6.finiteVeblen] using T
    have Z : sec n 0=tveb n 0 0 := by rw [tveb,veblenWith_zero]
    change sec n 0 ≤ sec m 0
    rw [Z,←D]
    exact (isNormal_veblenWith_zero (sec_normal n) (sec_pos n)).monotone zero_le
  · exact le_rfl

theorem native_cycle_is_sup_finite_carry_walls {R : Rows} (hR : presents (·≤2) false R) :
    firstNativeCycle R=⨆ n : Nat,lhVal (finiteCarryBase R n) := by
  let a := firstNativeCycle R
  have L := (first_native_cycle_is_first_tail hR).1.1
  have aH := (first_native_cycle_is_first_tail hR).2.1
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le L.2.1
  have P := (finite_carry_bases_strict_below_first_cycle hR).2
  have aA := L.1
  have up (n : Nat) : lhVal (finiteCarryBase R n) < a :=
    (lhVal_lt_kappaVal_of_lt hR (P n) aA).trans_eq K
  have low (n : Nat) : finiteCarryBase R n≤lhVal (finiteCarryBase R n) := by
    have V := (P n).trans aA
    exact (le_kappaVal hR V).trans (kappaVal_le_lhVal hR V)
  refine le_antisymm ?_ (Ordinal.iSup_le fun n=>(up n).le)
  change firstNativeCycle R≤_
  rw [first_native_cycle_is_sup_finite_carry_bases hR]
  exact Ordinal.iSup_le fun n=>(low n).trans (Ordinal.le_iSup _ n)

theorem early_native_first_cycle_forces_eventual_finite_carry_mu_gaps {R : Rows}
    (hR : presents (·≤2) false R) (H : firstNativeCycle R<phiOmega00) :
    ∃ N : Nat,∀ n ≥ N,let a := finiteCarryBase R n
      muBase 1 a<(ω:O)^(a*((n+1:ℕ):O)) ∧ (ω:O)^(a*((n+1:ℕ):O))≤muVal R a := by
  rw [phiOmega00_eq_iSup] at H
  obtain ⟨N,NN⟩ := Ordinal.lt_iSup_iff.1 H
  refine ⟨N,?_⟩
  intro n J
  let a := finiteCarryBase R n
  have L := (fanHost_first_admitted_power hR (Nat.succ_pos n)
    (finite_carry_base_has_fan hR n)).1
  have A : a < α n := ((finite_carry_bases_strict_below_first_cycle hR).2 n).trans
    (NN.trans_le (finite_section_start_mono (J.trans (Nat.le_succ _))))
  exact ⟨wilken_mu_below_earlier_finite_carry_threshold n L.2.1 A,L.2.2⟩

#print axioms native_cycle_is_sup_finite_carry_walls
#print axioms early_native_first_cycle_forces_eventual_finite_carry_mu_gaps
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteCarryGapIfEarlyCycle
