import LogicUnity.CrossRepo.DotWilkenBridgeRawRoomDemandRank
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryNativeWall
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryArithMinimal
import LogicUnity.CrossRepo.DotWilkenBridgePolyDerivative
import LogicUnity.CrossRepo.DotWilkenBridgeRestartAccumulation
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteFanMin
import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartRawTest

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleFromFiniteCarry
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeFiniteFanMin DotWilkenBridgeLeastPureTail DotWilkenBridgePureLimitTail
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open AnswerCoreFirstChainThreshold WilkenBridgeCodeSupplyAndSecondLandmark
open RnTernaryVeblen (phiOmega00)
open DotWilkenBridgeFirstRestartRawTest (first_native_restart_strictly_after_tau)
open private markMult markMult_fits markMult_high markMult_at from LogicUnity.CrossRepo.DotWilkenBridgeRestartAccumulation
noncomputable section
set_option maxHeartbeats 2300000

def finiteCarryBase (R : Rows) (n : Nat) : O := sInf {a | FanHost R (n+1) a}
def firstNativeCycle (R : Rows) : O := sInf {a | TailHost R a}

theorem finite_carry_base_has_fan {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    FanHost R (n+1) (finiteCarryBase R n) := by
  obtain ⟨t,a,_,_,T⟩ := fanHost_exists hR (Nat.succ_pos n)
  exact (isLeast_csInf (show Set.Nonempty {a | FanHost R (n+1) a} from ⟨a,T⟩)).1

theorem first_native_cycle_is_first_tail {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {a | TailHost R a} (firstNativeCycle R) ∧ firstNativeCycle R<nativeChainIndex 1 ∧
      muVal R (firstNativeCycle R)=(firstNativeCycle R)^ω := by
  obtain ⟨_,_,a,L,H,M⟩ := least_tail_host_exact_native_mu hR
  have S : IsLeast {a | TailHost R a} (firstNativeCycle R) := isLeast_csInf ⟨a,L.1⟩
  have Eq := (S.2 L.1).antisymm (L.2 S.1)
  exact ⟨S,Eq.symm ▸ H,Eq.symm ▸ M.trans (idx_power L.1.2.1)⟩

theorem finite_carry_bases_strict_below_first_cycle {R : Rows}
    (hR : presents (·≤2) false R) :
    StrictMono (finiteCarryBase R) ∧ ∀ n,finiteCarryBase R n<firstNativeCycle R := by
  obtain ⟨a,f,L,S,P⟩ := native_fan_staircase hR
  have E (n : Nat) : finiteCarryBase R n=f n :=
    fanHost_unique hR (finite_carry_base_has_fan hR _) (P n).2
  have aEq := (L.2 (first_native_cycle_is_first_tail hR).1.1).antisymm
    ((first_native_cycle_is_first_tail hR).1.2 L.1)
  exact ⟨fun i j ij=>by rw [E i,E j]; exact S ij,
    fun n=>by rw [E,←aEq]; exact (P n).1⟩

/-- The first genuine native cycle is the actual limit of all first
finite carry bases, not just an epsilon upper bound for them. -/
theorem first_native_cycle_is_sup_finite_carry_bases {R : Rows}
    (hR : presents (·≤2) false R) :
    firstNativeCycle R=⨆ n : Nat,finiteCarryBase R n := by
  let f := finiteCarryBase R
  let a := ⨆ n : Nat,f n
  have ⟨S,F⟩ := finite_carry_bases_strict_below_first_cycle hR
  have aL : a≤firstNativeCycle R := Ordinal.iSup_le fun n=>(F n).le
  have aH := aL.trans_lt (first_native_cycle_is_first_tail hR).2.1
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have L (n : Nat) := (fanHost_first_admitted_power hR (Nat.succ_pos n)
    (finite_carry_base_has_fan hR n)).1
  have E : IsEps a := by
    change (ω:O)^(⨆ n : Nat,f n)=⨆ n : Nat,f n
    rw [(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    exact congrArg (fun d : Nat→O=>⨆ i,d i) (funext fun i=>(L i).2.1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have a2 : (2:O)<a := (by simpa only [Nat.cast_two] using
    (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E))
  have P (m : Nat) : a^((m+1:ℕ):O)≤muVal R a := by
    let t : Code := .cons (markMult m) (.low 0)
    have Tf : Fits a 2 t := .cons (markMult_fits a m) (.low (by norm_num))
      (markMult_high m) (fun h=>False.elim h)
    have val {b : O} (Eb : IsEps b) : atBase b t=(ω:O)^(b*((m+1:ℕ):O)) := by
      change (ω:O)^atBase b (markMult m)+0=_
      rw [add_zero,markMult_at Eb]
    have Supply : CodeSupply R a t := by
      intro z Z
      obtain ⟨n,N⟩ := Ordinal.lt_iSup_iff.1 (show z < ⨆ n : Nat,f n from Z)
      let j := max n m+1
      have nj : n < j := (le_max_left n m).trans_lt (Nat.lt_succ_self _)
      have mj : m < j := (le_max_right n m).trans_lt (Nat.lt_succ_self _)
      have J : f j<a := (S (Nat.lt_succ_self j)).trans_le (Ordinal.le_iSup f (j+1))
      have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
        (J.trans aH).le (L j).2.1
      refine ⟨f j,N.trans (S nj),J,(L j).2.1,Kb,?_⟩
      rw [val (L j).2.1]
      have C : ((m+1:ℕ):O)<((j+1:ℕ):O) := by exact_mod_cast Nat.succ_lt_succ mj
      exact ((isNormal_opow one_lt_omega0).strictMono
        ((Ordinal.isNormal_mul_right (one_lt_of_eps (L j).2.1).pos).strictMono C)).trans_le (L j).2.2
    have U := code_supply_forces_opow_le hR aA E K (by norm_num : (0:O)<2) a2 Tf
      ⟨a*((m+1:ℕ):O),(val E).symm⟩ Supply
    rwa [val E,opow_mul,E] at U
  have C : idx a≤muVal R a := by
    rw [idx_power E,(isNormal_opow (one_lt_of_eps E)).apply_of_isSuccLimit isSuccLimit_omega0]
    apply Ordinal.iSup_le
    intro x
    obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 x.2
    rw [N]
    exact ((isNormal_opow (one_lt_of_eps E)).monotone (by exact_mod_cast Nat.le_succ n)).trans (P n)
  have J : TailHost R a := ⟨aA,E,(grid_root_pure_limit_tail_gate hR aA E).1 C⟩
  exact ((first_native_cycle_is_first_tail hR).1.2 J).antisymm aL

theorem native_cycle_has_uniform_finite_bound_on_each_proper_prefix {R : Rows}
    (hR : presents (·≤2) false R) {s : O} (S : s<firstNativeCycle R) :
    ∃ n : Nat,∀ a≤s, IsEps a → muVal R a<a^((n+1:ℕ):O) := by
  rw [first_native_cycle_is_sup_finite_carry_bases hR] at S
  obtain ⟨n,N⟩ := Ordinal.lt_iSup_iff.1 S
  have SA := (N.trans ((finite_carry_bases_strict_below_first_cycle hR).2 n)).trans
    ((first_native_cycle_is_first_tail hR).2.1.trans (nativeChainIndex_lt_A 1))
  refine ⟨n,fun a aS E=>lt_of_not_ge fun H=>?_⟩
  have L := (fanHost_first_admitted_power hR (Nat.succ_pos n)
    (finite_carry_base_has_fan hR n)).2
  exact (aS.trans_lt N).not_ge (L ⟨aS.trans_lt SA,E,(show (ω:O)^(a*((n+1:ℕ):O))=a^((n+1:ℕ):O) by rw [opow_mul,E]).trans_le H⟩)


open RnTernaryVeblen (sec sec_lt_phiOmega00 phiOmega00_le_valueIndex_chain2
  omega0_opow_phiOmega00)
open DotWilkenBridgePolyDerivative (native_mu_admits_finite_section_degree positive_section_epsilon)
open DotWilkenBridgePolyPhase (scale_power)
open DotWilkenBridgeTernaryLimit (ternary_limit_wilken_mu)
open DotWilkenBridgeRawRoomDemandRank DotWilkenBridgeLeastNativeRoomWall
open DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeTernaryArithMinimal
open RnCanonicalValueLimit Proofs.N27 Proofs.N61

theorem finite_native_carry_base_le_ordinary_section {R : Rows}
    (hR : presents (·≤2) false R) (n : Nat) :
    finiteCarryBase R n≤sec (n+1) 0 := by
  let a := sec (n+1) 0
  have H := (sec_lt_phiOmega00 (n+1)).trans_le phiOmega00_le_valueIndex_chain2
  have E := positive_section_epsilon n 0
  have U := native_mu_admits_finite_section_degree hR n 0 H.le
  rw [scale_power E] at U
  have L := (fanHost_first_admitted_power hR (Nat.succ_pos n) (finite_carry_base_has_fan hR n)).2
  exact L ⟨H.trans (nativeChainIndex_lt_A 1),E,
    (show (ω:O)^(a*((n+1:ℕ):O))=a^((n+1:ℕ):O) by rw [opow_mul,E]).trans_le U⟩

theorem first_native_cycle_le_tau {R : Rows} (hR : presents (·≤2) false R) :
    firstNativeCycle R≤phiOmega00 := by
  rw [first_native_cycle_is_sup_finite_carry_bases hR]
  exact Ordinal.iSup_le fun n=>(finite_native_carry_base_le_ordinary_section hR n).trans
    (sec_lt_phiOmega00 (n+1)).le

theorem first_native_cycle_exact_wall {R : Rows} (hR : presents (·≤2) false R) :
    let a := firstNativeCycle R
    leastRoomHost R 1 = a ∧ lhVal a=a^ω+a*(a*ω+1)+1 := by
  let a := firstNativeCycle R
  obtain ⟨H,aH,T⟩ := first_native_cycle_is_first_tail hR
  have E := H.1.2.1
  have A := H.1.1
  have AB : a<FirstChartBeyondCycle R :=
    (first_native_cycle_le_tau hR).trans_lt (first_native_restart_strictly_after_tau hR)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have La : idx a≤muVal R a := (idx_power E).trans_le T.ge
  have B : ExactCycleRoom R 1 a := ⟨AB,E,T,room_of_one hR A E K La⟩
  have W : (1:O)<FirstChartBeyondCycle R := B.2.2.2.1.trans AB
  obtain ⟨L,F⟩ := least_room_host hR W
  have e : leastRoomHost R 1 = a := (F B).antisymm (H.2 ⟨
    L.1.trans (firstChartBeyondCycle_spec hR).1.1,L.2.1,
    (grid_root_pure_limit_tail_gate hR (L.1.trans (firstChartBeyondCycle_spec hR).1.1) L.2.1).1
      ((idx_power L.2.1).trans_le L.2.2.1.ge)⟩)
  have oneA := W.trans (firstChartBeyondCycle_spec hR).1.1
  have V : (1:O)∈canonicalRange 2 := lhVal_one ▸ lhVal_mem oneA
  obtain ⟨_,_,Q⟩ := raw_room_demand_minimum hR zero_lt_one W V
  rw [e] at Q
  have ν := nu_limit_power hR A E K La
  change lhVal a=crest R a+1 at Q
  refine ⟨e,?_⟩
  unfold crest offset at Q
  rw [add_zero,ν] at Q
  exact Q

theorem early_first_cycle_is_strict_mu_gap {R : Rows} (hR : presents (·≤2) false R)
    (H : firstNativeCycle R < phiOmega00) :
    muBase 1 (firstNativeCycle R)<muVal R (firstNativeCycle R) := by
  obtain ⟨T,_,M⟩ := first_native_cycle_is_first_tail hR
  have F := wilken_first_epsilon_at_cycle_limit
  rw [M,←idx_power T.1.2.1]
  exact lt_of_not_ge fun L=>H.not_ge (F.2 ⟨T.1.2.1,L⟩)

#print axioms first_native_cycle_is_sup_finite_carry_bases
#print axioms native_cycle_has_uniform_finite_bound_on_each_proper_prefix
#print axioms finite_native_carry_base_le_ordinary_section
#print axioms first_native_cycle_exact_wall
#print axioms early_first_cycle_is_strict_mu_gap
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleFromFiniteCarry
