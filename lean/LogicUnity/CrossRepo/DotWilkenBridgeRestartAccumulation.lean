import LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitAssembly
import LogicUnity.CrossRepo.WilkenBridgeCodeSupplyAndSecondLandmark

namespace LogicUnity.CrossRepo.DotWilkenBridgeRestartAccumulation
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeRestartResidualSeed WilkenBridgeCodeSupplyAndSecondLandmark
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 1750000

def RestartAccum (R : Rows) (a : O) : Prop :=
  a≤nativeChainIndex 1 ∧ IsEps a ∧
    ∀ z r : O,z<a → r<a →
      ∃ b,z<b ∧ b<a ∧ IsEps b ∧ muVal R b=b^ω ∧ Room R b r

private def markMult : Nat → Code
  | 0 => .mark
  | n+1 => .cons .mark (markMult n)

private theorem markMult_head (n : Nat) : head (markMult n)=Code.mark := by cases n <;> rfl

private theorem markMult_high (n : Nat) : high (markMult n) := by cases n <;> exact trivial

private theorem markMult_fits (a : O) (n : Nat) : Fits a 2 (markMult n) := by
  induction n with
  | zero => exact .mark
  | succ n IH =>
    refine .cons .mark IH trivial (fun _=>?_ )
    rw [markMult_head n]

private theorem markMult_at {a : O} (E : IsEps a) (n : Nat) :
    atBase a (markMult n)=a*((n+1:ℕ):O) := by
  induction n with
  | zero => simp [markMult,atBase]
  | succ n IH =>
    change (ω:O)^a+atBase a (markMult n)=a*((n+1+1:ℕ):O)
    rw [E,IH]
    calc
      a+a*((n+1:ℕ):O)=a*1+a*((n+1:ℕ):O) := by rw [mul_one]
      _=a*((n+1+1:ℕ):O) := by
        rw [←mul_add,show (1:O)+((n+1:ℕ):O)=((n+1+1:ℕ):O) by
          rw [←Nat.cast_one,←Nat.cast_add]; congr 1; omega]

theorem accumulation_supplies_cycle_limit {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (A' : RestartAccum R a) : idx a≤muVal R a := by
  obtain ⟨ah,E,S⟩ := A'
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have a1 := one_lt_of_eps E
  have a2 : (2:O)<a := (by simpa only [Nat.cast_two] using
    (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E))
  have P (n : Nat) : a^((n+1:ℕ):O)≤muVal R a := by
    let t : Code := .cons (markMult n) (.low 0)
    have Tf : Fits a 2 t := .cons (markMult_fits a n) (.low (by norm_num))
      (markMult_high n) (fun h=>False.elim h)
    have val {b : O} (Eb : IsEps b) : atBase b t=(ω:O)^(b*((n+1:ℕ):O)) := by
      change (ω:O)^atBase b (markMult n)+0=_
      rw [add_zero,markMult_at Eb]
    have Supply : CodeSupply R a t := by
      intro z Z
      obtain ⟨b,bz,ba,Eb,Mu,_⟩ := S z 0 Z a1.pos
      have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
        (ba.le.trans ah) Eb
      refine ⟨b,bz,ba,Eb,Kb,?_⟩
      rw [val Eb,opow_mul,Eb,Mu]
      exact (isNormal_opow (one_lt_of_eps Eb)).strictMono (natCast_lt_omega0 _)
    have N := code_supply_forces_opow_le hR aA E K (by norm_num : (0:O)<2) a2 Tf
      ⟨a*((n+1:ℕ):O),(val E).symm⟩ Supply
    rwa [val E,opow_mul,E] at N
  rw [idx_power E,(isNormal_opow a1).apply_of_isSuccLimit isSuccLimit_omega0]
  apply Ordinal.iSup_le
  intro x
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 x.2
  rw [N]
  exact ((isNormal_opow a1).monotone (by exact_mod_cast Nat.le_succ n)).trans (P n)

theorem accumulation_forces_restart {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (A' : RestartAccum R a) : idx a<muVal R a := by
  obtain ⟨ah,E,S⟩ := A'
  have H := accumulation_supplies_cycle_limit hR (show RestartAccum R a from ⟨ah,E,S⟩)
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have a1 := one_lt_of_eps E
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  apply room_strict_if_all hR aA E K H
  intro r
  induction r using WellFoundedLT.induction with
  | ind r IH =>
    intro ra
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨s,rfl⟩|limit
    · have Q := room_of_one hR aA E K H
      refine ⟨ra,?_⟩
      exact ((add_le_add_iff_left _).2 ((add_le_add_iff_left _).2 zero_le)).trans Q.2
    · rw [Order.succ_eq_add_one] at ra ⊢
      have sa := (lt_add_one s).trans ra
      refine cycle_limit_room_succ_of_cofinal hR aA E K H (IH s (lt_add_one s) sa) ?_
      intro z Z
      obtain ⟨b,bz,ba,Eb,M,B⟩ := S z s Z sa
      have Bk := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
        (ba.le.trans ah) Eb
      exact ⟨b,bz,ba,Eb,Bk,(idx_power Eb).trans_le M.ge,B⟩
    · refine ⟨ra,?_⟩
      let v := nuVal R a (idx a)
      change v+(a*(a*ω+1)+r)≤lhVal a
      calc
        v+(a*(a*ω+1)+r)=(v+a*(a*ω+1))+r := (add_assoc _ _ _).symm
        _=(⨆ s : Set.Iio r,(v+a*(a*ω+1))+s.1) :=
          (Ordinal.isNormal_add_right (v+a*(a*ω+1))).apply_of_isSuccLimit limit
        _≤lhVal a := Ordinal.iSup_le fun s=>by
          simpa only [offset,add_assoc] using (IH s.1 s.2 (s.2.trans ra)).2

theorem first_native_restart_is_first_room_accumulation {R : Rows}
    (hR : presents (·≤2) false R) :
    IsLeast {a | RestartAccum R a} (FirstChartBeyondCycle R) := by
  refine ⟨⟨(firstChartBeyondCycle_lt_nativeChainIndex_one hR).le,
    (firstChartBeyondCycle_spec hR).1.2.1,first_restart_has_cofinal_earlier_rooms hR⟩,?_⟩
  intro a A'
  exact (firstChartBeyondCycle_spec hR).2
    ⟨A'.1.trans_lt (nativeChainIndex_lt_A 1),A'.2.1,accumulation_forces_restart hR A'⟩

#print axioms accumulation_supplies_cycle_limit
#print axioms accumulation_forces_restart
#print axioms first_native_restart_is_first_room_accumulation
end
end LogicUnity.CrossRepo.DotWilkenBridgeRestartAccumulation

