import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryPowerWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryFiniteRoom
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeNativeCycleLimitRoom (Room)
open DotWilkenBridgeCycleOrderCofinality
open DotWilkenBridgeFiniteCycleIteration (OnlyOrdinaryBelow)
open DotWilkenBridgeOrdinaryOmegaBlock
open DotWilkenBridgeOrdinaryPowerWall
open Wilken2021 (omega0_le_of_opow_self)
noncomputable section
set_option maxHeartbeats 2300000

theorem native_room_on_ordinary_at_no_extra_frontier {R : Rows}
    (hR : presents (·≤2) false R) {i : O}
    (B : G i<FirstChartBeyondCycle R) (C : OnlyOrdinaryBelow R (G i)) (k : Nat) :
    Room R (G i) ((k+1:Nat):O) ↔ k=0 ∨ 0 < i ∧ (ω:O)^(k:O)∣i := by
  let q := native_ordinary_cycle_order_at_no_extra_frontier hR i B C
  let x : Set.Iio (i+1) := ⟨i,Set.mem_Iio.mpr (lt_add_one i)⟩
  have F : q.symm (q x)=x := q.symm_apply_apply _
  have E : (1:O)+(k:O)=((k+1:Nat):O) := by
    rw [Nat.add_comm k 1,Nat.cast_add,Nat.cast_one]
  have L : 1+(k:O)<(q x).1 := by
    rw [E]
    exact (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self (G_eps i))
  have J := cycle_room_iff_position_divisibility hR q.symm (k:O) (q x) L
  rw [F,E,kappaVal_nat hR] at J
  exact J.trans (or_congr (Nat.cast_eq_zero) Iff.rfl)

/-- No branch-aligned multiple of a power can have an intermediate
multiple before the next whole copy of that power. -/
theorem aligned_room_next_index {j i p : O} (PP : 0<p)
    (I : p∣i) (J : p∣j) (L : i<j) : i+p≤j := by
  obtain ⟨m,M⟩ := I
  obtain ⟨n,N⟩ := J
  have O := (isNormal_mul_right PP).strictMono.lt_iff_lt.1 (M.symm.trans_lt (L.trans_eq N))
  rw [M,N,←mul_add_one]
  exact (isNormal_mul_right PP).monotone (Order.add_one_le_of_lt O)

theorem room_at_next_aligned_power_frontier {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (k : Nat) (A : (ω:O)^(k:O)∣i)
    (B : G (i+(ω:O)^(k:O))<FirstChartBeyondCycle R)
    (C : OnlyOrdinaryBelow R (G (i+(ω:O)^(k:O)))) :
    Room R (G (i+(ω:O)^(k:O))) ((k+1:Nat):O) := by
  obtain ⟨m,J⟩ := A
  apply (native_room_on_ordinary_at_no_extra_frontier hR B C k).2
  right
  refine ⟨(lt_add_of_pos_right i (opow_pos _ omega0_pos)).bot_lt,?_⟩
  conv_rhs => rw [J,←mul_add_one]
  exact dvd_mul_right _ _

#print axioms native_room_on_ordinary_at_no_extra_frontier
#print axioms aligned_room_next_index
#print axioms room_at_next_aligned_power_frontier
end
end LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryFiniteRoom
