import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomRank

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomWall
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRecurrence DotWilkenBridgeMixedRoomOrder
open DotWilkenBridgeMixedRoomRank
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 4000000

theorem positive_last_exponent_divisibility {i η : O} (P : 0 < i) :
    (ω:O)^η∣i ↔ η≤logend i := by
  rw [←DotWilkenBridgeTransfiniteStrictWall.two_logend_definitions_agree]
  exact (RnWilken2006Veblen.le_logend_iff_opow_dvd P η).symm

theorem exact_mixed_terminal_wall_in_native_host_order {R : Rows} (hR : presents (·≤2) false R)
    {a j δ : O} (W : ω≤δ) (e : MixedCycleUpTo R δ a ≃o Set.Iio j)
    (b : MixedCycleUpTo R δ a) (Mu : muVal R b.1=mixedIndex b.1 δ) :
    lhVal b.1=mixedGrid R b.1 δ+lhVal (logend δ+logend (e b).1) := by
  have B := b.2.2
  obtain ⟨D,BH,E,Q⟩ := B
  have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  let i := (e b).1
  have I : i<b.1 := (mixed_cycle_position_le_base b).lt_of_ne
    (fun Eq=>Mu.not_gt ((mixed_cycle_overshoot_iff_position_eq_base hR W e b).2 Eq))
  have Γ : logend i<b.1 := (Wilken2021.logend_le_self i).trans_lt I
  have G1 := Lim.add_one_lt Γ
  have CG := mixed_shift_index_lt_base E D Γ
  have CG1 := mixed_shift_index_lt_base E D G1
  have Low : MixedRoom R b.1 δ (kappaVal R (logend δ+logend i)) := by
    apply (mixed_cycle_room_iff_position_divisibility hR W e (logend i) b Γ).2
    rcases eq_zero_or_pos i with Z|P
    · exact .inl (by rw [Z,←DotWilkenBridgeTransfiniteStrictWall.two_logend_definitions_agree,RnWilken2006Veblen.logend_zero])
    · exact .inr ⟨P,(positive_last_exponent_divisibility P).2 le_rfl⟩
  have V := (mixed_room_at_kappa_iff_wall hR W b.2.2 CG).1 Low
  refine (le_of_not_gt ?_).antisymm V.2
  intro Too
  have C : kappaVal R (logend δ+(logend i+1))=lhVal (logend δ+logend i)+1 := by
    rw [←add_assoc,kappaVal_succ hR]
    exact (by rw [add_assoc]; exact CG1.trans bA)
  have H : MixedRoom R b.1 δ (kappaVal R (logend δ+(logend i+1))) := by
    refine ⟨(kappaVal_strictMono hR CG1 bA).trans_eq
      (HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E),?_⟩
    rw [C,←add_assoc]
    exact add_one_le_of_lt Too
  obtain ⟨P,Div⟩ := ((mixed_cycle_room_iff_position_divisibility hR W e (logend i+1) b G1).1 H).resolve_left
    (lt_add_one _).bot_lt.ne'
  exact (lt_add_one (logend i)).not_ge ((positive_last_exponent_divisibility P).1 Div)

theorem mixed_next_host_iff_fixed_position {R : Rows} (hR : presents (·≤2) false R)
    {a j δ : O} (W : ω≤δ) (e : MixedCycleUpTo R δ a ≃o Set.Iio j)
    (b : MixedCycleUpTo R δ a) :
    MixedHost R (δ+1) b.1 ↔ (e b).1=b.1 := by
  obtain ⟨D,BH,E,Q⟩ := b.2.2
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have M := mixed_next_iff_strict hR (δ:=δ) BH E
  exact ⟨fun J=>(mixed_cycle_overshoot_iff_position_eq_base hR W e b).1 (M.1 J.2.2.2),
    fun J=>⟨Lim.add_one_lt D,BH,E,M.2 ((mixed_cycle_overshoot_iff_position_eq_base hR W e b).2 J)⟩⟩

#print axioms exact_mixed_terminal_wall_in_native_host_order
#print axioms mixed_next_host_iff_fixed_position
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomWall
