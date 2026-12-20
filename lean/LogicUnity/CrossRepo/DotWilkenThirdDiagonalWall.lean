import LogicUnity.CrossRepo.DotWilkenThirdDiagonalRank
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalReflect

/-!
# Exact wall and the last possible reflected room

The wall calculation follows `DotWilkenBridgeMixedRoomWall`. The last
room cannot be cofinally available, by the forward recurrence.
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalRecurrence
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid DotWilkenThirdDiagonalPackets DotWilkenThirdDiagonalClosed
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomSuccessor
open AnswerCoreFirstChainThreshold
open RnDepthTwo (opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)
open private multiples_cofinal from LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open RnCarlsonRecurrence RnCanonicalValueLimit RnCarlsonIncompressible Proofs.N61 Proofs.N27
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
noncomputable section
set_option maxHeartbeats 5500000

theorem exact_terminal_wall_in_native_host_order {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a j δ : O} (T : BandMarker n R δ) (e : BandCycleUpTo n R δ a ≃o Set.Iio j)
    (b : BandCycleUpTo n R δ a) (Mu : muVal R b.1=bandMode n b.1 δ) :
    lhVal b.1=bandCrest n R b.1 δ+lhVal (logend δ+logend (e b).1) := by
  have B := b.2.2
  obtain ⟨D,BH,E,Q⟩ := B
  have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  let i := (e b).1
  have I : i<b.1 := (cycle_position_le_base b).lt_of_ne
    (fun Eq=>Mu.not_gt ((cycle_overshoot_iff_position_eq_base hR T e b).2 Eq))
  have Γ : logend i<b.1 := (Wilken2021.logend_le_self i).trans_lt I
  have G1 := Lim.add_one_lt Γ
  have CG := shift_index_lt_base E D Γ
  have CG1 := shift_index_lt_base E D G1
  have Low : bandRoom n R b.1 δ (kappaVal R (logend δ+logend i)) := by
    apply (cycle_room_iff_position_divisibility hR T e (logend i) b Γ).2
    rcases eq_zero_or_pos i with Z|P
    · exact .inl (by rw [Z,←DotWilkenBridgeTransfiniteStrictWall.two_logend_definitions_agree,RnWilken2006Veblen.logend_zero])
    · exact .inr ⟨P,(positive_last_exponent_divisibility P).2 le_rfl⟩
  have V := (band_room_at_kappa_iff_wall hR b.2.2 CG).1 Low
  refine (le_of_not_gt ?_).antisymm V.2
  intro Too
  have C : kappaVal R (logend δ+(logend i+1))=lhVal (logend δ+logend i)+1 := by
    rw [←add_assoc,kappaVal_succ hR]
    exact (by rw [add_assoc]; exact CG1.trans bA)
  have H : bandRoom n R b.1 δ (kappaVal R (logend δ+(logend i+1))) := by
    refine ⟨(kappaVal_strictMono hR CG1 bA).trans_eq
      (HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E),?_⟩
    rw [C,←add_assoc]
    exact add_one_le_of_lt Too
  obtain ⟨P,Div⟩ := ((cycle_room_iff_position_divisibility hR T e (logend i+1) b G1).1 H).resolve_left
    (lt_add_one _).bot_lt.ne'
  exact (lt_add_one (logend i)).not_ge ((positive_last_exponent_divisibility P).1 Div)

theorem next_host_iff_fixed_position {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a j δ : O} (T : BandMarker n R δ) (e : BandCycleUpTo n R δ a ≃o Set.Iio j)
    (b : BandCycleUpTo n R δ a) :
    BandHost n R (δ+1) b.1 ↔ (e b).1=b.1 := by
  obtain ⟨D,BH,E,Q⟩ := b.2.2
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have M := band_next_iff_strict hR (δ:=δ) BH E n
  exact ⟨fun J=>(cycle_overshoot_iff_position_eq_base hR T e b).1 (M.1 J.2.2.2),
    fun J=>⟨Lim.add_one_lt D,BH,E,M.2 ((cycle_overshoot_iff_position_eq_base hR T e b).2 J)⟩⟩

theorem last_room {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a δ : O} (T : BandMarker n R δ) 
    (H : BandHost n R δ a) (E : muVal R a=bandMode n a δ) :
    ∃ z<a,∃ r<a,r∈canonicalRange 2 ∧ lhVal (logend δ)≤r ∧ bandRoom n R a δ r ∧
      ∀ b,z<b → b<a → BandHost n R δ b → bandRoom n R b δ r → False := by
  obtain ⟨j,_,⟨e⟩⟩ := exists_cycle_order n R δ a
  let t : BandCycleUpTo n R δ a := ⟨a,le_rfl,H⟩
  let i := (e t).1
  let x := logend δ+logend i
  have I : i<a := (cycle_position_le_base t).lt_of_ne
    (fun eq=>E.not_gt ((cycle_overshoot_iff_position_eq_base hR T e t).2 eq))
  have AA := H.2.1.trans_lt (nativeChainIndex_lt_A 1)
  have X : x<a := shift_index_lt_base H.2.2.1 H.1 ((Wilken2021.logend_le_self i).trans_lt I)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR H.2.1 H.2.2.1
  have U := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  have J : lhVal a=bandCrest n R a δ+lhVal x :=
    exact_terminal_wall_in_native_host_order hR T e t E
  have Room0 : bandRoom n R a δ (lhVal x) := ⟨U,J.ge⟩
  have B : lhVal (logend δ)≤lhVal x := (add_le_add_iff_left (bandCrest n R a δ)).1
    ((T.baseline H).2.trans_eq J)
  have L : ¬∀ z<a,∃ b,z<b ∧ b<a ∧ BandHost n R δ b ∧ bandRoom n R b δ (lhVal x) := by
    intro C
    have N := (band_room_successor_of_cofinal hR H Room0 C).2
    rw [J,←add_assoc] at N
    exact (lt_add_one _).not_ge N
  push Not at L
  obtain ⟨z,Z,V⟩ := L
  exact ⟨z,Z,lhVal x,U,lhVal_mem (X.trans AA),B,Room0,V⟩

#print axioms exact_terminal_wall_in_native_host_order
#print axioms next_host_iff_fixed_position
#print axioms last_room
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalRecurrence
