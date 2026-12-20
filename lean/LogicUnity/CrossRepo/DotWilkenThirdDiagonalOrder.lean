import LogicUnity.CrossRepo.DotWilkenThirdDiagonalClosed
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalReflect

/-!
# The successor recurrence and closure of the diagonal carriers
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalRecurrence
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid DotWilkenThirdDiagonalPackets DotWilkenThirdDiagonalClosed
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapAll
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeMixedRoomOrder (mixed_host_closed)
open DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder
open RnCanonicalValueLimit
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5000000

theorem wall_index_successor_iff_cofinal {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a δ x : O} (T : BandMarker n R δ) (M : BandHost n R δ a) (X : x<a) (Base : logend δ≤x) :
    bandRoom n R a δ (kappaVal R (x+1)) ↔
      ∀ z<a,∃ b,z<b ∧ b<a ∧ BandHost n R δ b ∧ bandRoom n R b δ (kappaVal R x) := by
  have AA := M.2.1.trans_lt (nativeChainIndex_lt_A 1)
  have Lim := NativeMuFirstLevel.eps_limit M.2.2.1 (one_lt_of_eps M.2.2.1).pos
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR M.2.1 M.2.2.1
  have XX := X.trans AA
  have LX := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  rw [kappaVal_succ hR ((Lim.add_one_lt X).trans AA)]
  have FL : lhVal (logend δ)≤lhVal x := by
    rcases Base.lt_or_eq with F|F
    · exact (lhVal_strictMono F XX).le
    · rw [F]
  constructor
  · intro R z Z
    obtain ⟨b,Bz,Ba,B,WR⟩ := DotWilkenThirdDiagonalPackets.room_successor_reflects hR T M (lhVal_mem XX) FL R z Z
    exact ⟨b,Bz,Ba,B,band_room_mono WR (kappaVal_le_lhVal hR XX)⟩
  · intro C
    have donors (z s : O) (za : z<a) (sr : s≤lhVal x) :
        ∃ b,z<b ∧ b<a ∧ BandHost n R δ b ∧ bandRoom n R b δ s := by
      obtain ⟨b,Z,B,H,T⟩ := C z za
      have XB := (le_kappaVal hR XX).trans_lt T.1
      exact ⟨b,Z,B,H,band_room_mono ((band_room_at_kappa_iff_wall hR H XB).1 T) sr⟩
    have Lower (s : O) : s≤lhVal x → bandRoom n R a δ s := by
      induction s using Ordinal.lt_wf.induction with
      | h s IH =>
        intro sr
        rcases Ordinal.zero_or_succ_or_isSuccLimit s with rfl|⟨c,rfl⟩|Lim
        · exact bandRoom_zero hR M.2.1 M.2.2.1 M.1 M.2.2.2
        · have U : c≤lhVal x := (Order.lt_succ c).le.trans sr
          simpa only [Order.succ_eq_add_one] using band_room_successor_of_cofinal hR M
            (IH c (Order.lt_succ c) U) (fun z Z=>donors z c Z U)
        · refine ⟨sr.trans_lt LX,?_⟩
          rw [(isNormal_add_right (bandCrest n R a δ)).apply_of_isSuccLimit Lim]
          exact Ordinal.iSup_le fun q=>(IH q.1 q.2 (q.2.le.trans sr)).2
    exact band_room_successor_of_cofinal hR M (Lower _ le_rfl) (fun z Z=>donors z _ Z le_rfl)

#print axioms wall_index_successor_iff_cofinal
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalRecurrence
