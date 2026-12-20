import LogicUnity.CrossRepo.WilkenLocationOrder

/-!
# Closure of all mode classes below regular endpoints

This extends `DotWilkenBridgeMixedRoomOrder` with a separate case for
mode zero and the continuous limit at ω.
-/

namespace LogicUnity.CrossRepo.WilkenLocation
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

theorem host_closed {R : Rows} (hR : presents (·≤2) false R) :
    ∀ δ : O, ∀ {a : O},0<a → a≤nativeChainIndex 1 →
      (Diagonal R a→diagonalNext a≤muVal R a) →
      (∀ z<a,∃ b,z<b ∧ b<a ∧ Host R δ b) → Host R δ a := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro a AP AH U C
    obtain ⟨b,_,BA,B⟩ := C 0 AP
    have DA := B.1.trans BA
    have Diag := diagonal_closed hR AP AH (by
      intro z Z
      obtain ⟨b,BZ,BA,J⟩ := C z Z
      exact ⟨b,BZ,BA,diagonal_of_host J⟩)
    have E := Diag.2.1
    refine ⟨DA,AH,E,?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with Z|⟨γ,rfl⟩|Lim
    · rw [Z,mode_zero]; exact U Diag
    · have C0 : ∀ z<a,∃ b,z<b ∧ b<a ∧ Host R γ b := by
        intro z Z
        obtain ⟨b,ZB,BA,D,BH,BE,Q⟩ := C z Z
        have L := (next_iff_strict hR BH BE).1 (by rwa [←Order.succ_eq_add_one])
        exact ⟨b,ZB,BA,(Order.lt_succ γ).trans D,BH,BE,L.le⟩
      have M := IH γ (Order.lt_succ γ) AP AH U C0
      rw [Order.succ_eq_add_one]
      apply (next_iff_strict hR AH E).2
      apply (host_overshoot_iff_all_room hR M).2
      intro r
      induction r using Ordinal.lt_wf.induction with
      | h r J =>
        intro RA
        rcases Ordinal.zero_or_succ_or_isSuccLimit r with U|⟨s,rfl⟩|L
        · rw [U]; exact room_zero hR AH E M.1 M.2.2.2
        · have SA := (Order.lt_succ s).trans RA
          rw [Order.succ_eq_add_one]
          refine room_successor_of_cofinal hR M (J s (Order.lt_succ s) SA) ?_
          intro z Z
          obtain ⟨b,BZ,BA,D,BH,BE,Q⟩ := C (max z s) (max_lt Z SA)
          have VS := (next_iff_strict hR BH BE).1 (by rwa [←Order.succ_eq_add_one])
          exact ⟨b,(le_max_left z s).trans_lt BZ,BA,⟨(Order.lt_succ γ).trans D,BH,BE,VS.le⟩,
            higher_all_room hR BH BE ((Order.lt_succ γ).trans D) VS
              ((le_max_right z s).trans_lt BZ)⟩
        · refine ⟨RA,?_⟩
          rw [(isNormal_add_right (crest R a γ)).apply_of_isSuccLimit L]
          exact Ordinal.iSup_le fun u=>(J u.1 u.2 (u.2.trans RA)).2
    · have W : ω≤δ := omega0_le_of_isSuccLimit Lim
      let F := fun r : O=>(ω:O)^(diagonalExp a+r)
      have N : IsNormal F := (isNormal_opow one_lt_omega0).comp (isNormal_add_right (diagonalExp a))
      have G : mode a δ=F δ := by rw [mode,modeExp,if_neg W.not_gt]
      rw [G,N.apply_of_isSuccLimit Lim]
      apply Ordinal.iSup_le
      intro u
      have L : u.1≤modeExp u.1 := by
        unfold modeExp
        split
        · exact (lt_add_one u.1).le
        · exact le_rfl
      exact (N.monotone L).trans (IH u.1 u.2 AP AH U (fun z Z=>by
        obtain ⟨b,BZ,BA,D,BH,BE,Q⟩ := C z Z
        exact ⟨b,BZ,BA,u.2.trans D,BH,BE,((mode_strict b) u.2).le.trans Q⟩)).2.2.2

#print axioms host_closed
end
end LogicUnity.CrossRepo.WilkenLocation
