import LogicUnity.CrossRepo.DotWilkenThirdDiagonalClimb
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalBoundary

/-!
# Closure of all mode classes below regular endpoints

This extends `DotWilkenBridgeMixedRoomOrder` with a separate case for
mode zero and the continuous limit at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalClosed
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalBoundary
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


theorem band_strict (n : ℕ) (a : O) : StrictMono (bandMode n a) :=
  (isNormal_opow one_lt_omega0).strictMono.comp
    ((isNormal_add_right _).strictMono.comp (by
      intro x y h
      unfold modeExp
      split
      · next X =>
        split
        · exact (add_one_le_of_lt h).trans_lt (lt_add_one y)
        · next Y => exact (isSuccLimit_omega0.add_one_lt X).trans_le (le_of_not_gt Y)
      · split
        · exact h.trans (lt_add_one y)
        · exact h))

theorem band_next_iff_strict {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (n : ℕ) :
    bandMode n a (δ+1)≤muVal R a ↔ bandMode n a δ<muVal R a := by
  refine ⟨((band_strict n a) (lt_add_one δ)).trans_le,?_⟩
  intro LT
  obtain ⟨e,_,U⟩ := muVal_exists_opow hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E
  have Z : bandExp n a δ<e :=
    (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (LT.trans_eq U)
  rw [bandMode,bandExp,exp_succ,←add_assoc,U]
  exact (isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt Z)

theorem band_mode_zero (n : ℕ) (a : O) : bandMode n a 0=(ω:O)^(edge a (n+1)+1) := by
  rw [bandMode,bandExp,modeExp,if_pos omega0_pos,zero_add]

theorem band_host_threshold {R : Rows} {a δ : O} {n : ℕ} (H : BandHost n R δ a) :
    a∈nativeThreshold R n :=
  ⟨H.2.1,H.2.2.1,((isNormal_opow one_lt_omega0).monotone le_self_add).trans H.2.2.2⟩

theorem band_base_iff {R : Rows} (hR : presents (·≤2) false R) {a : O} {n : ℕ} :
    BandHost n R 0 a ↔ a∈nativeThreshold R n := by
  refine ⟨band_host_threshold,?_⟩
  rintro ⟨AH,E,Q⟩
  refine ⟨(one_lt_of_eps E).pos,AH,E,?_⟩
  rw [band_mode_zero]
  exact threshold_admits_successor hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E n Q

theorem band_host_closed {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    ∀ δ : O, ∀ {a : O},0<a → a≤nativeChainIndex 1 →
      (a∈nativeThreshold R n) →
      (∀ z<a,∃ b,z<b ∧ b<a ∧ BandHost n R δ b) → BandHost n R δ a := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro a AP AH U C
    obtain ⟨b,_,BA,B⟩ := C 0 AP
    have DA := B.1.trans BA
    have E := U.2.1
    refine ⟨DA,AH,E,?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with Z|⟨γ,rfl⟩|Lim
    · rw [Z]; exact (band_base_iff hR |>.2 U).2.2.2
    · have C0 : ∀ z<a,∃ b,z<b ∧ b<a ∧ BandHost n R γ b := by
        intro z Z
        obtain ⟨b,ZB,BA,D,BH,BE,Q⟩ := C z Z
        have L := (band_next_iff_strict hR BH BE n).1 (by rwa [←Order.succ_eq_add_one])
        exact ⟨b,ZB,BA,(Order.lt_succ γ).trans D,BH,BE,L.le⟩
      have M := IH γ (Order.lt_succ γ) AP AH U C0
      rw [Order.succ_eq_add_one]
      apply (band_next_iff_strict hR AH E n).2
      apply (band_host_overshoot_iff_all_room hR M).2
      intro r
      induction r using Ordinal.lt_wf.induction with
      | h r J =>
        intro RA
        rcases Ordinal.zero_or_succ_or_isSuccLimit r with U|⟨s,rfl⟩|L
        · rw [U]; exact bandRoom_zero hR AH E M.1 M.2.2.2
        · have SA := (Order.lt_succ s).trans RA
          rw [Order.succ_eq_add_one]
          refine band_room_successor_of_cofinal hR M (J s (Order.lt_succ s) SA) ?_
          intro z Z
          obtain ⟨b,BZ,BA,D,BH,BE,Q⟩ := C (max z s) (max_lt Z SA)
          have VS := (band_next_iff_strict hR BH BE n).1 (by rwa [←Order.succ_eq_add_one])
          exact ⟨b,(le_max_left z s).trans_lt BZ,BA,⟨(Order.lt_succ γ).trans D,BH,BE,VS.le⟩,
            bandHigher_all_room hR BH BE ((Order.lt_succ γ).trans D) VS
              ((le_max_right z s).trans_lt BZ)⟩
        · refine ⟨RA,?_⟩
          rw [(isNormal_add_right (bandCrest n R a γ)).apply_of_isSuccLimit L]
          exact Ordinal.iSup_le fun u=>(J u.1 u.2 (u.2.trans RA)).2
    · have W : ω≤δ := omega0_le_of_isSuccLimit Lim
      let F := fun r : O=>(ω:O)^(edge a (n+1)+r)
      have N : IsNormal F := (isNormal_opow one_lt_omega0).comp (isNormal_add_right (edge a (n+1)))
      have G : bandMode n a δ=F δ := by rw [bandMode,bandExp,modeExp,if_neg W.not_gt]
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
        exact ⟨b,BZ,BA,u.2.trans D,BH,BE,((band_strict n b) u.2).le.trans Q⟩)).2.2.2


theorem threshold_closed {R : Rows} (hR : presents (·≤2) false R) :
    ∀ n : ℕ, ∀ {a : O},0<a → a≤nativeChainIndex 1 →
      (∀ z<a,∃ b,z<b ∧ b<a ∧ b∈nativeThreshold R n) →
      a∈nativeThreshold R n := by
  intro n
  induction n with
  | zero =>
    intro a AP AH C
    have D : Diagonal R a := diagonal_closed hR AP AH (fun z Z=>by
      obtain ⟨b,B,T,⟨BH,BE,Q⟩⟩ := C z Z
      rw [edge_one] at Q
      change diagonalPower b≤muVal R b at Q
      rw [diagonal_power_eq BE] at Q
      exact ⟨b,B,T,BH,BE,Q⟩)
    exact ⟨AH,D.2.1,by rw [edge_one]; change diagonalPower a≤muVal R a; rw [diagonal_power_eq D.2.1]; exact D.2.2⟩
  | succ n IH =>
    intro a AP AH C
    have NC : a∈nativeThreshold R n := IH AP AH (fun z Z=>by
      obtain ⟨b,B,T,⟨BH,BE,Q⟩⟩ := C z Z
      exact ⟨b,B,T,BH,BE,((isNormal_opow one_lt_omega0).monotone
        ((edge_strict BE).monotone (Nat.le_succ _))).trans Q⟩)
    have E := NC.2.1
    have Lim := NativeMuFirstLevel.eps_limit E AP
    let F := fun r : O=>(ω:O)^(edge a (n+1)+r)
    have NF : IsNormal F := (isNormal_opow one_lt_omega0).comp (isNormal_add_right _)
    refine ⟨AH,E,?_⟩
    rw [edge_succ]
    change F a≤muVal R a
    rw [NF.apply_of_isSuccLimit Lim]
    apply Ordinal.iSup_le
    intro u
    have D : u.1≤modeExp u.1 := by unfold modeExp; split; exact (lt_add_one _).le; exact le_rfl
    have H := band_host_closed hR n u.1 AP AH NC (fun z Z=>by
      obtain ⟨b,B,T,⟨BH,BE,Q⟩⟩ := C (max z u.1) (max_lt Z u.2)
      have UT := (le_max_right z u.1).trans_lt B
      have J : bandExp n b u.1≤edge b (n+1+1) := by
        rw [bandExp,edge_succ b (n+1)]
        exact (add_le_add_iff_left _).2 (modeExp_lt BE UT).le
      exact ⟨b,(le_max_left _ _).trans_lt B,T,UT,BH,BE,
        ((isNormal_opow one_lt_omega0).monotone J).trans Q⟩)
    exact (NF.monotone D).trans H.2.2.2

#print axioms band_host_closed
#print axioms threshold_closed
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalClosed
