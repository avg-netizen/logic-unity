import LogicUnity.CrossRepo.DotWilkenArbitraryBandCopy

/-!
# Successor room from cofinal supply and saturation of the terminal cell

Adapted from `DotWilkenBridgeMixedRoomRecurrence`.
-/

namespace LogicUnity.CrossRepo.DotWilkenArbitraryBandClimb
open DotWilkenArbitraryBandRoom DotWilkenArbitraryBandCopy DotWilkenMovingCoefficientRaw
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapAll
open DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open DotWilkenBridgeMixedRoomNormalize
open RnCanonicalValueLimit
open DotWilkenBridgeUniformRestartSuccessor DotWilkenBridgeUniformRestartCore
open AnswerCoreFirstChainThreshold
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 5500000

theorem arb_room_mono {R : Rows} {c : O} {a δ x y : O} (Y : ArbRoom c R a δ y) (XY : x≤y) :
    ArbRoom c R a δ x := ⟨XY.trans_lt Y.1,((add_le_add_iff_left _).2 XY).trans Y.2⟩

theorem arb_room_successor_of_cofinal {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ r : O} (M : ArbHost c R δ a) (wall : ArbRoom c R a δ r)
    (Donors : ∀ z<a,∃ b,z<b ∧ b<a ∧ ArbHost c R δ b ∧ ArbRoom c R b δ r) :
    ArbRoom c R a δ (r+1) := by
  obtain ⟨PC,CA,D,AH,E,S⟩ := M
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  let d := arbCrest c R a δ+r
  have DC : d+1<Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (wall.2.trans_lt (lhVal_lt_coreBound AA))
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have AV : a≤d+1 := K.symm.trans_le ((nuVal_mem_nuSet hR a1 AA ai S).1.1.trans
    (le_self_add.trans (le_self_add.trans (lt_add_one d).le)))
  have Supply (z : O) (Z : z<a) : ∃ b,z<b ∧ b<a ∧ IsEps b ∧ kappaVal R b=b ∧
      arbMode c b δ≤muVal R b ∧ ArbRoom c R b δ r := by
    obtain ⟨b,Bz,Ba,⟨_,_,BD,BH,B,Bs⟩,RB⟩ := Donors z Z
    exact ⟨b,Bz,Ba,B,HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH B,Bs,RB⟩
  have L := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR AA E K AV DC
    (fun F FB=>by
      obtain ⟨b,B,f,C,Top⟩ := arb_room_diagram_copy hR PC CA D AA E K S wall Supply F
        (fun y J=>⟨(FB y J).1,Order.lt_add_one_iff.1 (FB y J).2⟩)
      exact ⟨f,C.toCovering,fun y J=>(Top y J).2.trans_lt
        ((lhVal_lt_kappaVal_of_lt hR B AA).trans_eq K)⟩)
  have R1 : R 1 (kappaVal R a) (d+1) := by rw [K]; exact L
  exact ⟨(NativeMuFirstLevel.eps_limit E a1.pos).add_one_lt wall.1,
    by simpa only [d,add_assoc] using (kappaVal_spec hR AA).2.1.2 R1⟩

theorem arb_host_overshoot_iff_all_room {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ : O} (M : ArbHost c R δ a) :
    arbMode c a δ<muVal R a ↔ ∀ r<a,ArbRoom c R a δ r := by
  obtain ⟨PC,CA,D,AH,E,S⟩ := M
  refine ⟨fun Q _ H=>bandHigher_all_room hR AH E PC CA D Q H,?_⟩
  intro C
  rcases S.lt_or_eq with Q|Q
  · exact Q
  · have L := bandWall_before_next_cell hR AH E PC CA D Q.symm
    have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
    rw [(isNormal_add_right (arbCrest c R a δ)).apply_of_isSuccLimit Lim] at L
    exact (L.not_ge (Ordinal.iSup_le fun r=>(C r.1 r.2).2)).elim

theorem arb_room_at_kappa_iff_wall {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ x : O} (Base : ArbHost c R δ a) (X : x<a) :
    ArbRoom c R a δ (kappaVal R x) ↔ ArbRoom c R a δ (lhVal x) := by
  obtain ⟨PC,CA,D,AH,E,Q⟩ := Base
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Xr := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  have KP := kappaVal_le_lhVal hR (X.trans AA)
  refine ⟨?_,fun W=>arb_room_mono W KP⟩
  intro M
  rcases eq_zero_or_pos x with rfl|X0
  · simpa only [lhVal_zero,kappaVal_zero hR] using M
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let p := arbCrest c R a δ
  let v := nuVal R a (arbMode c a δ)
  have DV : kappaVal R a∣v := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Pd : a∣p := dvd_add (show a∣v from K ▸ DV)
    (dvd_mul_right a (arbGridExp c a δ))
  obtain ⟨j,J⟩ := Pd
  have PR : R 1 (p+kappaVal R x) (p+lhVal x) := by
    rw [J,←show kappaVal R a*j=a*j from congrArg (·*j) K]
    exact (smallInterval_recurrence hR a1 AA ai j _ _
      (X0.trans_le (le_kappaVal hR (X.trans AA))) KP (Xr.le.trans_eq K.symm)).1.2
      (kappaVal_spec hR (X.trans AA)).2.1.1
  have Root := (kappaVal_spec hR AA).2.1.1
  have LB : kappaVal R a≤p+kappaVal R x := (nuVal_mem_nuSet hR a1 AA ai Q).1.1.trans
    (le_self_add.trans le_self_add)
  exact ⟨Xr,(kappaVal_spec hR AA).2.1.2 ((laws hR).trans ((laws hR).between Root LB M.2) PR)⟩

#print axioms arb_room_mono
#print axioms arb_room_successor_of_cofinal
#print axioms arb_host_overshoot_iff_all_room
#print axioms arb_room_at_kappa_iff_wall
end
end LogicUnity.CrossRepo.DotWilkenArbitraryBandClimb
