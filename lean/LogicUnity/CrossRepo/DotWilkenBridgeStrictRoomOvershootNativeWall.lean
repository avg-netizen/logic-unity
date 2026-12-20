import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomDoubleGrid

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootNativeWall
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeStrictRoomOvershootIndex DotWilkenBridgeStrictRoomOvershootSolved
open DotWilkenBridgeStrictRoomDoubleGrid DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeWideTailGeometry DotWilkenBridgePacketDescent
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open RnCarlsonIncompressible (covering_lt_of_rowOne)
open RnSerialCalibration (rows2_rows1)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2100000
theorem extra_grid_reflects {R : Rows} (hR : presents (· ≤ 2) false R)
    {a x e : O} (AA : a < A) (K : kappaVal R a=a) (L : e < lhVal a)
    (H : ExtraGrid R x e) :
    ∃ y f,f < a ∧ ExtraGrid R y f := by
  obtain ⟨y,z,s,d,⟨xy,yz,zs,sd,Ry,Rz,Rd,RS⟩,de,R2e⟩ := H
  let V : Finset O := insert x (insert y (insert z (insert s (insert d {e}))))
  have X : x∈V := by simp [V]
  have Y : y∈V := by simp [V]
  have Z : z∈V := by simp [V]
  have S : s∈V := by simp [V]
  have D : d∈V := by simp [V]
  have E : e∈V := by simp [V]
  have BL (t : O) (T : t∈V) : t < lhVal a := by
    simp only [V,Finset.mem_insert,Finset.mem_singleton] at T
    rcases T with rfl|rfl|rfl|rfl|rfl|rfl
    · exact xy.trans (yz.trans (zs.trans (sd.trans (de.trans L))))
    · exact yz.trans (zs.trans (sd.trans (de.trans L)))
    · exact zs.trans (sd.trans (de.trans L))
    · exact sd.trans (de.trans L)
    · exact de.trans L
    · exact L
  have Reach : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR AA).2.1.1
  rw [K] at Reach
  obtain ⟨g,C,Bg,_⟩ := covering_lt_of_rowOne hR Reach BL
  exact ⟨g x,g e,Bg _ E,g y,g z,g s,g d,
    ⟨C.1 _ X _ Y xy,C.1 _ Y _ Z yz,C.1 _ Z _ S zs,C.1 _ S _ D sd,
      C.2.2 _ X _ Y Ry,C.2.2 _ X _ Z Rz,C.2.2 _ X _ D Rd,C.2.1 _ Y _ S RS⟩,
    C.1 _ D _ E de,C.2.2 _ X _ E R2e⟩

theorem extra_grid_normalizes_to_overshoot {R : Rows} (hR : presents (· ≤ 2) false R)
    {x e : O} (EH : e < nativeChainIndex 1) (H : ExtraGrid R x e) :
    ∃ b < e,Overshoot R b := by
  obtain ⟨y,z,s,d,⟨xy,yz,zs,sd,Ry,Rz,Rd,Rys⟩,de,R2e⟩ := H
  have T : WeakRoof R x y z s e := ⟨⟨xy,yz,zs,Ry,Rz,Rys⟩,(sd.trans de).le,rows2_rows1 hR R2e⟩
  obtain ⟨b,BH,E,k,K,L,C,D,EE,EW⟩ := normalize_weak_roof_below_three_chain hR e EH T
  have bA := BH.trans (nativeChainIndex_lt_A 1)
  have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH.le E
  have TL := weakRoof_map (f:=fun t : O=>t-k) T L
  have Xd := (xy.trans (yz.trans (zs.trans sd))).le
  have Xe := Xd.trans de.le
  have de' := (L d e Xd de.le Xe le_rfl).1.2 de
  have sd' := (L s d (xy.trans (yz.trans zs)).le (sd.trans de).le Xd de.le).1.2 sd
  have R2d := (L x d le_rfl Xe Xd de.le).2.2.2 Rd
  have R2e' := (L x e le_rfl Xe Xe le_rfl).2.2.2 R2e
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨q,Q,Bar⟩ := (mem_compI_iff_exists_blockJBar hR a1 bA ai).1 C
  have Rq := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 bA ai Q).2 ⟨Bar,D⟩
  have Xq : nuVal R b q=x-k := (in_bar_lower Bar).antisymm (le_of_not_gt fun J=>
    no_proper_three_chain_below_native_first_host hR
      (((TL.1.2.1.trans (TL.1.2.2.1.trans_le TL.2.1)).trans_le EE).trans EH)
      J TL.1.1 Rq TL.1.2.2.2.1)
  obtain ⟨⟨X,Y,Z,A,B,RS⟩,_,_⟩ := TL
  have Pent : BeyondCyclePat R (nuVal R b q) (y-k) (z-k) (s-k) (d-k) :=
    Xq.symm ▸ ⟨X,Y,Z,sd',A,B,R2d,RS⟩
  have XT : ExtraGrid R (nuVal R b q) (e-k) :=
    ⟨y-k,z-k,s-k,d-k,Pent,de',by rw [Xq]; exact R2e'⟩
  have W := extra_grid_forces_overshoot hR BH.le E Q XT
  have Lb := ((le_kappaVal hR bA).trans C.1).trans_lt ((X.trans (Y.trans (Z.trans (sd'.trans de')))).trans_le EE)
  have S : b^ω < muVal R b := (idx_power E).symm.trans_lt
    (((isNormal_opow one_lt_omega0).strictMono (lt_add_one (b*ω))).trans W)
  exact ⟨b,Lb,⟨BH.le,E,S⟩,W⟩


theorem first_overshoot_native_mu_and_wall {R : Rows} (hR : presents (· ≤ 2) false R) :
    let a := secondCoefficientPoint
    let q := secondRestartIndex a
    let d := nuVal R a q+a*(a*ω+3)
    muVal R a=q ∧ lhVal a=d := by
  let a := secondCoefficientPoint
  let q := secondRestartIndex a
  let v := nuVal R a q
  let d := v+a*(a*ω+3)
  have Min := first_native_overshoot_is_second_coefficient hR
  obtain ⟨⟨AH,E,_⟩,ST⟩ := Min.1
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K : kappaVal R a=a := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨Q,X,Top⟩ := actual_double_grid_crest hR aA E ST
  rw [K] at X Top
  have DT : d ≤ lhVal a := Top.trans (nuVal_le_lh2_le_lhVal hR a1 aA ai Q).2.1
  have W : lhVal a=d := (le_of_not_gt fun W=>by
    obtain ⟨x,e,EA,XT⟩ := extra_grid_reflects hR aA K W X
    obtain ⟨b,BE,B⟩ := extra_grid_normalizes_to_overshoot hR (EA.trans_le AH) XT
    exact (BE.trans EA).not_ge (Min.2 B)).antisymm DT
  have MU : muVal R a ≤ q := le_of_not_gt fun LT=>by
    have G : lh2 R v < lhVal a :=
      (lt_add_of_pos_right _ (native_kappa_gt_one hR aA E).pos).trans_le
        ((nuVal_succ_eq_lh2_add_kappa hR a1 aA ai LT).symm.trans_le
          (nuVal_mem_nuSet hR a1 aA ai (add_one_le_of_lt LT)).1.2)
    exact G.not_ge (W.trans_le Top)
  exact ⟨MU.antisymm Q,W⟩

#print axioms extra_grid_normalizes_to_overshoot
#print axioms first_overshoot_native_mu_and_wall
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootNativeWall
