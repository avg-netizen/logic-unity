import LogicUnity.CrossRepo.DotWilkenBridgeLimitCapRelative
import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakNormalize

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitCapMarker
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnSerialCalibration (rows2_rows1)
open RnKappaIndex (laws)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeLimitStrictGrid
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartLimit DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeLimitCapRelative
open DotWilkenBridgePowerCapBaseChange
open RnCarlsonIncompressible (covering_lt_of_rowOne)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 3000000

/-- A signed moving pentagon and a later genuine row-one movement
from a grid point. No negative edge is needed. -/
def LimitMark (R : Rows) (x e : O) : Prop :=
  ∃ y z s d p, BeyondCyclePat R x y z s d ∧ d < p ∧ p < e ∧ R 2 x p ∧ R 1 p e ∧ R 1 x e

theorem reflect_limit_mark {R : Rows} (hR : presents (·≤2) false R)
    {a t L : O} (H : R 1 a L) (T : t < L) (J : ∃ x,0 < x ∧ LimitMark R x t) :
    ∃ e < a,∃ x,0 < x ∧ LimitMark R x e := by
  obtain ⟨x,X,Y,Z,S,D,P,F,DP,PT,RP,RE,RT⟩ := J
  let S0 : Finset O := {0,x,Y,Z,S,D,P,t}
  have mem0 : (0:O)∈S0 := by simp [S0]
  have memx : x∈S0 := by simp [S0]
  have memy : Y∈S0 := by simp [S0]
  have memz : Z∈S0 := by simp [S0]
  have mems : S∈S0 := by simp [S0]
  have memd : D∈S0 := by simp [S0]
  have memp : P∈S0 := by simp [S0]
  have memt : t∈S0 := by simp [S0]
  have SL (z : O) (Z : z∈S0) : z < L := by
    simp only [S0,Finset.mem_insert,Finset.mem_singleton] at Z
    have D0 := DP.trans (PT.trans T)
    have S1 := F.2.2.2.1.trans D0
    have Z1 := F.2.2.1.trans S1
    have Y1 := F.2.1.trans Z1
    rcases Z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact X.trans (F.1.trans Y1)
    · exact F.1.trans Y1
    · exact Y1
    · exact Z1
    · exact S1
    · exact D0
    · exact PT.trans T
    · exact T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H SL
  have f0 := (FL _ mem0).antisymm zero_le
  refine ⟨f t,FA _ memt,f x,?_,f Y,f Z,f S,f D,f P,?_,C.1 _ memd _ memp DP,C.1 _ memp _ memt PT,
    C.2.2 _ memx _ memp RP,C.2.1 _ memp _ memt RE,C.2.1 _ memx _ memt RT⟩
  · simpa only [f0] using C.1 _ mem0 _ memx X
  · exact ⟨C.1 _ memx _ memy F.1,C.1 _ memy _ memz F.2.1,C.1 _ memz _ mems F.2.2.1,
      C.1 _ mems _ memd F.2.2.2.1,C.2.2 _ memx _ memy F.2.2.2.2.1,
      C.2.2 _ memx _ memz F.2.2.2.2.2.1,C.2.2 _ memx _ memd F.2.2.2.2.2.2.1,
      C.2.1 _ memy _ mems F.2.2.2.2.2.2.2⟩

theorem normalized_limit_mark_forces_limit {R : Rows} (hR : presents (·≤2) false R)
    {x e : O} (B : e < nativeChainIndex 1) (X : 0 < x) (J : LimitMark R x e) :
    ∃ b < e,b ≤ nativeChainIndex 1 ∧ IsEps b ∧ limitPhaseIndex b ≤ muVal R b := by
  obtain ⟨y,z,s,d,p,F,DP,PE,RP,RE,RT⟩ := J
  obtain ⟨N⟩ := normalized_layer_fan hR B X (show GridFan R x y z s 0 d from F)
    (DP.trans PE).le RT
  let b := N.a
  let k := N.shift
  let ξ := N.ξ
  let v := nuVal R b ξ
  obtain ⟨BH,E,Phase⟩ := N.phase
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have bp := b1.pos
  refine ⟨b,N.base_lt,BH,E,?_⟩
  have L := N.local_iso
  have XD := (F.1.trans (F.2.1.trans (F.2.2.1.trans F.2.2.2.1))).le
  have XP := XD.trans_lt DP
  have XE := (XP.trans PE).le
  have RP0 : R 2 v (p-k) := by
    change R 2 (nuVal R N.a N.ξ) (p-N.shift)
    rw [N.start]
    exact (L x p le_rfl XE XP.le PE.le).2.2.2 RP
  have PE0 : p-k < e-k := (L p e XP.le PE.le XE le_rfl).1.2 PE
  have RE0 : R 1 (p-k) (e-k) := (L p e XP.le PE.le XE le_rfl).2.1.2 RE
  have DP0 : d-k < p-k := (L d p XD (DP.trans PE).le XP.le PE.le).1.2 DP
  have Pbar := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi N.admitted).1 RP0).1
  have DPd := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi N.admitted).1 RP0).2
  have DV := (nuVal_mem_nuSet hR b1 AA bi N.admitted).2.1
  obtain ⟨j,P0⟩ := on_grid (native_kappa_gt_one hR AA E).pos DV DPd (in_bar_lower Pbar)
  have P0' : p-k=v+b*j := by rwa [K] at P0
  have Lower := fan_top_grid_lower hR AA E N.admitted N.fan
  change v+kappaVal R b*(phaseExp b 0+1) ≤ d-k at Lower
  rw [K] at Lower
  have J0 : b*ω < j := by
    have Q := (add_lt_add_iff_left v).1 ((Lower.trans_lt DP0).trans_eq P0')
    have J := (mul_lt_mul_iff_right₀ bp).1 Q
    have C : b*ω<phaseExp b 0 := by
      simpa only [phaseExp,Nat.cast_zero,add_zero] using (lt_add_one (b*ω))
    exact (C.trans_le le_self_add).trans J
  have p1_le : (p-k)+1 ≤ e-k := add_one_le_of_lt PE0
  have p1B : (p-k)+1∈blockJBar R b ξ := by
    rcases N.admitted.lt_or_eq with I|I
    · have I : ξ<muVal R b := I
      rw [blockJBar,if_pos I]
      refine ⟨(in_bar_lower Pbar).trans le_self_add,?_⟩
      have pp := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR b1 AA bi N.admitted).1 RP0).1.2
      have HH := nuVal_succ_eq_lh2_add_kappa hR b1 AA bi I
      have W := (((add_lt_add_iff_left (p-k)).2 (native_kappa_gt_one hR AA E)).trans_le
        (add_le_add_left pp _)).trans_eq HH.symm
      exact W
    · have I : ξ=muVal R b := I
      rw [blockJBar,if_neg I.not_lt]
      exact ⟨(in_bar_lower Pbar).trans le_self_add,p1_le.trans N.endpoint⟩
  have RR : R 1 (p-k) (p-k+1) := (laws hR).between RE0 le_self_add p1_le
  have p1B' : v+kappaVal R b*j+1∈blockJBar R b ξ := by rwa [K,←P0'] 
  have Rel := (native_grid_to_residual hR AA E N.admitted (i:=j) J0.bot_lt
    (native_kappa_gt_one hR AA E) p1B').1.1 (by rwa [K,←P0'])
  rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1] at Rel
  have J1 : limitExp b ≤ j := le_of_not_gt fun C=>
    relative_finite_successor_cells_cannot_move E J0 C (lt_add_one (b*j)) Rel
  by_contra! M
  have qN : phaseIndex b 0 ≤ muVal R b := Phase
  obtain ⟨η,_,MU⟩ := muVal_exists_opow hR AA E
  have ηL : η < limitExp b := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (MU.symm.trans_lt M)
  have ηP : b*ω<η := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1
    (((isNormal_opow one_lt_omega0).strictMono
      (show b*ω<phaseExp b 0 by simpa only [phaseExp,Nat.cast_zero,add_zero] using lt_add_one (b*ω))).trans_le
      (qN.trans_eq MU))
  obtain ⟨r,Q⟩ := exists_add_of_le ηP.le
  have rω : r < ω := (add_lt_add_iff_left _).1 (Q.symm.trans_lt ηL)
  have rp : 0 < r := pos_of_ne_zero fun Z=>ηP.ne (Q.trans (by rw [Z,add_zero])).symm
  obtain ⟨m,MM⟩ := Ordinal.lt_omega0.1 rω
  have MP : 0 < m := by exact_mod_cast (MM ▸ rp)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero MP.ne'
  have QN : muVal R b=phaseIndex b n := by rw [MU,Q,MM,Nat.cast_succ,phaseIndex,phaseExp,add_assoc]
  have QL : phaseExp b n+2<limitExp b := by
    have Y := isSuccLimit_omega0.add_one_lt (isSuccLimit_omega0.add_one_lt
      (isSuccLimit_omega0.add_one_lt (natCast_lt_omega0 n)))
    have Z : (n:O)+1+2<ω := by
      rwa [show (n:O)+1+2=(n:O)+1+1+1 by rw [add_assoc ((n:O)+1),one_add_one_eq_two]]
    rw [phaseExp,limitExp,add_assoc (b*ω),add_assoc (b*ω)]
    exact (add_lt_add_iff_left _).2 (by simpa only [←add_assoc] using Z)
  have pH : v+b*(limitExp b) ≤ p-k := P0'.symm ▸ ((add_le_add_iff_left _).2 (mul_le_mul_right J1 _))
  rcases N.admitted.lt_or_eq with I|I
  · have Width := phase_small_exponents_bound_width hR AA E QN.le I
    have Way := nuWidth_endpoint hR AA E I
    rw [K] at Width
    have P1 : p-k∈blockJBar R b ξ := Pbar
    have J : ξ<muVal R b := I
    rw [blockJBar,if_pos J,←Way] at P1
    have Extra : phaseExp b n+1 < limitExp b := by
      have X : phaseExp b n+1 < phaseExp b n+2 := by
        rw [←one_add_one_eq_two,←add_assoc]
        exact lt_add_one _
      exact X.trans QL
    have Y := (add_lt_add_iff_left v).2 ((isNormal_mul_right bp).strictMono Extra)
    exact Y.not_ge (pH.trans (P1.2.le.trans ((add_le_add_iff_left v).2 Width)))
  · have Wall := phase_wall_before_next_cell hR BH E QN
    have PP := ((mem_compI_iff_exists_blockJBar hR b1 AA bi).2 ⟨ξ,N.admitted,Pbar⟩).2
    have U : phaseCrest R b n+b < v+b*limitExp b := by
      rw [phaseCrest,phaseSpan,←QN,←I,add_assoc,←mul_add_one,add_assoc,one_add_one_eq_two]
      exact (add_lt_add_iff_left v).2 ((isNormal_mul_right bp).strictMono QL)
    exact Wall.not_ge (U.le.trans (pH.trans PP))

#print axioms reflect_limit_mark
#print axioms normalized_limit_mark_forces_limit
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitCapMarker
