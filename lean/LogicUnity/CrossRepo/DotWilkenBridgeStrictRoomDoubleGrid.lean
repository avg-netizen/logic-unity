import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictFull

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomDoubleGrid
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1 on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeNativeCellFold (in_bar_below_core bar_bounds in_bar_lower)
open RnKappaIndex (laws)
open RnCarlson2016Part1Sec2 (div_rem_unique)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeLimitStrictGrid DotWilkenBridgeStrictRoomCore
open DotWilkenBridgeStrictRoomOrder DotWilkenBridgeStrictRoomOvershootIndex
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomOvershootArithmetic
open DotWilkenBridgeWideTailGeometry DotWilkenBridgePacketDescent
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open RnCarlsonIncompressible (covering_lt_of_rowOne)
open RnSerialCalibration (rows2_rows1)
noncomputable section
set_option maxHeartbeats 2100000
theorem no_pentagon_below_strict_successor_of_mu_le {R : Rows}
    (hR : presents (· ≤ 2) false R) {a q x y z s d : O}
    (AA : a < A) (E : IsEps a) (M : muVal R a ≤ (ω:O)^(a*ω+1))
    (Q : q < muVal R a) (P : BeyondCyclePat R x y z s d)
    (D : d∈blockJBar R a q) (Y : kappaVal R a∣y)
    (Z : kappaVal R a∣z) (DD : kappaVal R a∣d) :
    False := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have kp := (native_kappa_gt_one hR AA E).pos
  let v := nuVal R a q
  let k := kappaVal R a
  have L := pentagon_top_ge_local_grid hR P AA E Q.le D Y Z DD
  have R2 := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q.le).2 ⟨D,DD⟩
  have DW := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 AA ai Q.le).1 R2 |>.1.2
  have Need : k*(a*ω+3) ≤ nuWidth R a q := by
    have W := add_le_add_left (L.trans DW) k
    change v+k*(a*ω+2)+k ≤ lh2 R v+k at W
    rw [add_assoc,←mul_add_one, add_assoc,show (2:O)+1=3 by norm_num,
      ←nuVal_succ_eq_lh2_add_kappa hR a1 AA ai Q,←nuWidth_endpoint hR AA E Q] at W
    exact (add_le_add_iff_left v).1 W
  have Up : nuWidth R a q ≤ k*(a*ω+2) := by
    rcases eq_zero_or_pos q with Z|Qp
    · have W := nuWidth_endpoint hR AA E Q
      have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai Q
      rw [Z,lh2_nuVal_zero hR a1 AA ai] at V
      rw [Z,nuVal_zero hR a1 AA ai] at W
      have EQ := (add_left_cancel (W.trans V)) 
      rw [Z,EQ]
      change k ≤ k*(a*ω+2)
      exact (mul_one k).symm.trans_le
        (mul_le_mul_right ((one_lt_two : (1:O) < 2).le.trans le_add_self) k)
    · obtain ⟨η,j,J⟩ := exact_last_power Qp
      have B : (ω:O)^η ≤ q := by
        rw [J]
        conv_lhs => rw [←mul_one ((ω:O)^η)]
        exact mul_le_mul_right (one_le_iff_pos.2 (lt_add_one j).bot_lt) _
      have Pq := B.trans_lt Q
      have EL : η ≤ a*ω := Order.lt_add_one_iff.1
        ((isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (Pq.trans_le M))
      have W : nuWidth R a q=k*powerWidthIdx R a η := by
        have U : q=(ω:O)^η*j+(ω:O)^η := J.trans (mul_add_one _ _)
        rw [U,nuWidth_shift hR AA E (opow_pos _ omega0_pos) (U ▸ Q),
          ←powerWidthIdx_mul hR AA E Pq]
      have Cap : powerWidthIdx R a η ≤ a*ω+2 := by
        rcases EL.lt_or_eq with LT|EQ
        · have H := powerCap_first_cycles hR AA E LT Pq
          change a*powerWidthIdx R a η=a*(η+1) at H
          rw [mul_left_cancel₀ a1.pos.ne' H]
          exact (add_one_le_of_lt LT).trans (le_self_add)
        · rw [EQ]
          have H := powerCap_cycle_limit_exact hR AA E (EQ ▸ Pq)
          exact (mul_left_cancel₀ a1.pos.ne' H).le
      exact W.trans_le (mul_le_mul_right Cap k)
  have T : a*ω+2 < a*ω+3 := by
    rw [show (3:O)=2+1 by norm_num,←add_assoc]
    exact lt_add_one _
  exact ((isNormal_mul_right kp).strictMono T).not_ge (Need.trans Up)

def secondRestartIndex (a : O) : O := (ω:O)^(a*ω+2)

def ExtraGrid (R : Rows) (x e : O) : Prop :=
  ∃ y z s d, BeyondCyclePat R x y z s d ∧ d < e ∧ R 2 x e

theorem second_restart_index_admitted {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (aA : a < A) (E : IsEps a) (H : restartIndex a < muVal R a) :
    secondRestartIndex a ≤ muVal R a := by
  obtain ⟨η,_,M⟩ := muVal_exists_opow hR aA E
  have J : a*ω+1 < η := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (H.trans_eq M)
  rw [M,secondRestartIndex,←show (1:O)+1=2 from one_add_one_eq_two,←add_assoc]
  exact (isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt J)

theorem extra_grid_forces_overshoot {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ e : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (I : ξ ≤ muVal R a) (T : ExtraGrid R (nuVal R a ξ) e) :
    restartIndex a < muVal R a := by
  by_contra! M
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨y,z,s,d,P,de,Re⟩ := T
  let Ch (w : O) := (rowTwo_nuVal_iff_mem_bar_dvd (x:=w) hR a1 aA ai I).1
  have Y := (Ch _ P.2.2.2.2.1).2
  have Z := (Ch _ P.2.2.2.2.2.1).2
  have D := Ch _ P.2.2.2.2.2.2.1
  have X := Ch _ Re
  rcases I.lt_or_eq with LT|EQ
  · exact no_pentagon_below_strict_successor_of_mu_le hR aA E M LT P D.1 Y Z D.2
  · have S := beyondCycle_requires_beyond_cycle_limit hR P aA E I D.1 Y Z D.2
    have Q := restart_index_admitted hR aA E ((idx_power E).symm.trans_lt S)
    have Mu := M.antisymm Q
    have U := exact_restart_wall_before_next_cell hR AH E Mu
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    have L := pentagon_top_ge_local_grid hR P aA E I D.1 Y Z D.2
    have Q4 := (nuVal_mem_nuSet hR a1 aA ai I).2.1
    obtain ⟨j,J⟩ := on_grid (native_kappa_gt_one hR aA E).pos Q4 D.2 (in_bar_lower D.1)
    obtain ⟨l,L0⟩ := on_grid (native_kappa_gt_one hR aA E).pos Q4 X.2 (in_bar_lower X.1)
    have J' : d=nuVal R a ξ+kappaVal R a*j := J
    have L' : e=nuVal R a ξ+kappaVal R a*l := L0
    have Lt : j < l := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR aA E).pos).1
      ((add_lt_add_iff_left _).1 (J'.symm.trans_lt (de.trans_eq L')))
    have Le : a*ω+2 ≤ j := (mul_le_mul_iff_right₀ (native_kappa_gt_one hR aA E).pos).1
      ((add_le_add_iff_left _).1 (L.trans_eq J'))
    have B : restartCrest R a+a ≤ e := by
      rw [L',K,EQ,Mu,restartCrest,add_assoc,←mul_add_one]
      exact add_le_add_right (mul_le_mul_right ((add_le_add_left Le 1).trans (add_one_le_of_lt Lt)) a) _
    have Wall := ((mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨ξ,I,X.1⟩).2
    exact U.not_ge (B.trans Wall)

theorem actual_double_grid_crest {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (aA : a < A) (E : IsEps a) (S : restartIndex a < muVal R a) :
    let q := secondRestartIndex a
    let v := nuVal R a q
    let d := v+kappaVal R a*(a*ω+3)
    q ≤ muVal R a ∧ ExtraGrid R v d ∧ d ≤ lh2 R v := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have kp := (native_kappa_gt_one hR aA E).pos
  let q := secondRestartIndex a
  let v := nuVal R a q
  let k := kappaVal R a
  let d := v+k*(a*ω+3)
  have Q := second_restart_index_admitted hR aA E S
  have C0 := powerCap_cycle_limit_exact hR aA E
    (((isNormal_opow one_lt_omega0).strictMono (lt_add_one (a*ω))).trans S)
  have C1 : powerCap R a (a*ω+1)=a*(a*ω+3) := by
    rw [powerCap_succ hR aA E S,C0,←mul_add_one,add_assoc]
    norm_num
  have L : d ≤ lh2 R v := by
    rcases Q.lt_or_eq with NT|EQ
    · have F : powerCap R a (a*ω+2)=a*(a*ω+4) := by
        have E2 : (a*ω+2)=(a*ω+1)+1 := by rw [add_assoc,one_add_one_eq_two]
        rw [E2,powerCap_succ hR aA E (E2 ▸ NT),C1,←mul_add_one,add_assoc]
        norm_num
      have I : powerWidthIdx R a (a*ω+2)=a*ω+4 := mul_left_cancel₀ ap.ne' F
      have W := nuWidth_endpoint hR aA E NT
      have U : nuVal R a ((ω:O)^(a*ω+2)+1)=lh2 R v+k :=
        nuVal_succ_eq_lh2_add_kappa hR a1 aA ai NT
      rw [secondRestartIndex,←powerWidthIdx_mul hR aA E NT,I,U] at W
      change v+k*(a*ω+4)=lh2 R v+k at W
      obtain ⟨j,J⟩ := on_grid kp (nuVal_mem_nuSet hR a1 aA ai Q).2.1
        (nuVal_le_lh2_le_lhVal hR a1 aA ai Q).2.2 (nuVal_le_lh2_le_lhVal hR a1 aA ai Q).1
      have F' : lh2 R v=v+k*j := J
      rw [F',add_assoc,←mul_add_one] at W
      have Eq : a*ω+4=j+1 := mul_left_cancel₀ kp.ne' (add_left_cancel W)
      have T : a*ω+3=j := Order.succ_injective
        (by rw [Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc,show (3:O)+1=4 by norm_num]; exact Eq)
      exact (congrArg (fun t : O=>v+k*t) T).trans_le F'.ge
    · have EQ' : (ω:O)^((a*ω+1)+1)=muVal R a := by
        rw [add_assoc,one_add_one_eq_two]; exact EQ
      obtain ⟨r,_,C⟩ := terminal_succ_cap hR aA E EQ'
      rw [C1] at C
      have A : a*(a*ω+3) ≤ terminalCap R a ((a*ω+1)+1) := C ▸ le_self_add
      have DL := (chart_adjunction hR aA E (nuVal_mem_nuSet hR a1 aA ai Q).1.2).2
        (show a*(a*ω+3) ≤ lowerChart R a v (lhVal a) by
          simpa only [v,q,secondRestartIndex,terminalCap,add_assoc,one_add_one_eq_two] using A)
      rw [←add_zero (a*(a*ω+3)),lift_mul_add ap,kappaVal_zero hR,add_zero] at DL
      have Bar : d∈blockJBar R a q := by rw [blockJBar,if_neg EQ.not_lt]; exact ⟨le_self_add,DL⟩
      have R := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai Q).2 ⟨Bar,
        dvd_add (nuVal_mem_nuSet hR a1 aA ai Q).2.1 (dvd_mul_right _ _)⟩
      exact ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aA ai Q).1 R).1.2
  have DB : d∈blockJBar R a q := blockJ_subset_blockJBar hR a1 aA ai Q ⟨le_self_add,L⟩
  let y := v+k*(a*ω)
  let z := v+k*(a*ω+1)
  let s := z+1
  let w := v+k*(a*ω+2)
  have vy : v < y := lt_add_of_pos_right _ (mul_pos kp (mul_pos ap omega0_pos))
  have yz : y < z := (add_lt_add_iff_left v).2 ((isNormal_mul_right kp).strictMono (lt_add_one _))
  have zs : z < s := lt_add_one z
  have sw : s<w := by
    have EQ : z+k=w := by
      change v+k*(a*ω+1)+k=v+k*(a*ω+2)
      rw [add_assoc,←mul_add_one,add_assoc,one_add_one_eq_two]
    exact ((add_lt_add_iff_left z).2 (native_kappa_gt_one hR aA E)).trans_eq EQ
  have wd : w < d := (add_lt_add_iff_left v).2 ((isNormal_mul_right kp).strictMono
    ((add_lt_add_iff_left _).2 (by exact_mod_cast (show 2 < 3 by decide : (2:Nat) < 3))))
  have Grid (j : O) (J : v+k*j ≤ d) : R 2 v (v+k*j) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai Q).2 ⟨bar_bounds DB le_self_add J,
      dvd_add (nuVal_mem_nuSet hR a1 aA ai Q).2.1 (dvd_mul_right _ _)⟩
  have RS : R 1 y s := by
    have SB := bar_bounds DB (vy.trans (yz.trans zs)).le (sw.trans wd).le
    have T := (native_grid_to_residual hR aA E Q (i:=a*ω) (mul_pos ap omega0_pos)
      (native_kappa_gt_one hR aA E) SB).1.2
    obtain ⟨_,W,_⟩ := relative_first_cycle_limit_exact_lh E
    simp only [relative_first_cycle_limit_ordinal E] at W
    rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1,mul_add_one] at T
    exact T W.1
  exact ⟨Q,⟨y,z,s,w,⟨vy,yz,zs,sw,Grid _ (yz.trans (zs.trans (sw.trans wd))).le,
    Grid _ (zs.trans (sw.trans wd)).le,Grid _ wd.le,RS⟩,wd,Grid _ le_rfl⟩,L⟩

#print axioms extra_grid_forces_overshoot
#print axioms actual_double_grid_crest
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomDoubleGrid
