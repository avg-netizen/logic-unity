import LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapRaw
import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomNormalize

namespace LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapDetector
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeGridCoordinates
open DotWilkenBridgeMixedCapGeometry
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open DotWilkenBridgeLimitWeakNormalize DotWilkenBridgeDiagonalCapRaw
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5500000

def LaterGridCarry (R : Rows) (x t : O) : Prop :=
  ∃ y z s d p,BeyondCyclePat R x y z s d ∧ d<p ∧ p<t ∧ R 2 x p ∧ R 2 x t ∧ R 1 p t ∧ R 1 x t

theorem grid_coeff_bound_up_to_diagonal {R : Rows} (hR : presents (·≤2) false R)
    {a Δ p ξ j : O} (AA : a < A) (E : IsEps a) (HP : ω ≤ Δ) (HB : Δ ≤ a)
    (Cut : phaseIndex a 0 ≤ muVal R a) (Small : muVal R a < mixedIndex a Δ)
    (Q : ξ ≤ muVal R a) (B : p∈blockJBar R a ξ)
    (Grid : p=nuVal R a ξ+kappaVal R a*j) :
    j < cutExp a Δ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  let k := kappaVal R a
  let cap := cutExp a Δ
  have kp := (DotAnswerCoreWall.native_kappa_gt_one hR AA E).pos
  let lim := cutExp a ω
  have Lam : IsSuccLimit lim := cutExp_limit a isSuccLimit_omega0
  have LC : lim ≤ cap := (add_le_add_iff_left _).2 HP
  have Delta : Δ≤a := HB
  obtain ⟨u,_,HU⟩ := muVal_exists_opow hR AA E
  have U : u < cap := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (HU.symm.trans_lt Small)
  rcases Q.lt_or_eq with I|I
  · have W : nuWidth R a ξ < k*cap := by
      rcases eq_zero_or_pos ξ with rfl|P
      · have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai I
        have E0 := nuWidth_endpoint hR AA E I
        rw [lh2_nuVal_zero hR a1 AA ai] at V
        rw [nuVal_zero hR a1 AA ai] at E0
        have EQ := add_left_cancel (E0.trans V)
        rw [EQ]
        have O1 := Lam.add_one_lt Lam.pos
        rw [zero_add] at O1
        exact (mul_one k).symm.trans_lt ((isNormal_mul_right kp).strictMono (O1.trans_le LC))
      · obtain ⟨ζ,f,F⟩ := exact_last_power P
        have D : (ω:O)^ζ ≤ ξ := by
          rw [F]
          conv_lhs => rw [←mul_one ((ω:O)^ζ)]
          exact mul_le_mul_right (one_le_iff_pos.2 (lt_add_one f).bot_lt) _
        have N := D.trans_lt I
        have ζU := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (N.trans_eq HU)
        have ζB := ζU.trans U
        have W : nuWidth R a ξ=k*powerWidthIdx R a ζ := by
          have H : ξ=(ω:O)^ζ*f+(ω:O)^ζ := F.trans (mul_add_one _ _)
          rw [H,nuWidth_shift hR AA E (opow_pos _ omega0_pos) (H ▸ I),
            ←powerWidthIdx_mul hR AA E N]
        rw [W]
        apply (isNormal_mul_right kp).strictMono
        rcases lt_or_ge ζ (a*ω) with Z|Z
        · have C := powerCap_first_cycles hR AA E Z N
          have J : powerWidthIdx R a ζ=ζ+1 := mul_left_cancel₀ a1.pos.ne' C
          rw [J]
          have W : ζ<lim := Z.trans (lt_add_of_pos_right _ omega0_pos)
          exact (Lam.add_one_lt W).trans_le LC
        · obtain ⟨r,RR⟩ := exists_add_of_le Z
          have RA : r<a := ((add_lt_add_iff_left _).1 (RR.symm.trans_lt ζB)).trans_le Delta
          have H : mixedIndex a r<muVal R a := by
            change (ω:O)^cutExp a r<muVal R a
            simpa only [cutExp,←RR] using N
          rcases lt_or_ge r ω with R0|R0
          · have T := transfinite_tail_powerCap_bound hR AA E r RA H
            have C : powerWidthIdx R a ζ≤ζ+2 := by
              have T' : a*powerWidthIdx R a ζ≤a*(ζ+2) := by
                change powerCap R a ζ≤a*(ζ+2)
                simpa only [cutExp,←RR] using T
              exact (mul_le_mul_iff_right₀ a1.pos).1 T'
            have ZL : ζ<lim := RR.trans_lt ((add_lt_add_iff_left _).2 R0)
            exact C.trans_lt (by
              rw [←one_add_one_eq_two,←add_assoc]
              exact (Lam.add_one_lt (Lam.add_one_lt ZL)).trans_le LC)
          · have H := mixed_powerCap_exact hR AA E r R0 RA H
            have J : powerWidthIdx R a ζ=ζ+1 := by
              have J : a*powerWidthIdx R a ζ=a*(ζ+1) := by
                change powerCap R a ζ=a*(ζ+1)
                simpa only [cutGrid,cutExp,←RR,mul_add_one] using H
              exact mul_left_cancel₀ a1.pos.ne' J
            rw [J]
            exact (add_one_le_of_lt ζU).trans_lt U
    have PP : p< v+nuWidth R a ξ := by
      unfold blockJBar at B
      rw [if_pos I,←nuWidth_endpoint hR AA E I] at B
      exact B.2
    rw [Grid] at PP
    exact (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left v).1
      (PP.trans ((add_lt_add_iff_left v).2 W)))
  · have AP : (a*ω) < u := by
      have C : a*ω < phaseExp a 0 := by
        simpa only [phaseExp,Nat.cast_zero,add_zero] using lt_add_one (a*ω)
      exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1
        (((isNormal_opow one_lt_omega0).strictMono C).trans_le (Cut.trans_eq HU))
    obtain ⟨r,RR⟩ := exists_add_of_le AP.le
    have RB : r < a := ((add_lt_add_iff_left _).1 (RR.symm.trans_lt U)).trans_le Delta
    have EQ : muVal R a=mixedIndex a r := HU.trans (congrArg ((ω:O)^·) RR)
    have V : liftChart R a v (a*j)=p := by
      rw [←add_zero (a*j),lift_mul_add a1.pos,kappaVal_zero hR,add_zero,Grid]
    have Wall := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2
    have L := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (V.trans_le Wall)
    have T : a*j ≤ terminalCap R a (cutExp a r) := by
      change a*j≤lowerChart R a (nuVal R a (mixedIndex a r)) (lhVal a)
      rw [←EQ,←I]
      
      exact L
    have rC : cutExp a r<cap := RR.symm.trans_lt U
    rcases lt_or_ge r ω with R0|R0
    · have W : cutExp a r<lim := (add_lt_add_iff_left _).2 R0
      have Y : cutExp a r+3<lim := by
        have A := Lam.add_one_lt (Lam.add_one_lt (Lam.add_one_lt W))
        rwa [add_assoc (cutExp a r+1),one_add_one_eq_two,
          add_assoc,show (1:O)+2=3 by norm_num] at A
      exact (mul_lt_mul_iff_right₀ a1.pos).1 (T.trans_lt
        ((tail_terminal_cap_bound hR AA E RB EQ).trans
          ((isNormal_mul_right a1.pos).strictMono (Y.trans_le LC))))
    · exact (mul_lt_mul_iff_right₀ a1.pos).1 (T.trans_lt
        ((mixed_terminal_cap_bound hR AA E R0 RB EQ).2.trans_le
          (mul_le_mul_right (add_one_le_of_lt rC) a)))

theorem later_carry_forces_diagonal_power {R : Rows} (hR : presents (·≤2) false R)
    {x t : O} (TH : t<nativeChainIndex 1) (X : 0<x) (H : LaterGridCarry R x t) :
    ∃ b<t,b≤nativeChainIndex 1 ∧ IsEps b ∧ diagonalPower b≤muVal R b := by
  obtain ⟨y,z,s,d,p,F,DP,PT,RP,RT,RPt,RXt⟩ := H
  obtain ⟨N⟩ := normalized_layer_fan hR TH X (show GridFan R x y z s 0 d from F) (DP.trans PT).le RXt
  let b := N.a
  let k := N.shift
  let ξ := N.ξ
  let v := nuVal R b ξ
  obtain ⟨BH,E,Cut⟩ := N.phase
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have XD := (F.1.trans (F.2.1.trans (F.2.2.1.trans F.2.2.2.1))).le
  have XP := XD.trans_lt DP
  have XT := (XP.trans PT).le
  let L := N.local_iso
  have RP0 : R 2 v (p-k) := by
    change R 2 (nuVal R N.a N.ξ) (p-N.shift)
    rw [N.start]
    exact (L x p le_rfl XT XP.le PT.le).2.2.2 RP
  have RT0 : R 2 v (t-k) := by
    change R 2 (nuVal R N.a N.ξ) (t-N.shift)
    rw [N.start]
    exact (L x t le_rfl XT XT le_rfl).2.2.2 RT
  have RE := (L p t XP.le PT.le XT le_rfl).2.1.2 RPt
  have P0 := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi N.admitted).1 RP0)
  have T0 := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi N.admitted).1 RT0)
  have V := (nuVal_mem_nuSet hR b1 AA bi N.admitted).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  obtain ⟨i,IP⟩ := on_grid KP V P0.2 (in_bar_lower P0.1)
  obtain ⟨j,JT⟩ := on_grid KP V T0.2 (in_bar_lower T0.1)
  have IL : i<j := (mul_lt_mul_iff_right₀ KP).1 ((add_lt_add_iff_left v).1
    (IP.symm.trans_lt (((L p t XP.le PT.le XT le_rfl).1.2 PT).trans_eq JT)))
  have Lower := fan_top_grid_lower hR AA E N.admitted N.fan
  have DP0 := (L d p XD (DP.trans PT).le XP.le PT.le).1.2 DP
  have J0 : b*ω < i := by
    have H := (mul_lt_mul_iff_right₀ KP).1 ((add_lt_add_iff_left v).1 ((Lower.trans_lt DP0).trans_eq IP))
    change phaseExp b 0+1 < i at H
    rw [phaseExp,Nat.cast_zero,add_zero] at H
    exact (le_self_add.trans le_self_add).trans_lt H
  refine ⟨b,N.base_lt,BH,E,le_of_not_gt ?_⟩
  intro Small
  have ITop := grid_coeff_bound_up_to_diagonal hR AA E (omega0_le_of_opow_self E) le_rfl
    Cut Small N.admitted P0.1 IP
  obtain ⟨r,Ri⟩ := exists_add_of_le J0.le
  have Rp : 0<r := (add_lt_add_iff_left (b*ω)).1 ((add_zero _).trans_lt (J0.trans_eq Ri))
  have Rb : r<b := (add_lt_add_iff_left _).1 (Ri.symm.trans_lt ITop)
  have TB : v+kappaVal R b*j+kappaVal R 0∈blockJBar R b ξ := by
    rw [kappaVal_zero hR,add_zero,←JT]; exact T0.1
  have KP0 : kappaVal R 0<kappaVal R b := by rw [kappaVal_zero hR]; exact KP
  have RR := (native_grid_to_residual hR AA E N.admitted (zero_le.trans_lt J0) KP0 TB).1.1
  have Raw := RR (by rw [kappaVal_zero hR,add_zero,←JT,←IP]; exact RE)
  have Z0 : kIndex (kappaVal R 0)=0 := kIndex_kappaVal hR AA.pos
  rw [Z0,add_zero] at Raw
  change rel1 b (b*i) (b*j) at Raw
  rw [Ri] at Raw
  exact earlier_diagonal_tail_grid_cannot_reach_next E Rp Rb
    (by rw [cutGrid,cutExp,←Ri,←mul_add_one]; exact mul_le_mul_right (add_one_le_of_lt IL) b) Raw

theorem reflect_later_grid_carry {R : Rows} (hR : presents (·≤2) false R)
    {a t L : O} (H : R 1 a L) (T : t<L) (I : ∃ x,0<x ∧ LaterGridCarry R x t) :
    ∃ e<a,∃ x,0<x ∧ LaterGridCarry R x e := by
  obtain ⟨x,X,y,z,s,d,p,F,DP,PT,RP,RT,RE,RX⟩ := I
  let Y : Finset O := {0,x,y,z,s,d,p,t}
  have m0 : (0:O)∈Y := by simp [Y]
  have mx : x∈Y := by simp [Y]
  have my : y∈Y := by simp [Y]
  have mz : z∈Y := by simp [Y]
  have ms : s∈Y := by simp [Y]
  have md : d∈Y := by simp [Y]
  have mp : p∈Y := by simp [Y]
  have mt : t∈Y := by simp [Y]
  have TL (u : O) (U : u∈Y) : u<L := by
    simp only [Y,Finset.mem_insert,Finset.mem_singleton] at U
    have P0 := PT.trans T
    have D0 := DP.trans P0
    have S0 := F.2.2.2.1.trans D0
    have Z0 := F.2.2.1.trans S0
    have Y0 := F.2.1.trans Z0
    have X0 := F.1.trans Y0
    rcases U with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact X.trans X0
    · exact X0
    · exact Y0
    · exact Z0
    · exact S0
    · exact D0
    · exact P0
    · exact T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H TL
  have f0 := (FL _ m0).antisymm zero_le
  have fx : 0<f x := by simpa only [f0] using C.1 _ m0 _ mx X
  exact ⟨f t,FA _ mt,f x,fx,f y,f z,f s,f d,f p,
    ⟨C.1 _ mx _ my F.1,C.1 _ my _ mz F.2.1,C.1 _ mz _ ms F.2.2.1,C.1 _ ms _ md F.2.2.2.1,
      C.2.2 _ mx _ my F.2.2.2.2.1,C.2.2 _ mx _ mz F.2.2.2.2.2.1,
      C.2.2 _ mx _ md F.2.2.2.2.2.2.1,C.2.1 _ my _ ms F.2.2.2.2.2.2.2⟩,
    C.1 _ md _ mp DP,C.1 _ mp _ mt PT,C.2.2 _ mx _ mp RP,C.2.2 _ mx _ mt RT,
    C.2.1 _ mp _ mt RE,C.2.1 _ mx _ mt RX⟩

#print axioms grid_coeff_bound_up_to_diagonal
#print axioms later_carry_forces_diagonal_power
#print axioms reflect_later_grid_carry
end
end LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapDetector
