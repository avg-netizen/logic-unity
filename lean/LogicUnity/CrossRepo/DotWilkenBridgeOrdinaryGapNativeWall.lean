import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryGapDegreeLandmarks

namespace LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryGapNativeWall
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence
open RnCarlsonRecurrence
open DotWilkenHeight
open DotWilkenBridgeNativeCellFold
open DotWilkenBridgeMarkedNativeCut
open DotWilkenBridgeCarryNormalForm DotWilkenBridgeAlignedPhase
open DotWilkenBridgeRelativeGridChainTowers (grid_sub)
open DotWilkenBridgePolyPhase (phase phase_power scale)
open DotWilkenBridgePacketDescent DotWilkenBridgePacketFanMinimum
open DotWilkenBridgeFiniteGuardReflection DotWilkenBridgePacketFanCofinality
open Wilken2021 (IsEps one_lt_of_eps)
open private no_grid_between_consecutive translate_grid_cell_local_iso from
  LogicUnity.CrossRepo.DotWilkenBridgePacketCalibration
open DotWilkenBridgeDisjointPacketExact DotWilkenBridgeOrdinaryGapDegreeLandmarks
open DotWilkenBridgeNativeSecondTower (G)
open DotWilkenBridgeSecondTowerTheta (point)
open RnSerialCalibration (rows2_rows1)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2200000

theorem terminal_phase_supplies_disjoint_packet_when_room {R : Rows} (hR : presents (·≤2) false R)
    {a x t : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    {n : Nat} (H : muVal R a=phase a n 1)
    (DH : cutGrid R a (phase a n 1) (a*(n:O)+1)<lhVal a)
    (X : 0<x) (XT : x≤t) (TA : t<a) (RT : R 1 x t) :
    ∃ r d, a≤r ∧ d<lhVal a ∧ Packet R r (r+x) (r+t) d ∧
      LocalIso R x t (r+·) ∧ Disjoint R n r d := by
  let η := a*(n:O)
  let q := (ω:O)^(η+1)
  let v := nuVal R a q
  let g := cutGrid R a q
  let d := g (η+1)
  have Hq : q=muVal R a := (phase_power E n 1).symm.trans H.symm
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have kp := (native_kappa_gt_one hR aA E).pos
  have DD : d<lhVal a := by simpa only [phase_power E n 1,η,q,g,d] using DH
  have gv : g 0=v := by simp [g,cutGrid,v]
  have gm : StrictMono g := fun _ _ L=>(add_lt_add_iff_left _).2 ((isNormal_mul_right kp).strictMono L)
  have B (p : O) (L : p≤η+1) : g p∈blockJBar R a q := by
    rw [blockJBar,if_neg Hq.not_lt]
    exact ⟨gv.symm.trans_le (gm.monotone zero_le),(gm.monotone L).trans DD.le⟩
  have V := nuVal_mem_nuSet hR a1 aA ai Hq.le
  have D2 (p : O) (L : p≤η+1) : R 2 v (g p) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai Hq.le).2
      ⟨B p L,dvd_add V.2.1 (dvd_mul_right _ _)⟩
  obtain ⟨k,VK⟩ := V.2.1
  have vK : v=kappaVal R a*k := VK
  have S : LocalIso R x t (v+·) := by
    simpa only [←vK] using translate_grid_cell_local_iso (j:=k) hR aA E X (TA.trans_eq K.symm)
  have Neg : ¬R 2 v (v+x) := by
    intro U
    have Xd := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai Hq.le).1 U).2
    have Bb : v+x<kappaVal R a*(k+1) := by
      rw [mul_add_one,←vK,K]
      exact (add_lt_add_iff_left _).2 (XT.trans_lt TA)
    exact no_grid_between_consecutive kp (vK.symm.trans_lt (lt_add_of_pos_right _ X)) Bb Xd
  have vd : v+a≤d := by
    have J : (1:O)≤η+1 := (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one η)))
    simpa only [g,d,cutGrid,mul_one,K] using (gm.monotone J)
  have C : Packet R v (v+x) (v+t) d :=
    ⟨lt_add_of_pos_right _ X,(add_le_add_iff_left _).2 XT,
      ((add_le_add_iff_left _).2 TA.le).trans vd,D2 _ le_rfl,
      (S x t le_rfl XT XT le_rfl).2.1.2 RT,Neg⟩
  let u (i : Fin n) := a*((i.val+1:ℕ):O)
  have uη (i : Fin n) : u i≤η := (isNormal_mul_right ap).monotone
    (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
  refine ⟨v,d,K.symm.trans_le V.1.1,DD,C,S,g∘u,fun i=>g (u i+1),?_,?_⟩
  · intro i
    have up : 0<u i := mul_pos ap (by exact_mod_cast Nat.succ_pos i.val)
    have U : u i+1≤η+1 := add_le_add_left (uη i) 1
    exact ⟨gv.symm.trans_lt (gm up),gm (lt_add_one _),gm.monotone U,
       D2 _ ((lt_add_one _).le.trans U),D2 _ U,
       (native_marked_carry_at_restart hR aA E Hq.le i.val (B _ U)).1⟩
  · intro i j L
    apply gm
    have A : u i≤a*(j.val:O) := (isNormal_mul_right ap).monotone
      (by exact_mod_cast Nat.succ_le_of_lt L)
    change u i+1<a*((j.val+1:ℕ):O)
    rw [Nat.cast_succ,mul_add_one]
    exact (add_le_add_left A 1).trans_lt ((add_lt_add_iff_left _).2 a1)

theorem native_wall_at_first_ordinary_gap_degree {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (P : G (i+1)<point) (n : Nat) :
    let a := RnTernaryVeblen.sec (n+1) (G i+1)
    let d := cutGrid R a (muVal R a) (a*((n+1:Nat):O)+1)
    lhVal a=d ∧ lh2 R (nuVal R a (muVal R a))=d := by
  let a := RnTernaryVeblen.sec (n+1) (G i+1)
  let q := muVal R a
  let d := cutGrid R a q (a*((n+1:Nat):O)+1)
  have M := native_least_degree_after_any_ordinary_cycle hR P n
  obtain ⟨T,AH,E,Low⟩ := M.1
  have Mu := native_first_degree_after_any_ordinary_cycle_is_exact hR P n
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have Q : DotWilkenBridgeDisjointRankReflection.Q R (n+1) (nuVal R a q) d := by
    have L : (ω:O)^(a*((n+1:Nat):O)+1)≤muVal R a :=
      ((phase_power E (n+1) 1).symm).trans_le Low
    have H := DotWilkenBridgeSuccessorDegreeReverse.power_supplies_disjoint_fan_then_successors
      hR aA E n 0 (by simpa only [Nat.zero_add,Nat.cast_one] using L)
    have Eq : (ω:O)^(a*((n+1:Nat):O)+1)=q :=
      ((phase_power E (n+1) 1).symm).trans Mu.symm
    let e := a*((n+1:Nat):O)+1
    have F : DotWilkenBridgeDisjointRankReflection.Q R (n+1) (nuVal R a ((ω:O)^e))
        (cutGrid R a ((ω:O)^e) e) := by
      simpa only [e,Nat.zero_add,Nat.cast_one,DotWilkenBridgeDisjointRank.PatSucc,
        DotWilkenBridgeDisjointRank.PatLim] using H
    change (ω:O)^e=q at Eq
    rw [Eq] at F
    exact F
  have NU := (nuVal_mem_nuSet hR a1 aA ai (ξ:=q) le_rfl).1
  have DW := (isLhK_two_lh2_of_mem_compI hR aA NU).2 d Q.rowTwo
  have W := (nuVal_le_lh2_le_lhVal hR a1 aA ai (ξ:=q) le_rfl).2.1
  have UB : lhVal a≤d := le_of_not_gt fun N=>by
    obtain ⟨Y,t,TA,ZT,Marker⟩ := finite_roofed_marker_between hR aA E K T
    have D := roofed_seed_is_finite hR Y
    obtain ⟨x,H⟩ := Marker.1
    obtain ⟨X,XT,XR⟩ := D.1 x t H
    have DD : cutGrid R a (phase a (n+1) 1) (a*((n+1:Nat):O)+1)<lhVal a := by
      rw [←Mu]
      exact N
    obtain ⟨r,d',Ra,Da,Pack,Chart,Disj⟩ := terminal_phase_supplies_disjoint_packet_when_room
      hR aA E K Mu DD X XT TA XR
    obtain ⟨S,_,_,SB,SC⟩ := D.2 x t H
    have Z (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
      Chart p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
    have WW := SC (r+·) ⟨fun p pS q qS=>(Z p pS q qS).1.2,
      fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
    obtain ⟨u,UA,H⟩ := reflect_finite_guard_before_host hR D aA K Ra Da
      (disjoint_finite_guard (Nat.succ_pos n)) Pack Disj WW
    obtain ⟨b,BA,BD⟩ := disjoint_decorated_yields_earlier_phase_donor hR D Marker AH.le UA
      (Nat.succ_pos n) H
    exact BA.not_ge (M.2 ⟨ZT.trans BD.1,BD.2⟩)
  exact ⟨UB.antisymm (DW.trans W), (W.trans UB).antisymm DW⟩

#print axioms terminal_phase_supplies_disjoint_packet_when_room
#print axioms native_wall_at_first_ordinary_gap_degree
end
end LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryGapNativeWall
