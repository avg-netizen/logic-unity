import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact

namespace LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictNativeWall
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence
open RnCarlsonRecurrence
open DotWilkenHeight AnswerCoreFirstChainThreshold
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
open DotWilkenBridgeSecondStrictIndex DotWilkenBridgeSecondStrictSolved
open DotWilkenBridgeNativeCellFold (in_bar_below_core bar_bounds)
open RnDepthTwo (Ex)
open DotWilkenBridgeWideRestartSeed
open RnCarlson2016Part1Sec2 (div_rem_unique)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
noncomputable section
set_option maxHeartbeats 2200000


theorem restart_pentagon_finite_guard {R : Rows} :
    FiniteGuard R (RestartPentagon R) := by
  intro r d H
  obtain ⟨x,y,z,V,RR⟩ := H
  let U : Finset O := insert r (insert x (insert y (insert z {d})))
  have Rr : r∈U := by simp [U]
  have X : x∈U := by simp [U]
  have Y : y∈U := by simp [U]
  have Z : z∈U := by simp [U]
  have D : d∈U := by simp [U]
  obtain ⟨rx,xy,yz,zd,rx2,ry2,rd2,xz1⟩ := V
  refine ⟨U,Rr,D,?_,?_⟩
  · intro p P
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at P
    rcases P with rfl|rfl|rfl|rfl|rfl
    · exact ⟨le_rfl,(rx.trans (xy.trans (yz.trans zd))).le⟩
    · exact ⟨rx.le,(xy.trans (yz.trans zd)).le⟩
    · exact ⟨(rx.trans xy).le,(yz.trans zd).le⟩
    · exact ⟨(rx.trans (xy.trans yz)).le,zd.le⟩
    · exact ⟨(rx.trans (xy.trans (yz.trans zd))).le,le_rfl⟩
  · intro f F
    exact ⟨f x,f y,f z,⟨(F.1 _ Rr _ X) rx,(F.1 _ X _ Y) xy,
      (F.1 _ Y _ Z) yz,(F.1 _ Z _ D) zd,(F.2.2 _ Rr _ X).1 rx2,
      (F.2.2 _ Rr _ Y).1 ry2,(F.2.2 _ Rr _ D).1 rd2,(F.2.1 _ X _ Z).1 xz1⟩,
      (F.2.1 _ Rr _ D).1 RR⟩

theorem grid_pentagon_forces_strict_cycle {R : Rows}
    (hR : presents (·≤2) false R) {a q d : O}
    (aA : a<A) (E : IsEps a) (I : q≤muVal R a)
    (P : RestartPentagon R (nuVal R a q) d) :
    a^ω<muVal R a := by
  obtain ⟨x,y,z,V,_⟩ := P
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let F (w : O) := (rowTwo_nuVal_iff_mem_bar_dvd (x:=w) hR a1 aA ai I).1
  exact (DotWilkenBridgeNativeCycleLimitRoom.idx_power E).symm.trans_lt
    (beyondCycle_requires_beyond_cycle_limit hR V aA E I (F d V.2.2.2.2.2.2.1).1
      (F x V.2.2.2.2.1).2 (F y V.2.2.2.2.2.1).2 (F d V.2.2.2.2.2.2.1).2)

theorem guarded_pentagon_has_earlier_strict_donor {R : Rows}
    (hR : presents (·≤2) false R) {D : O→O→Prop} (D0 : FiniteRootedDemand R D)
    {t : O} (T : IsLeast {e | ∃ x, D x e} t) {b d r x e : O}
    (BH : b≤nativeChainIndex 1) (DB : d<b)
    (P : Packet R r x e d) (F : RestartPentagon R r d) (W : D x e) :
    ∃ a<b, t<a ∧ IsEps a ∧ a^ω<muVal R a := by
  obtain ⟨a,ab,E,i,I,f,g,L,VL,_,G,GB⟩ := packet_descends_with_outer_chart hR BH DB P
  have aA := ab.trans (BH.trans_lt (nativeChainIndex_lt_A 1))
  obtain ⟨S,rS,dS,SB,SC⟩ := restart_pentagon_finite_guard (R:=R) r d F
  have C (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
    L p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
  have FF : RestartPentagon R (f r) (f d) := SC _ ⟨fun p pS q qS=>(C p pS q qS).1.2,
    fun p pS q qS=>(C p pS q qS).2.1.symm,fun p pS q qS=>(C p pS q qS).2.2.symm⟩
  rw [VL] at FF
  obtain ⟨V,xV,eV,VB,VC⟩ := D0.2 x e W
  have Z (p : O) (pS : p∈V) (q : O) (qS : q∈V) :=
    G p q (VB p pS).1 (VB p pS).2 (VB q qS).1 (VB q qS).2
  have WW : D (g x) (g e) := VC _ ⟨fun p pS q qS=>(Z p pS q qS).1.2,
    fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
  have AT := (T.2 ⟨g x,WW⟩).trans_lt (GB e P.2.1 le_rfl).2
  exact ⟨a,ab,AT,E,grid_pentagon_forces_strict_cycle hR aA E I FF⟩


theorem native_actual_grid_pentagon {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aa : α<A) (ep : IsEps α) (high : (ω:O)^(α*ω)<muVal R α) :
    let q := (ω:O)^(α*ω+1)
    let v := nuVal R α q
    let d := v+kappaVal R α*(α*ω+2)
    q≤muVal R α ∧ RestartPentagon R v d ∧ d≤lh2 R v := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := a1.pos
  have kp := (native_kappa_gt_one hR aa ep).pos
  let ξ0 := (ω:O)^(α*ω+1)
  let v := nuVal R α ξ0
  let k := kappaVal R α
  obtain ⟨dom,p₀,p₁,p₂,p₃,pat,top_le⟩ := exists_beyondCycle_at_beyond_cycle hR aa ep high
  have top_le_lhVal : v + k * (α * ω + 2) ≤ lhVal α :=
    top_le.trans (nuVal_le_lh2_le_lhVal hR a1 aa ai dom).2.1
  have memBar_of_le {x : O} (hx1 : v ≤ x) (hx2 : x ≤ v + k * (α * ω + 2)) :
      x ∈ blockJBar R α ξ0 := by
    have topBar : v + k * (α * ω + 2) ∈ blockJBar R α ξ0 :=
      blockJ_subset_blockJBar hR a1 aa ai dom ⟨le_self_add, top_le⟩
    exact bar_bounds topBar hx1 hx2
  let p0 := v
  let p1 := v + k * (α * ω)
  let p2 := v + k * (α * ω + 1)
  let p3 := v + k * (α * ω + 1) + 1
  let p4 := v + k * (α * ω + 2)
  have awp : 0 < α * ω := mul_pos p Ordinal.omega0_pos
  have h01 : p0 < p1 := lt_add_of_pos_right _ (mul_pos kp awp)
  have h12 : p1 < p2 := (add_lt_add_iff_left v).2 ((mul_lt_mul_iff_right₀ kp).2 (lt_add_one _))
  have h23 : p2 < p3 := lt_add_one _
  have h34 : p3 < p4 := by
    change v + k * (α * ω + 1) + 1 < v + k * (α * ω + 2)
    have h2 : α * ω + 2 = (α * ω + 1) + 1 := by rw [add_assoc, one_add_one_eq_two]
    rw [h2, mul_add_one k (α * ω + 1), ← add_assoc]
    exact (add_lt_add_iff_left _).2 (native_kappa_gt_one hR aa ep)
  have dv := (nuVal_mem_nuSet hR a1 aa ai dom).2.1
  have r2_01 : R 2 p0 p1 := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai dom).2
    ⟨memBar_of_le h01.le (h12.trans (h23.trans h34)).le, dvd_add dv (dvd_mul_right _ _)⟩
  have r2_02 : R 2 p0 p2 := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai dom).2
    ⟨memBar_of_le (h01.trans h12).le (h23.trans h34).le, dvd_add dv (dvd_mul_right _ _)⟩
  have r2_04 : R 2 p0 p4 := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai dom).2
    ⟨memBar_of_le (h01.trans (h12.trans (h23.trans h34))).le le_rfl,
      dvd_add dv (dvd_mul_right _ _)⟩
  -- Now prove `R 1 p1 p3` via `relative_first_cycle_limit_exact_lh` and `chart_order_reduction_bar`
  have r1_13 : R 1 p1 p3 := by
    obtain ⟨_, Hlh, _⟩ := relative_first_cycle_limit_exact_lh ep
    rw [relative_first_cycle_limit_ordinal ep] at Hlh
    have hrel : rel1 α (α * (α * ω)) (α * (α * ω + 1) + 1) := by
      have h1 : rel1 α (α * (α * ω)) (α * (α * ω) + α + 1) := Hlh.1
      simpa only [mul_add_one] using h1
    have lift1 : liftChart R α v (α * (α * ω)) = p1 := by
      rw [← add_zero (α * (α * ω)), lift_mul_add p, kappaVal_zero hR, add_zero]
    have hk1 : kappaVal R 1 = 1 := by
      have h1A : (0 : O) + 1 < A := by simpa using a1.trans aa
      simpa only [zero_add, lhVal_zero] using kappaVal_succ hR h1A
    have lift3 : liftChart R α v (α * (α * ω + 1) + 1) = p3 := by
      have dr := div_rem_unique a1 (rfl : α * (α * ω + 1) + 1 = α * (α * ω + 1) + 1)
      have hmod : (α * (α * ω + 1) + 1) % α = 1 := dr.2.symm
      unfold liftChart
      rw [← dr.1, hmod, hk1]
    have bar3 : liftChart R α v (α * (α * ω + 1) + 1) ∈ blockJBar R α ξ0 := by
      rw [lift3]
      exact memBar_of_le (h01.trans (h12.trans h23)).le h34.le
    have red := (chart_order_reduction_bar hR aa ep dom (mul_pos p awp) bar3
      (in_bar_below_core hR aa ep dom bar3)).1
    have := red.1 hrel
    rwa [lift1, lift3] at this
  exact ⟨dom,⟨p1,p2,p3,⟨h01,h12,h23,h34,r2_01,r2_02,r2_04,r1_13⟩,
    RnSerialCalibration.rows2_rows1 hR r2_04⟩,top_le⟩


theorem second_strict_native_wall_exact {R : Rows} (hR : presents (·≤2) false R) :
    let a := secondPoint
    let q := (ω:O)^(a*ω+1)
    let d := nuVal R a q+a*(a*ω+2)
    muVal R a=q ∧ lhVal a=d := by
  let a := secondPoint
  let q := (ω:O)^(a*ω+1)
  let v := nuVal R a q
  let d := v+a*(a*ω+2)
  have Min := next_strict_native_cycle_eq_second_point hR
  obtain ⟨PA,⟨AH,E,Low⟩,Strict⟩ := Min.1
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨Q,Pat,DD⟩ := native_actual_grid_pentagon hR aA E
    ((DotWilkenBridgeNativeCycleLimitRoom.idx_power E).trans_lt Strict)
  rw [K] at Pat DD
  have DL : d≤lhVal a := DD.trans (nuVal_le_lh2_le_lhVal hR a1 aA ai Q).2.1
  have LD : lhVal a≤d := le_of_not_gt fun N=>by
    obtain ⟨Y,t,TA,PT,Marker⟩ := finite_roofed_marker_between hR aA E K PA
    let D := roofed_seed_is_finite hR Y
    obtain ⟨x,W⟩ := Marker.1
    obtain ⟨X,XT,XR⟩ := D.1 x t W
    have VV := nuVal_mem_nuSet hR a1 aA ai Q
    obtain ⟨j,J⟩ := VV.2.1
    have Iso : LocalIso R x t (v+·) := by
      have J' : v=kappaVal R a*j := J
      rw [J']
      exact translate_grid_cell_local_iso (j:=j) hR aA E X (TA.trans_eq K.symm)
    have Neg : ¬R 2 v (v+x) := fun U=>by
      have Du := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai Q).1 U).2
      have L : v+x<kappaVal R a*(j+1) := by
        rw [mul_add_one,←(show v=kappaVal R a*j from J),K]
        exact (add_lt_add_iff_left _).2 (XT.trans_lt TA)
      exact no_grid_between_consecutive (native_kappa_gt_one hR aA E).pos
        (J.symm.trans_lt (lt_add_of_pos_right _ X)) L Du
    have Pack : Packet R v (v+x) (v+t) d := by
      obtain ⟨u,w,s,P,RE⟩ := Pat
      refine ⟨lt_add_of_pos_right _ X,(add_le_add_iff_left _).2 XT,?_,P.2.2.2.2.2.2.1,
        (Iso x t le_rfl XT XT le_rfl).2.1.2 XR,Neg⟩
      apply (add_le_add_iff_left _).2
      refine TA.le.trans ?_
      have H : (1:O)≤a*ω+2 := one_le_iff_pos.2 (lt_add_of_pos_right _ (zero_lt_two)).bot_lt
      exact (mul_one a).symm.trans_le (mul_le_mul_right H a)
    obtain ⟨S,_,_,SB,SC⟩ := D.2 x t W
    have Z (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
      Iso p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
    have WW := SC (v+·) ⟨fun p pS q qS=>(Z p pS q qS).1.2,
      fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
    obtain ⟨e,EA,r,x,y,F,G,H⟩ := reflect_finite_guard_before_host hR D aA K
      (K.symm.trans_le VV.1.1) N restart_pentagon_finite_guard Pack Pat WW
    obtain ⟨b,BA,tB,BE,BM⟩ := guarded_pentagon_has_earlier_strict_donor hR D Marker AH EA F G H
    exact BA.not_ge (Min.2 ⟨PT.trans tB,⟨BA.le.trans AH,BE,BM.le⟩,BM⟩)
  have W : lhVal a=d := LD.antisymm DL
  have Up : muVal R a≤q := le_of_not_gt fun N=>by
    have L : lh2 R v<lhVal a := (lt_add_of_pos_right _ (native_kappa_gt_one hR aA E).pos).trans_le
      ((nuVal_succ_eq_lh2_add_kappa hR a1 aA ai N).symm.trans_le
        (nuVal_mem_nuSet hR a1 aA ai (add_one_le_of_lt N)).1.2)
    exact L.not_ge (W.trans_le DD)
  exact ⟨Up.antisymm Q,W⟩

#print axioms grid_pentagon_forces_strict_cycle
#print axioms guarded_pentagon_has_earlier_strict_donor
#print axioms native_actual_grid_pentagon
#print axioms second_strict_native_wall_exact
end
end LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictNativeWall
