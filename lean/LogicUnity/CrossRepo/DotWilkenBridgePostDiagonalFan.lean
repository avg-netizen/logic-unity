import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalGeometry
import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomNormalize

namespace LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalFan
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeGridCoordinates
open DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalGeometry
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5700000

def PostFan (R : Rows) (x : O) : ℕ→O→Prop
  | 0,t => LaterGridCarry R x t
  | n+1,t => ∃ p,PostFan R x n p ∧ p<t ∧ R 2 x t ∧ R 1 x t

theorem post_fan_root_and_rows {R : Rows} {n : ℕ} {x t : O} (P : PostFan R x n t) :
    x<t ∧ R 2 x t ∧ R 1 x t := by
  induction n generalizing t with
  | zero =>
    obtain ⟨y,z,s,d,p,F,G,H,Rp,Rt,Rpt,Rxt⟩ := P
    exact ⟨F.1.trans (F.2.1.trans (F.2.2.1.trans (F.2.2.2.1.trans (G.trans H)))),Rt,Rxt⟩
  | succ n IH =>
    obtain ⟨p,F,Pt,R2,R1⟩ := P
    exact ⟨(IH F).1.trans Pt,R2,R1⟩

theorem post_fan_base {R : Rows} {n : ℕ} {x t : O} (P : PostFan R x n t) :
    ∃ e≤t,LaterGridCarry R x e := by
  induction n generalizing t with
  | zero => exact ⟨t,le_rfl,P⟩
  | succ n IH =>
    obtain ⟨p,F,Pt,_,_⟩ := P
    obtain ⟨e,E,U⟩ := IH F
    exact ⟨e,E.trans Pt.le,U⟩

theorem post_fan_support {R : Rows} {n : ℕ} {x t : O} (P : PostFan R x n t) :
    ∃ Y : Finset O,x∈Y ∧ t∈Y ∧ (∀ u∈Y,x≤u ∧ u≤t) ∧
      ∀ f : O→O,IsCovering R Y f→PostFan R (f x) n (f t) := by
  induction n generalizing t with
  | zero =>
    obtain ⟨y,z,s,d,p,F,DP,PT,RP,RT,RE,RX⟩ := P
    let Y : Finset O := {x,y,z,s,d,p,t}
    have mx : x∈Y := by simp [Y]
    have my : y∈Y := by simp [Y]
    have mz : z∈Y := by simp [Y]
    have ms : s∈Y := by simp [Y]
    have md : d∈Y := by simp [Y]
    have mp : p∈Y := by simp [Y]
    have mt : t∈Y := by simp [Y]
    refine ⟨Y,mx,mt,?_,?_⟩
    · intro u U
      have D0 := DP.trans PT
      have S0 := F.2.2.2.1.trans D0
      have Z0 := F.2.2.1.trans S0
      have Y0 := F.2.1.trans Z0
      simp only [Y,Finset.mem_insert,Finset.mem_singleton] at U
      rcases U with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨le_rfl,(F.1.trans Y0).le⟩
      · exact ⟨F.1.le,Y0.le⟩
      · exact ⟨(F.1.trans F.2.1).le,Z0.le⟩
      · exact ⟨(F.1.trans (F.2.1.trans F.2.2.1)).le,S0.le⟩
      · exact ⟨(F.1.trans (F.2.1.trans (F.2.2.1.trans F.2.2.2.1))).le,D0.le⟩
      · exact ⟨(F.1.trans (F.2.1.trans (F.2.2.1.trans (F.2.2.2.1.trans DP)))).le,PT.le⟩
      · exact ⟨(F.1.trans Y0).le,le_rfl⟩
    · intro f C
      change LaterGridCarry R (f x) (f t)
      exact ⟨f y,f z,f s,f d,f p,
        ⟨C.1 _ mx _ my F.1,C.1 _ my _ mz F.2.1,C.1 _ mz _ ms F.2.2.1,C.1 _ ms _ md F.2.2.2.1,
          C.2.2 _ mx _ my F.2.2.2.2.1,C.2.2 _ mx _ mz F.2.2.2.2.2.1,
          C.2.2 _ mx _ md F.2.2.2.2.2.2.1,C.2.1 _ my _ ms F.2.2.2.2.2.2.2⟩,
        C.1 _ md _ mp DP,C.1 _ mp _ mt PT,C.2.2 _ mx _ mp RP,C.2.2 _ mx _ mt RT,
        C.2.1 _ mp _ mt RE,C.2.1 _ mx _ mt RX⟩
  | succ n IH =>
    obtain ⟨p,F,L,R2,R1⟩ := P
    obtain ⟨D,DX,DP,Bounds,M⟩ := IH F
    let Y := insert t D
    have I {u : O} (U : u∈D) : u∈Y := Finset.mem_insert_of_mem U
    have TY : t∈Y := Finset.mem_insert_self _ _
    refine ⟨Y,I DX,TY,?_,?_⟩
    · intro u U
      rcases Finset.mem_insert.1 U with rfl|U
      · exact ⟨((Bounds _ DP).1.trans_lt L).le,le_rfl⟩
      · exact ⟨(Bounds _ U).1,(Bounds _ U).2.trans L.le⟩
    · intro f C
      exact ⟨f p,M f ⟨(fun p P q Q=>C.1 p (I P) q (I Q)),
        (fun p P q Q=>C.2.1 p (I P) q (I Q)),
        (fun p P q Q=>C.2.2 p (I P) q (I Q))⟩,
        C.1 _ (I DP) _ TY L,C.2.2 _ (I DX) _ TY R2,C.2.1 _ (I DX) _ TY R1⟩

theorem reflect_post_fan {R : Rows} (hR : presents (·≤2) false R)
    {a t L : O} {n : ℕ} (H : R 1 a L) (T : t<L) (P : ∃ x,0<x ∧ PostFan R x n t) :
    ∃ e<a,∃ x,0<x ∧ PostFan R x n e := by
  obtain ⟨x,X,F⟩ := P
  obtain ⟨D,DX,DT,B,M⟩ := post_fan_support F
  let Y := insert (0:O) D
  have I {u : O} (U : u∈D) : u∈Y := Finset.mem_insert_of_mem U
  have M0 : (0:O)∈Y := Finset.mem_insert_self _ _
  have Below (u) (U : u∈Y) : u<L := by
    rcases Finset.mem_insert.1 U with rfl|U
    · exact X.trans ((post_fan_root_and_rows F).1.trans T)
    · exact (B _ U).2.trans_lt T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H Below
  have f0 := (FL 0 M0).antisymm zero_le
  have fx : 0<f x := by simpa only [f0] using C.1 _ M0 _ (I DX) X
  exact ⟨f t,FA _ (I DT),f x,fx,M f ⟨(fun p P q Q=>C.1 p (I P) q (I Q)),
    (fun p P q Q=>C.2.1 p (I P) q (I Q)),(fun p P q Q=>C.2.2 p (I P) q (I Q))⟩⟩

theorem post_fan_grid_lower_bound {R : Rows} (hR : presents (·≤2) false R)
    {a ξ : O} (AA : a<A) (E : IsEps a) (Q : ξ≤muVal R a)
    {n : ℕ} {t : O} (P : PostFan R (nuVal R a ξ) n t) :
    ∃ j,t=nuVal R a ξ+kappaVal R a*j ∧ postExp a n≤j := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  have VK := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  have Rows (p : O) (R2 : R 2 v p) : ∃ j,p=v+kappaVal R a*j := by
    have P := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 R2
    exact on_grid KP VK P.2 (in_bar_lower P.1)
  induction n generalizing t with
  | zero =>
    obtain ⟨y,z,s,d,p,F,DP,PT,RP,RT,RE,RX⟩ := P
    obtain ⟨i,IP⟩ := Rows p RP
    obtain ⟨j,JT⟩ := Rows t RT
    have IL : i<j := (mul_lt_mul_iff_right₀ KP).1
      ((add_lt_add_iff_left v).1 (IP.symm.trans_lt (PT.trans_eq JT)))
    have Lower := fan_top_grid_lower hR AA E Q (show GridFan R v y z s 0 d from F)
    have J0 : a*ω < i := by
      have H := (mul_lt_mul_iff_right₀ KP).1 ((add_lt_add_iff_left v).1 ((Lower.trans_lt DP).trans_eq IP))
      change phaseExp a 0+1 < i at H
      rw [phaseExp,Nat.cast_zero,add_zero] at H
      exact (le_self_add.trans le_self_add).trans_lt H
    have I0 : diagonalExp a ≤ i := by
      by_contra! ITop
      obtain ⟨r,Ri⟩ := exists_add_of_le J0.le
      have Rp : 0<r := (add_lt_add_iff_left (a*ω)).1 ((add_zero _).trans_lt (J0.trans_eq Ri))
      have Rb : r<a := (add_lt_add_iff_left _).1 (Ri.symm.trans_lt ITop)
      have T := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RT
      have TB : v+kappaVal R a*j+kappaVal R 0∈blockJBar R a ξ := by
        rw [kappaVal_zero hR,add_zero,←JT]; exact T.1
      have KP0 : kappaVal R 0<kappaVal R a := by rw [kappaVal_zero hR]; exact KP
      have RR := (native_grid_to_residual hR AA E Q (zero_le.trans_lt J0) KP0 TB).1.1
      have Raw := RR (by rw [kappaVal_zero hR,add_zero,←JT,←IP]; exact RE)
      rw [kIndex_kappaVal hR AA.pos,add_zero] at Raw
      change rel1 a (a*i) (a*j) at Raw
      rw [Ri] at Raw
      exact earlier_diagonal_tail_grid_cannot_reach_next E Rp Rb
        (by rw [cutGrid,cutExp,←Ri,←mul_add_one]; exact mul_le_mul_right (add_one_le_of_lt IL) a) Raw
    exact ⟨j,JT,by simpa only [postExp,Nat.cast_zero,add_zero] using
      (add_le_add_left I0 1).trans (add_one_le_of_lt IL)⟩
  | succ n IH =>
    obtain ⟨p,F,L,R2,_⟩ := P
    obtain ⟨i,IP,IL⟩ := IH F
    obtain ⟨j,JT⟩ := Rows t R2
    have T : i<j := (mul_lt_mul_iff_right₀ KP).1
      ((add_lt_add_iff_left v).1 (IP.symm.trans_lt (L.trans_eq JT)))
    refine ⟨j,JT,?_⟩
    rw [postExp,Nat.cast_succ,←add_assoc]
    exact (add_le_add_left IL 1).trans (add_one_le_of_lt T)

theorem post_fan_normalizes_to_host {R : Rows} (hR : presents (·≤2) false R)
    {x t : O} {n : ℕ} (N : 0<n) (TH : t<nativeChainIndex 1) (X : 0<x) (P : PostFan R x n t) :
    ∃ b<t,b≤nativeChainIndex 1 ∧ IsEps b ∧ postPower b n≤muVal R b := by
  obtain ⟨e,ET,C⟩ := post_fan_base P
  obtain ⟨y,z,s,d,p,F,DP,PE,_,_,_,_⟩ := C
  obtain ⟨W⟩ := normalized_layer_fan hR TH X (show GridFan R x y z s 0 d from F)
    ((DP.trans PE).le.trans ET) (post_fan_root_and_rows P).2.2
  let a := W.a
  let k := W.shift
  let ξ := W.ξ
  let v := nuVal R a ξ
  let L := W.local_iso
  obtain ⟨AH,E,Cut⟩ := W.phase
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨D,DX,DT,Bounds,Map⟩ := post_fan_support P
  have P' : PostFan R v n (t-k) := by
    rw [show v=x-k from W.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  obtain ⟨j,J,JP⟩ := post_fan_grid_lower_bound hR AA E W.admitted P'
  have Carry := post_fan_base P'
  have Low : diagonalPower a≤muVal R a := by
    by_contra! Small
    have Z := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai W.admitted).1
      (post_fan_root_and_rows P').2.1).1
    have J0 := grid_coeff_bound_up_to_diagonal hR AA E (omega0_le_of_opow_self E) le_rfl
      Cut Small W.admitted Z J
    exact J0.not_ge (le_self_add.trans (le_self_add.trans JP))
  refine ⟨a,W.base_lt,AH,E,le_of_not_gt ?_⟩
  intro Small
  have Z := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai W.admitted).1
    (post_fan_root_and_rows P').2.1).1
  exact (grid_coeff_below_later_finite_diagonal_mode hR AA E N Low Small W.admitted Z J).not_ge JP

#print axioms post_fan_support
#print axioms reflect_post_fan
#print axioms post_fan_grid_lower_bound
#print axioms post_fan_normalizes_to_host
end
end LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalFan
