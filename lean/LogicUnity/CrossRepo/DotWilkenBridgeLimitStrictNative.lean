import LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictGrid

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictNative
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit strict_at_cycle_limit_of_normal_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeFiniteStrictIndex
open DotWilkenBridgeSecondStrictNativeWall DotWilkenBridgeLimitStrictGrid
open DotWilkenBridgeWideRestartSeed DotWilkenBridgeWideTailGeometry
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open DotWilkenBridgePureFanReflection
open RnCarlsonIncompressible (covering_lt_of_rowOne)
open DotWilkenBridgeSeededTailNormalize DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgePacketDescent (no_proper_three_chain_below_native_first_host)
open DotWilkenBridgeLeastPureTail (Tail4)
open RnSerialCalibration (rows2_rows1)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2400000

def limitStrict : O := deriv G ω

theorem finiteStrict_cofinal_in_limit :
    limitStrict=⨆ n : Nat, finiteStrict n := by
  rw [limitStrict,(isNormal_deriv G).apply_of_isSuccLimit isSuccLimit_omega0]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro i
    obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 i.2
    exact (congrArg (deriv G) N).trans_le (Ordinal.le_iSup finiteStrict n)
  · apply Ordinal.iSup_le
    intro n
    exact Ordinal.le_iSup (fun i : Set.Iio (ω:O)=>deriv G i.1) ⟨n,natCast_lt_omega0 n⟩

theorem limit_strict_eps : IsEps limitStrict :=
  (show G limitStrict=limitStrict from deriv_fp G_normal ω) ▸ G_eps limitStrict

theorem limitStrict_le_first_three_chain {R : Rows} (hR : presents (·≤2) false R) :
    limitStrict≤nativeChainIndex 1 := by
  rw [finiteStrict_cofinal_in_limit]
  exact Ordinal.iSup_le fun n=>(Classical.choice (native_finite_strict_data hR n)).below.le

theorem limitStrict_is_strict_native {R : Rows} (hR : presents (·≤2) false R) :
    limitStrict^ω<muVal R limitStrict :=
  (idx_power limit_strict_eps).symm.trans_lt
    (strict_at_cycle_limit_of_normal_fixed hR G G_normal G_eps (G_admits_limit hR)
      (show G limitStrict=limitStrict from deriv_fp G_normal ω) (limitStrict_le_first_three_chain hR))

theorem strict_below_limit_is_finite {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (B : b<limitStrict) (E : IsEps b) (S : b^ω<muVal R b) :
    ∃ n : Nat,b=finiteStrict n := by
  rw [finiteStrict_cofinal_in_limit] at B
  obtain ⟨n,N⟩ := Ordinal.lt_iSup_iff.1 B
  have AH : b≤nativeChainIndex 1 :=
    N.le.trans (Classical.choice (native_finite_strict_data hR n)).below.le
  have X : ∀ n,b≤finiteStrict n → ∃ k : Nat,b=finiteStrict k := by
    intro n
    induction n with
    | zero =>
      intro L
      have P := (firstChartBeyondCycle_spec hR).2
        ⟨AH.trans_lt (nativeChainIndex_lt_A 1),E,(idx_power E).trans_lt S⟩
      rw [DotWilkenBridgeTransfiniteOrdinaryAdvance.first_strict_native_restart_eq_arithmetic hR] at P
      exact ⟨0,L.antisymm P⟩
    | succ n IH =>
      intro L
      by_cases U : b≤finiteStrict n
      · exact IH U
      · exact ⟨n+1,L.antisymm ((native_consecutive_finite_strict hR n).2
          ⟨lt_of_not_ge U,⟨AH,E,S.le⟩,S⟩)⟩
  exact X n N.le

def PentagonAfter (R : Rows) (x e : O) : Prop :=
  ∃ d,RestartPentagon R x d ∧ d<e ∧ R 1 x e

theorem pentagon_after_reflects {R : Rows} (hR : presents (·≤2) false R)
    {a x e : O} (AA : a<A) (K : kappaVal R a=a) (L : e<lhVal a)
    (H : PentagonAfter R x e) :
    ∃ y f,f<a ∧ PentagonAfter R y f := by
  obtain ⟨d,⟨y,z,s,⟨xy,yz,zs,sd,Ry,Rz,Rd,RS⟩,R1d⟩,de,R1e⟩ := H
  let V : Finset O := insert x (insert y (insert z (insert s (insert d {e}))))
  have X : x∈V := by simp [V]
  have Y : y∈V := by simp [V]
  have Z : z∈V := by simp [V]
  have S : s∈V := by simp [V]
  have D : d∈V := by simp [V]
  have E : e∈V := by simp [V]
  have BL (t : O) (T : t∈V) : t<lhVal a := by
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
  exact ⟨g x,g e,Bg _ E,g d,
    ⟨g y,g z,g s,⟨C.1 _ X _ Y xy,C.1 _ Y _ Z yz,C.1 _ Z _ S zs,C.1 _ S _ D sd,
      C.2.2 _ X _ Y Ry,C.2.2 _ X _ Z Rz,C.2.2 _ X _ D Rd,C.2.1 _ Y _ S RS⟩,
      C.2.1 _ X _ D R1d⟩,C.1 _ D _ E de,C.2.1 _ X _ E R1e⟩

theorem no_pentagon_after_below_limit {R : Rows} (hR : presents (·≤2) false R)
    {x e : O} (EL : e<limitStrict) (H : PentagonAfter R x e) : False := by
  obtain ⟨d,⟨y,z,s,⟨xy,yz,zs,sd,Ry,Rz,Rd,Rys⟩,R1d⟩,de,R1e⟩ := H
  have EH := EL.trans_le (limitStrict_le_first_three_chain hR)
  have T : WeakRoof R x y z s e := ⟨⟨xy,yz,zs,Ry,Rz,Rys⟩,(sd.trans de).le,R1e⟩
  obtain ⟨b,BH,E,k,K,L,C,D,EE,EW⟩ := normalize_weak_roof_below_three_chain hR e EH T
  have bA := BH.trans (nativeChainIndex_lt_A 1)
  have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH.le E
  have TL := weakRoof_map (f:=fun t : O=>t-k) T L
  have Xd := (xy.trans (yz.trans (zs.trans sd))).le
  have Xe := Xd.trans de.le
  have de' := (L d e Xd de.le Xe le_rfl).1.2 de
  have sd' := (L s d (xy.trans (yz.trans zs)).le (sd.trans de).le Xd de.le).1.2 sd
  have R2d := (L x d le_rfl Xe Xd de.le).2.2.2 Rd
  have R1d' := (L x d le_rfl Xe Xd de.le).2.1.2 R1d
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
  have Strict := grid_pentagon_forces_strict_cycle hR bA E Q ⟨_,_,_,Pent,(show R 1 (nuVal R b q) (d-k) by rw [Xq]; exact R1d')⟩
  have BL : b<limitStrict :=
    ((le_kappaVal hR bA).trans C.1).trans_lt ((X.trans (Y.trans (Z.trans (sd'.trans de')))).trans_le (EE.trans EL.le))
  obtain ⟨n,N⟩ := strict_below_limit_is_finite hR BL E Strict
  obtain ⟨Data⟩ := native_finite_strict_data hR n
  have M : muVal R b=(ω:O)^(b*ω+1) := N.symm ▸ Data.mu
  have Q' : q=muVal R b := Q.eq_of_not_lt fun lt=>no_pentagon_in_bar_below_strict_successor
    hR bA E M lt Pent
    ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 bA ai Q).1 Pent.2.2.2.2.2.2.1).1
    ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 bA ai Q).1 Pent.2.2.2.2.1).2
    ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 bA ai Q).1 Pent.2.2.2.2.2.1).2
    ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 bA ai Q).1 Pent.2.2.2.2.2.2.1).2
  have F (w : O) := (rowTwo_nuVal_iff_mem_bar_dvd (x:=w) hR a1 bA ai Q).1
  have Lo := pentagon_top_ge_local_grid hR Pent bA E Q (F (d-k) Pent.2.2.2.2.2.2.1).1
    (F (y-k) Pent.2.2.2.2.1).2 (F (z-k) Pent.2.2.2.2.2.1).2 (F (d-k) Pent.2.2.2.2.2.2.1).2
  rw [Q',M,Kb,DotWilkenBridgeNativeRestartGrid.native_first_restart_grid_start hR bA E M.ge,
    Kb,opow_add_one,opow_mul,E,←mul_assoc,
    ←show b^((1:O)+ω)=b*b^ω by rw [opow_add,opow_one],one_add_omega0] at Lo
  have Wall : lhVal b=b^ω*ω+b*(b*ω+2) := N.symm ▸ Data.wall
  rw [←Wall] at Lo
  exact de'.not_ge (EW.trans Lo)

theorem first_limit_strict_native_mu_and_wall_bracket {R : Rows} (hR : presents (·≤2) false R) :
    let a := limitStrict
    let q := (ω:O)^(a*ω+1)
    let d := nuVal R a q+a*(a*ω+2)
    muVal R a=q ∧ d≤lhVal a ∧ lhVal a≤d+1 := by
  let a := limitStrict
  let q := (ω:O)^(a*ω+1)
  let v := nuVal R a q
  let d := v+a*(a*ω+2)
  have AH := limitStrict_le_first_three_chain hR
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have E := limit_strict_eps
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨Q,P,D⟩ := native_actual_grid_pentagon hR aA E ((idx_power E).trans_lt (limitStrict_is_strict_native hR))
  rw [K] at P D
  have DL : d≤lhVal a := D.trans (nuVal_le_lh2_le_lhVal hR a1 aA ai Q).2.1
  have Up : lhVal a≤d+1 := le_of_not_gt fun W=>by
    have R0 := nuVal_mem_nuSet hR a1 aA ai Q
    have Reach := (isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aA ai R0.1 R0.2.1 R0.2.2).1
    have RR : R 1 v (d+1) := (RnKappaIndex.laws hR).between Reach
      (le_self_add.trans (le_self_add : d≤d+1)) W.le
    obtain ⟨x,f,F,H⟩ := pentagon_after_reflects hR aA K W ⟨d,P,lt_add_one d,RR⟩
    exact no_pentagon_after_below_limit hR F H
  have MU : muVal R a≤q := le_of_not_gt fun W=>by
    have U : d+a≤lhVal a := by
      have X : lh2 R v+a≤lhVal a := by
        calc
          lh2 R v+a = lh2 R v+kappaVal R a := congrArg (lh2 R v+·) K.symm
          _ = nuVal R a (q+1) := (nuVal_succ_eq_lh2_add_kappa hR a1 aA ai W).symm
          _ ≤ lhVal a := (nuVal_mem_nuSet hR a1 aA ai (add_one_le_of_lt W)).1.2
      exact (add_le_add_left D a).trans X
    exact ((add_lt_add_iff_left d).2 a1).not_ge (U.trans Up)
  exact ⟨MU.antisymm Q,DL,Up⟩

#print axioms strict_below_limit_is_finite
#print axioms no_pentagon_after_below_limit
#print axioms first_limit_strict_native_mu_and_wall_bracket
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictNative
