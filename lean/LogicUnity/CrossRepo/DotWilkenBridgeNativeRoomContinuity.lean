import LogicUnity.CrossRepo.DotWilkenBridgeRestartAccumulation
import LogicUnity.CrossRepo.DotWilkenBridgeNativeResidualUsesEarlierWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeRoomContinuity
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeRestartResidualSeed WilkenBridgeCodeSupplyAndSecondLandmark
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 1750000

open DotWilkenBridgeRestartAccumulation DotWilkenBridgeLeastNativeRoomWall
open DotWilkenBridgeNativeResidualUsesEarlierWall
open RnCanonicalValueLimit Proofs.N27 Proofs.N61
open private markMult markMult_fits markMult_high markMult_at from LogicUnity.CrossRepo.DotWilkenBridgeRestartAccumulation

theorem cofinal_exact_cycle_hosts_supply_limit {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (ah : a≤nativeChainIndex 1) (E : IsEps a)
    (S : ∀ z<a, ∃ b,z<b ∧ b<a ∧ IsEps b ∧ muVal R b=b^ω) :
    idx a≤muVal R a := by
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have a1 := one_lt_of_eps E
  have a2 : (2:O)<a := (by simpa only [Nat.cast_two] using
    (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E))
  have P (n : Nat) : a^((n+1:ℕ):O)≤muVal R a := by
    let t : Code := .cons (markMult n) (.low 0)
    have Tf : Fits a 2 t := .cons (markMult_fits a n) (.low (by norm_num))
      (markMult_high n) (fun h=>False.elim h)
    have val {b : O} (Eb : IsEps b) : atBase b t=(ω:O)^(b*((n+1:ℕ):O)) := by
      change (ω:O)^atBase b (markMult n)+0=_
      rw [add_zero,markMult_at Eb]
    have Supply : CodeSupply R a t := by
      intro z Z
      obtain ⟨b,bz,ba,Eb,Mu⟩ := S z Z
      have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
        (ba.le.trans ah) Eb
      refine ⟨b,bz,ba,Eb,Kb,?_⟩
      rw [val Eb,opow_mul,Eb,Mu]
      exact (isNormal_opow (one_lt_of_eps Eb)).strictMono (natCast_lt_omega0 _)
    have N := code_supply_forces_opow_le hR aA E K (by norm_num : (0:O)<2) a2 Tf
      ⟨a*((n+1:ℕ):O),(val E).symm⟩ Supply
    rwa [val E,opow_mul,E] at N
  rw [idx_power E,(isNormal_opow a1).apply_of_isSuccLimit isSuccLimit_omega0]
  apply Ordinal.iSup_le
  intro x
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 x.2
  rw [N]
  exact ((isNormal_opow a1).monotone (by exact_mod_cast Nat.le_succ n)).trans (P n)


theorem least_room_host_continuous_at_canonical_demands {ι : Type*} [Small.{0} ι] [Nonempty ι]
    {R : Rows} (hR : presents (·≤2) false R) {m : O} (M : m<FirstChartBeyondCycle R)
    (q : ι → O) (P : ∀ i, (ω:O)≤q i ∧ q i < m ∧ q i ∈ canonicalRange 2)
    (C : ∀ z < m, ∃ i, z<q i) :
    leastRoomHost R m=⨆ i,leastRoomHost R (q i) := by
  let f := fun i => leastRoomHost R (q i)
  let a := ⨆ i,f i
  have F (i : ι) : ExactCycleRoom R (q i) (f i) := (least_room_host hR ((P i).2.1.trans M)).1
  have Strict {i j : ι} (H : q i < q j) : f i < f j :=
    least_room_hosts_strict hR H ((P j).2.1.trans M) (P i).1 (P i).2.2
  have fa (i : ι) : f i < a := by
    obtain ⟨j,J⟩ := C (q i) (P i).2.1
    exact (Strict J).trans_le (Ordinal.le_iSup f j)
  have aL : a≤leastRoomHost R m := Ordinal.iSup_le fun i=>
    (least_room_hosts_strict hR (P i).2.1 M (P i).1 (P i).2.2).le
  have aB := aL.trans_lt ((least_room_host hR M).1 : ExactCycleRoom R m _).1
  have ah := aB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have E : IsEps a := by
    change (ω:O)^(⨆ i,f i)=⨆ i,f i
    rw [(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    exact congrArg (fun g : ι→O=>⨆ i,g i) (funext fun i=>(F i).2.1)
  have D (z r : O) (Z : z<a) (R' : r < m) :
      ∃ b,z<b ∧ b<a ∧ IsEps b ∧ muVal R b=b^ω ∧ Room R b r := by
    obtain ⟨i,zi⟩ := Ordinal.lt_iSup_iff.1 (show z < ⨆ i,f i from Z)
    obtain ⟨j,J⟩ := C (max (q i) r) (max_lt (P i).2.1 R')
    have T := (le_max_right (q i) r).trans_lt J
    have H := (F j).2.2.2
    have U : Room R (f j) r := ⟨T.trans H.1,
      (add_le_add_right (add_le_add_right T.le _) _).trans H.2⟩
    exact ⟨f j,zi.trans (Strict ((le_max_left _ _).trans_lt J)),fa j,
      (F j).2.1,(F j).2.2.1,U⟩
  have ma : m≤a := le_of_not_gt fun N=>by
    obtain ⟨i,I⟩ := C a N
    exact I.not_ge ((F i).2.2.2.1.le.trans (fa i).le)
  have ma' : m<a := ma.lt_of_ne fun e=>by
    have H : RestartAccum R a := ⟨ah.le,E,fun z r Z R'=>D z r Z (R'.trans_eq e.symm)⟩
    exact aB.not_ge ((first_native_restart_is_first_room_accumulation hR).2 H)
  have aA := ah.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah.le E
  have mp : 0<m := by
    let i : ι := Classical.choice inferInstance
    exact omega0_pos.trans_le ((P i).1.trans (P i).2.1.le)
  have S (z : O) (Z : z<a) : ∃ b,z<b ∧ b<a ∧ IsEps b ∧ muVal R b=b^ω := by
    obtain ⟨b,Zb,ba,Eb,Mb,_⟩ := D z 0 Z mp
    exact ⟨b,Zb,ba,Eb,Mb⟩
  have J := cofinal_exact_cycle_hosts_supply_limit hR ah.le E S
  have Eq : muVal R a=idx a := (le_of_not_gt (fun U=>
    aB.not_ge ((firstChartBeyondCycle_spec hR).2 ⟨aA,E,U⟩))).antisymm J
  have All : ∀ r≤m,Room R a r := by
    intro r
    induction r using WellFoundedLT.induction with
    | ind r IH =>
      intro Rm
      have ra := Rm.trans_lt ma'
      rcases Ordinal.zero_or_succ_or_isSuccLimit r with z|⟨u,rfl⟩|l
      · rw [z]
        have U := (room_of_one hR aA E K J).2
        exact ⟨(one_lt_of_eps E).pos,(add_le_add_right (add_le_add_right zero_le _) _).trans U⟩
      · rw [Order.succ_eq_add_one] at Rm ⊢
        have Um : u < m := (lt_add_one u).trans_le Rm
        refine cycle_limit_room_succ_of_cofinal hR aA E K J
          (IH u (Order.lt_succ u) Um.le) ?_
        intro z Z
        obtain ⟨b,zb,ba,Eb,Mb,Wb⟩ := D z u Z Um
        have bh := ba.trans ah
        exact ⟨b,zb,ba,Eb,
          HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bh.le Eb,
          (idx_power Eb).trans_le Mb.ge,Wb⟩
      · refine ⟨ra,?_⟩
        change nuVal R a (idx a)+offset a r≤_
        rw [offset,←add_assoc,(Ordinal.isNormal_add_right _).apply_of_isSuccLimit l]
        exact Ordinal.iSup_le fun u=>by
          simpa only [offset,add_assoc] using (IH u.val u.property (u.property.le.trans Rm)).2
  exact ((least_room_host hR M).2 ⟨aB,E,Eq.trans (idx_power E),All m le_rfl⟩).antisymm aL


def roomHostIndex (R : Rows) (x : O) : O := leastRoomHost R (kappaVal R x)

theorem room_host_index_strict {R : Rows} (hR : presents (·≤2) false R)
    {x y : O} (W : (ω:O)≤x) (XY : x<y) (Y : y<FirstChartBeyondCycle R) :
    roomHostIndex R x < roomHostIndex R y := by
  have B := (firstChartBeyondCycle_spec hR).1.1
  have XA := (XY.trans Y).trans B
  have YA := Y.trans B
  have xp := omega0_pos.trans_le W
  have yp := xp.trans XY
  have L : lhVal x<lhVal y :=
    (lhVal_lt_kappaVal_of_lt hR XY YA).trans_le (kappaVal_le_lhVal hR YA)
  have U : lhVal y<FirstChartBeyondCycle R :=
    (lhVal_lt_kappaVal_of_lt hR Y B).trans_eq (firstChartBeyondCycle_is_native_wall hR).1
  have C : (ω:O)≤lhVal x := W.trans ((le_kappaVal hR XA).trans (kappaVal_le_lhVal hR XA))
  rw [roomHostIndex,roomHostIndex,least_room_host_of_root_eq_wall hR xp (XY.trans Y),
    least_room_host_of_root_eq_wall hR yp Y]
  exact least_room_hosts_strict hR L U C (lhVal_mem XA)

theorem room_host_index_continuous {R : Rows} (hR : presents (·≤2) false R)
    {x : O} (W : (ω:O)<x) (X : x<FirstChartBeyondCycle R) (L : IsSuccLimit x) :
    roomHostIndex R x=⨆ j : Set.Iio x,roomHostIndex R (max j.val ω) := by
  let m := kappaVal R x
  have B := (firstChartBeyondCycle_spec hR).1.1
  have xa := X.trans B
  have M : m<FirstChartBeyondCycle R :=
    (kappaVal_strictMono hR X B).trans_eq (firstChartBeyondCycle_is_native_wall hR).1
  let q (j : Set.Iio x) := lhVal (max j.val ω)
  letI : Small.{0} (Set.Iio x) := small_Iio x
  letI : Nonempty (Set.Iio x) := ⟨⟨ω,W⟩⟩
  have P (j : Set.Iio x) : (ω:O)≤q j ∧ q j<m ∧ q j∈canonicalRange 2 := by
    have J : max j.val ω < x := max_lt j.property W
    have JA := J.trans xa
    exact ⟨(le_max_right _ _).trans ((le_kappaVal hR JA).trans (kappaVal_le_lhVal hR JA)),
      lhVal_lt_kappaVal_of_lt hR J xa,lhVal_mem JA⟩
  have C (z : O) (Z : z<m) : ∃ j,z < q j := by
    have Z' : z<⨆ j : Set.Iio x,lhVal j.val :=
      Z.trans_eq (iSup_lhVal_eq_kappaVal_limit hR L xa).symm
    obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.1 Z'
    refine ⟨j,J.trans_le ?_⟩
    rcases (le_max_left j.val (ω:O)).lt_or_eq with H|H
    · exact (lhVal_lt_kappaVal_of_lt hR H ((max_lt j.property W).trans xa)).le.trans
        (kappaVal_le_lhVal hR ((max_lt j.property W).trans xa))
    · exact (congrArg lhVal H).le
  change leastRoomHost R m=_
  rw [least_room_host_continuous_at_canonical_demands hR M q P C]
  apply congrArg (fun f : Set.Iio x→O=>⨆ j,f j)
  funext j
  change leastRoomHost R (lhVal (max j.val ω)) =
    leastRoomHost R (kappaVal R (max j.val ω))
  exact (least_room_host_of_root_eq_wall hR (omega0_pos.trans_le (le_max_right _ _))
    ((max_lt j.property W).trans X)).symm

#print axioms cofinal_exact_cycle_hosts_supply_limit
#print axioms least_room_host_continuous_at_canonical_demands
#print axioms room_host_index_strict
#print axioms room_host_index_continuous
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeRoomContinuity
