import LogicUnity.CrossRepo.AnswerCoreFirstChainThreshold
import LogicUnity.CrossRepo.DotWilkenBridgeHighStarts

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeRestartGrid
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight DotWilkenBridgeBlockFold
open DotWilkenBridgePowerStarts DotWilkenBridgeHighStarts
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2100000

/-- A power with the exact ν-grid start and a normalized bar width at
most that power has an exact ν-grid start at its next ω-power. -/
theorem native_grid_start_successor_of_small_cap {R : Rows}
    (hR : presents (·≤2) false R) {a i : O}
    (aA : a<A) (E : (ω:O)^a=a) (ip : 0 < i)
    (H : (ω:O)^(i+1)≤muVal R a)
    (Start : nuVal R a ((ω:O)^i)=kappaVal R a*(ω:O)^i)
    (Cap : powerCap R a i≤(ω:O)^i) :
    nuVal R a ((ω:O)^(i+1))=kappaVal R a*(ω:O)^(i+1) := by
  let D : O := (ω:O)^i
  let k := kappaVal R a
  let B := k*D*2
  have dp : 0<D := opow_pos _ omega0_pos
  have d1 : 1<D := one_lt_opow.2 ⟨one_lt_omega0,ip.ne'⟩
  have kp : 0<k := (native_kappa_gt_one hR aA E).pos
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have H' : D*ω≤muVal R a := by simpa only [D,opow_add_one] using H
  have H1 : D≤muVal R a := ((mul_one D).symm.le.trans (mul_le_mul_right one_lt_omega0.le D)).trans H'
  have W : (1:O)+D=D := (isPrincipal_add_omega0_opow i).add_eq_right d1
  have F (n : Nat) : D*(n:O)<D*ω := (Ordinal.isNormal_mul_right dp).strictMono (natCast_lt_omega0 n)
  have cap (n : Nat) : lh2 R (nuVal R a (D*(n:O)))≤nuVal R a (D*(n:O))+k*D := by
    cases n with
    | zero =>
      rw [Nat.cast_zero,mul_zero,lh2_nuVal_zero hR a1 aA ai,nuVal_zero hR a1 aA ai]
      exact le_self_add
    | succ n =>
      let x := D*((n+1:ℕ):O)
      have x0 : 0<x := mul_pos dp (by exact_mod_cast Nat.succ_pos n)
      have xm := (F (n+1)).trans_le H'
      have G : logend x=i :=
        (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective
          ((opow_logend x0.ne').trans (tEnd_eq (isPrincipal_add_omega0_opow i) dp.ne' rfl))
      have XD : D≤x := by rw [show x=D*((n:O)+1) from by simp only [x,Nat.cast_succ],mul_add_one]; exact le_add_self
      have Dm : D<muVal R a := XD.trans_lt xm
      have P : powerCap R a i=a*powerWidthIdx R a i := rfl
      have Ci : powerWidthIdx R a i≤D := by
        change powerCap R a i≤D at Cap
        rw [P] at Cap
        exact ((one_mul (powerWidthIdx R a i)).symm.le.trans
          (mul_le_mul_left a1.le _)).trans Cap
      have Xeq : x=D*(n:O)+D := by change D*((n+1:ℕ):O)=_; rw [Nat.cast_succ,mul_add_one]
      have WW : nuWidth R a x=k*powerWidthIdx R a i := by
        rw [Xeq,nuWidth_shift hR aA E dp (Xeq ▸ xm),←powerWidthIdx_mul hR aA E Dm]
      have L1 := (nuWidth_endpoint hR aA E xm).trans (nuVal_succ_eq_lh2_add_kappa hR a1 aA ai xm)
      have V : lh2 R (nuVal R a x)≤nuVal R a x+nuWidth R a x := le_self_add.trans_eq L1.symm
      rw [WW] at V
      exact V.trans (add_le_add_right (mul_le_mul_right Ci k) _)
  have U : ∀ n : Nat, nuVal R a (D*(n:O))≤B*((n:O)+1) := by
    intro n
    induction n with
    | zero =>
      have J : k≤k*D := (mul_one k).symm.le.trans (mul_le_mul_right d1.le k)
      have K : k*D≤B := by
        change k*D≤k*D*2
        rw [Ordinal.mul_two]
        exact le_self_add
      simpa only [Nat.cast_zero,mul_zero,zero_add,mul_one,nuVal_zero hR a1 aA ai] using J.trans K
    | succ n IH =>
      have nm : D*(n:O)<muVal R a := (F n).trans_le H'
      have Add : nuVal R a (D*((n+1:ℕ):O))=lh2 R (nuVal R a (D*(n:O)))+nuVal R a D := by
        rw [Nat.cast_succ,mul_add_one,←W,←add_assoc,W]
        simpa only [add_assoc,W] using nuVal_add_succ hR a1 aA ai nm H1
      rw [Add,Nat.cast_succ,mul_add_one,Start]
      exact (add_le_add (cap n) le_rfl).trans (by
        rw [add_assoc,←Ordinal.mul_two]
        exact add_le_add_left IH _)
  have BD : B*ω=k*(D*ω) := by
    change (k*D*2)*ω=_
    rw [mul_assoc (k*D),show (2:O)*ω=ω from Ordinal.natCast_mul_omega0 (n:=2) (by decide),mul_assoc]
  refine le_antisymm ?_ (nuVal_grid_lower hR aA E H)
  have P : IsSuccLimit (D*ω) := (show (ω:O)^(i+1)=D*ω by rw [opow_add_one]) ▸
    RnCarlsonRecurrence.isSuccLimit_omega0_opow ((lt_add_one i).pos)
  rw [opow_add_one,nuVal_isLimit_eq_iSup hR a1 aA ai P H']
  apply Ordinal.iSup_le
  intro x
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt dp.ne').1 x.2)
  have XL : x.1<D*((n+1:ℕ):O) := by
    rw [Nat.cast_succ,←N,mul_add_one]
    conv_lhs => rw [←Ordinal.div_add_mod x.1 D]
    exact (add_lt_add_iff_left _).2 (Ordinal.mod_lt _ dp.ne')
  have m := (F (n+1)).le.trans H'
  have T := (nuVal_le_nuVal_iff hR a1 aA ai (XL.le.trans m) m).2 XL.le
  have Cf : (((n+1:ℕ):O)+1)<ω := by
    rw [←Nat.cast_succ]
    exact natCast_lt_omega0 _
  exact T.trans ((U (n+1)).trans ((mul_le_mul_right Cf.le B).trans_eq BD))

theorem native_first_restart_grid_start {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (H : (ω:O)^(a*ω+1)≤muVal R a) :
    nuVal R a ((ω:O)^(a*ω+1))=kappaVal R a*(ω:O)^(a*ω+1) := by
  have a1 := (admissible_epsilon E).1
  have a0 := a1.pos
  have ae : (ω:O)<a := by
    have J := (isNormal_opow one_lt_omega0).strictMono a1
    rwa [opow_one,E] at J
  have i0 : 0<a*ω := mul_pos a0 omega0_pos
  have L : (ω:O)^(a*ω)<muVal R a :=
    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (a*ω))).trans_le H
  have S := nuVal_power_exact_through_first_cycles hR aA E le_rfl i0 L.le
  apply native_grid_start_successor_of_small_cap hR aA E i0 H S
  rw [powerCap_cycle_limit_exact hR aA E L,opow_mul,E]
  have J : a*ω+2<a*a := by
    calc
      a*ω+2<a*ω+a := (add_lt_add_iff_left _).2
        (by simpa only [Nat.cast_two] using (natCast_lt_omega0 2).trans ae)
      _=a*(ω+1) := (mul_add_one _ _).symm
      _≤a*a := mul_le_mul_right ((E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow a0 : IsSuccLimit a).add_one_lt ae).le _
  have T : a*(a*ω+2)<a^(3:O) := by
    have K := mul_lt_mul_of_pos_left J a0
    have A3 : a^(3:O)=a*(a*a) := by
      rw [show (3:O)=2+1 by norm_num,opow_add,opow_one,
        show (2:O)=1+1 by norm_num,opow_add,opow_one,mul_assoc]
    exact K.trans_eq A3.symm
  exact (T.trans ((isNormal_opow a1).strictMono (by simpa only [Nat.cast_ofNat] using natCast_lt_omega0 3))).le

theorem first_native_restart_wall_closed_form {R : Rows} (hR : presents (·≤2) false R) :
    let a := FirstChartBeyondCycle R
    lhVal a=a^ω*ω+a*(a*ω+2) := by
  let a := FirstChartBeyondCycle R
  obtain ⟨aA,E,_⟩ := (firstChartBeyondCycle_spec hR).1
  obtain ⟨U,_,W⟩ := firstChartBeyondCycle_muVal_eq hR
  have K := (firstChartBeyondCycle_is_native_wall hR).1
  have N := native_first_restart_grid_start hR aA E U.ge
  change kappaVal R a=a at K
  change lhVal a=a^ω*ω+a*(a*ω+2)
  rw [W,N,K,opow_add_one,opow_mul,E,←mul_assoc,
    ←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]

#print axioms native_grid_start_successor_of_small_cap
#print axioms native_first_restart_grid_start
#print axioms first_native_restart_wall_closed_form
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeRestartGrid

