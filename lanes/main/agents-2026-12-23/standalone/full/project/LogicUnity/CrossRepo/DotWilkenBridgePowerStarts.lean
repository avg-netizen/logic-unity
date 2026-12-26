-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenBridgePowerStarts; 147 of 160 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenBridgeBlockFold

/-! # DotWilkenBridgePowerStarts

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenBridgePowerStarts:
`nuVal_power_exact_of_small`.
-/

namespace LogicUnity.CrossRepo.DotWilkenBridgePowerStarts

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight DotWilkenBridgeBlockFold

theorem nuVal_grid_lower {R : Rows} (hR : presents (·≤2) false R)
    {α x : O} (aA : α<A) (ep : (ω:O)^α=α) (xm : x≤muVal R α) :
    kappaVal R α*x≤nuVal R α x := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra! bad
    obtain ⟨y,Y⟩ := (nuVal_mem_nuSet hR a1 aA ai xm).2.1
    have yx := (mul_lt_mul_iff_right₀ kp).1 (Y.symm.trans_lt bad)
    have L := ih y yx (yx.le.trans xm)
    have S := (nuVal_lt_nuVal_iff hR a1 aA ai (yx.le.trans xm) xm).2 yx
    exact (L.trans_lt S).ne Y.symm

/-- The positive-power ν starts in the small-μ regime are
exactly the ordinal grid positions, not just asymptotic bounds. -/
theorem nuVal_power_exact_of_small {R : Rows} (hR : presents (·≤2) false R)
    {α η : O} (aA : α<A) (ep : (ω:O)^α=α) (small : muVal R α<α)
    (ηp : 0<η) (ηm : (ω:O)^η≤muVal R α) :
    nuVal R α ((ω:O)^η)=kappaVal R α*(ω:O)^η := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let k := kappaVal R α
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  apply le_antisymm _ (nuVal_grid_lower hR aA ep ηm)
  revert ηp ηm
  induction η using Ordinal.limitRecOn with
  | zero => intro h; exact (lt_irrefl _ h).elim
  | add_one i ih =>
    intro _ hm
    let D : O := (ω:O)^i
    have Dp : 0<D := opow_pos _ omega0_pos
    have im : D≤muVal R α := (opow_le_opow_right omega0_pos (lt_add_one i).le).trans hm
    have Goal : D*ω≤muVal R α := by
      change (ω:O)^i*ω≤muVal R α
      rwa [←opow_add_one]
    let B := k*D*4
    have Bω : B*ω=k*(D*ω) := by
      change (k*D*4)*ω = _
      rw [mul_assoc (k*D), (show (4:O)*ω=ω from Ordinal.natCast_mul_omega0 (n:=4) (by decide)),mul_assoc]
    have iwidth : i<α := (Ordinal.right_le_opow i one_lt_omega0).trans_lt (im.trans_lt small)
    have Dk : nuVal R α D≤k*D*2 := by
      rcases eq_zero_or_pos i with rfl|p
      · have N := nuVal_succ_eq_lh2_add_kappa hR a1 aA ai
          (muVal_pos_of_epsilon hR aA ep)
        simpa only [D,opow_zero,mul_one,Ordinal.mul_two,zero_add,lh2_nuVal_zero hR a1 aA ai]
          using N.le
      · have L : nuVal R α D≤k*D := ih p im
        exact L.trans ((mul_one (k*D)).symm.le.trans (mul_le_mul_right (by norm_num : (1:O)≤2) _))
    have DnatLT (n : ℕ) : D*(n:O)<D*ω :=
      (Ordinal.isNormal_mul_right Dp).strictMono (natCast_lt_omega0 n)
    have ub : ∀ n : ℕ, nuVal R α (D*(n:O))≤ B*((n:O)+1) := by
      intro n
      induction n with
      | zero =>
        have one : k≤k*D := (mul_one k).symm.le.trans
          (mul_le_mul_right (Order.one_le_iff_pos.2 Dp) k)
        have two : (1:O)≤4 := by norm_num
        simpa only [Nat.cast_zero,mul_zero,zero_add,mul_one,nuVal_zero hR a1 aA ai] using
          one.trans ((mul_one (k*D)).symm.le.trans (mul_le_mul_right two (k*D)))
      | succ n hn =>
        rcases eq_zero_or_pos i with rfl|ip
        · have nω : (n:O)<muVal R α := by
            exact (natCast_lt_omega0 n).trans_le (by simpa only [D,opow_zero,one_mul] using Goal)
          have l2 : lh2 R (nuVal R α (n:O)) = nuVal R α (n:O) := by
            cases n with
            | zero =>
              simpa only [Nat.cast_zero,nuVal_zero hR a1 aA ai] using
                (lh2_nuVal_zero hR a1 aA ai)
            | succ t =>
              rw [Nat.cast_succ]
              exact lh2_nuVal_succ_eq_self hR a1 aA ai ((lt_add_one _).trans nω)
          have hn' : nuVal R α (n:O) ≤ B*((n:O)+1) := by
            simpa only [D,opow_zero,one_mul] using hn
          have bK : k≤B := by
            simpa only [B,D,opow_zero,mul_one] using
              (mul_le_mul_right (by norm_num : (1:O)≤4) k : k*1≤k*4)
          change nuVal R α ((ω:O)^0 * (↑(n+1):O)) ≤ B*(↑(n+1)+1)
          rw [opow_zero,one_mul,Nat.cast_succ,nuVal_succ_eq_lh2_add_kappa hR a1 aA ai nω,
            l2,mul_add_one]
          exact add_le_add hn' bK
        · have uP : (1:O)<D := by
            rw [←opow_zero ω]
            exact (opow_lt_opow_iff_right one_lt_omega0).2 ip
          have absorb : (1:O)+D=D := (isPrincipal_add_omega0_opow i).add_eq_right uP
          have yn : D*(n:O)<muVal R α := (DnatLT n).trans_le Goal
          have E : nuVal R α (D*(↑(n+1):O))=
              lh2 R (nuVal R α (D*(n:O)))+nuVal R α D := by
            rw [Nat.cast_succ,mul_add_one,←absorb,←add_assoc,absorb]
            have J := nuVal_add_succ hR a1 aA ai yn im
            simpa only [add_assoc,absorb] using J
          have d2 : i+1≤D+D :=
            add_le_add (right_le_opow i one_lt_omega0) (Order.one_le_iff_pos.2 Dp)
          have Bl : lh2 R (nuVal R α (D*(n:O)))≤nuVal R α (D*(n:O))+k*D*2 := by
            cases n with
            | zero =>
              rw [Nat.cast_zero,mul_zero,lh2_nuVal_zero hR a1 aA ai,nuVal_zero hR a1 aA ai]
              exact le_self_add
            | succ p =>
              have E' : D*(↑(p+1):O)=D*(p:O)+ω^i := by rw [Nat.cast_succ,mul_add_one]
              have W := nonterminal_width_of_last_power hR aA ep iwidth yn E'
              have V := nuWidth_endpoint hR aA ep yn
              rw [W,nuVal_succ_eq_lh2_add_kappa hR a1 aA ai yn] at V
              exact le_self_add.trans (V.symm.le.trans (add_le_add_right
                ((mul_le_mul_right d2 k).trans_eq (by rw [Ordinal.mul_two,mul_add])) _))
          rw [E,Nat.cast_succ,mul_add_one]
          have C : k*D*2+k*D*2=B := by
            change k*D*2+k*D*2=k*D*4
            rw [←mul_add]
            norm_num
          exact (add_le_add Bl Dk).trans (by rw [add_assoc,C]; exact add_le_add_left hn _)
    have hCof : ∀ x < D*ω, ∃ n : ℕ, x < D*((n:O)+1) := by
      intro x xx
      have dvd : x/D<ω := (Ordinal.lt_mul_iff_div_lt Dp.ne').1 xx
      obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 dvd
      refine ⟨n,?_⟩
      rw [←N,mul_add_one]
      conv_lhs => rw [←Ordinal.div_add_mod x D]
      exact (add_lt_add_iff_left _).2 (Ordinal.mod_lt x Dp.ne')
    have Q : (ω:O)^(i+1)=D*ω := by rw [opow_add_one]
    rw [Q,nuVal_isLimit_eq_iSup hR a1 aA ai
      (Q ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (zero_le.trans_lt (lt_add_one i))) Goal]
    apply Ordinal.iSup_le
    intro g
    obtain ⟨n,L⟩ := hCof _ g.2
    have hn : D*((n:O)+1)≤muVal R α := by
      rw [←Nat.cast_succ]
      exact (DnatLT _).le.trans Goal
    have H := (nuVal_le_nuVal_iff hR a1 aA ai (L.le.trans hn) hn).2 L.le
    have t := ub (n+1)
    rw [Nat.cast_succ] at t
    exact H.trans (t.trans (((Ordinal.isNormal_mul_right
      (mul_pos (mul_pos kp Dp) (by norm_num : (0:O)<4))).monotone
        ((show ((n:O)+1)+1<ω by
          rw [←Nat.cast_succ,←Nat.cast_succ]; exact natCast_lt_omega0 _)).le).trans_eq Bω))
  | limit η L ih =>
    intro _ hm
    have le := RnCarlsonRecurrence.isSuccLimit_omega0_opow L.bot_lt
    rw [nuVal_isLimit_eq_iSup hR a1 aA ai le hm]
    apply Ordinal.iSup_le
    intro g
    obtain ⟨δ,δt,gδ⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt L).1 g.2
    let δ' := δ+1
    have δ't : δ'<η := L.add_one_lt δt
    have Dm := ((opow_lt_opow_iff_right one_lt_omega0).2 δ't).le.trans hm
    have gD := gδ.trans_le (opow_le_opow_right omega0_pos (lt_add_one δ).le)
    exact ((nuVal_le_nuVal_iff hR a1 aA ai (gD.le.trans Dm) Dm).2 gD.le).trans
      ((ih δ' δ't (zero_le.trans_lt (lt_add_one δ)) Dm).trans
        (mul_le_mul_right ((opow_lt_opow_iff_right one_lt_omega0).2 δ't).le k))

end LogicUnity.CrossRepo.DotWilkenBridgePowerStarts
