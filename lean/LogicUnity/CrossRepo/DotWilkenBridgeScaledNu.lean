import LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu
import LogicUnity.CrossRepo.DotWilkenBridgeCriticalSuccessorFactor

namespace LogicUnity.CrossRepo.DotWilkenBridgeScaledNu
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenHeight DotWilkenBridgePowerStarts DotWilkenBridgeLowKappaLinear
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeRepairedLowRho DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeExactWidthBeforeNext DotWilkenBridgeCriticalSuccessorFactor
open Wilken2021W26PrincipalComponents (eval)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W37FullLocalNu (fullNu_zero fullNu_successor fullNu_lim dualAt)
open DotWilkenBridgeNuRayReduction (fixedOffset)
noncomputable section
set_option maxHeartbeats 1500000

def rescaleNu (a k x : O) : O := k*(x/a)

theorem rescale_grid {a k i : O} (ap : 0<a) : rescaleNu a k (a*i)=k*i := by
  rw [rescaleNu,Ordinal.mul_div_cancel _ ap.ne']

theorem rescale_add_grid {a k x y : O} (ap : 0<a) (X : a∣x) (Y : a∣y) :
    rescaleNu a k (x+y)=rescaleNu a k x+rescaleNu a k y := by
  obtain ⟨i,rfl⟩ := X
  obtain ⟨j,rfl⟩ := Y
  rw [←mul_add,rescale_grid ap,rescale_grid ap,rescale_grid ap,mul_add]

theorem rescale_le_of_grid {a k x y : O} (ap : 0<a)
    (X : a∣x) (Y : a∣y) (L : x≤y) : rescaleNu a k x≤rescaleNu a k y := by
  obtain ⟨i,rfl⟩ := X
  obtain ⟨j,rfl⟩ := Y
  rw [rescale_grid ap,rescale_grid ap]
  exact mul_le_mul_right ((mul_le_mul_iff_right₀ ap).1 L) _

theorem native_width_rescale {R : Rows}
    (hR : presents (·≤2) false R) {a g : O}
    (aA : a<A) (E : IsEps a) (H : a≤towerID 1)
    (N : g<muVal R a) (M : g<muBase 1 a) :
    let w := fixedOffset a g+(dualAt a g:O)*a
    a∣w ∧ nuWidth R a g=rescaleNu a (kappaVal R a) w := by
  have P := native_powerCap_matches_repaired_offset hR aA E H N M
  have ap := (one_lt_of_eps E).pos
  refine ⟨⟨_,P.symm⟩,?_⟩
  rw [←P,powerCap,rescale_grid ap]
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  rcases eq_zero_or_pos g with rfl|gp
  · have w0 : nuWidth R a 0=kappaVal R a := by
      rw [nuWidth,nuVal_succ_eq_lh2_add_kappa hR a1 aA ai N,
        lh2_nuVal_zero hR a1 aA ai,nuVal_zero hR a1 aA ai,Ordinal.add_sub_cancel]
    have nt : (ω:O)^(0:O)<muVal R a := by
      rw [opow_zero]; exact one_lt_omega0.trans_le (omega0_le_muVal hR aA E)
    have P0 := powerCap_below_base hR aA E ap nt
    simp only [zero_add,mul_one] at P0
    have W0 : powerWidthIdx R a 0=1 :=
      mul_left_cancel₀ ap.ne' (P0.trans (mul_one a).symm)
    rw [w0,show logend (0:O)=0 by simp [logend],W0,mul_one]
  · let z := (lastSplit g).1
    have D := lastSplit_spec gp.ne'
    have T : (ω:O)^logend g=(lastSplit g).2 := opow_logend gp.ne'
    have F : z+(ω:O)^logend g=g := (congrArg (z+·) T).trans D.1.symm
    have qg := (le_add_self : (ω:O)^logend g≤z+(ω:O)^logend g).trans_eq F
    have Q := powerWidthIdx_mul hR aA E (qg.trans_lt N)
    rw [Q]
    conv_lhs =>
      rw [←F,nuWidth_shift hR aA E (opow_pos _ omega0_pos) (F.symm ▸ N)]

theorem native_repaired_nu_rescaled_entire_common_domain {R : Rows}
    (hR : presents (·≤2) false R) {a : O}
    (aA : a<A) (E : IsEps a) (H : a≤towerID 1) :
    ∀ b≤muVal R a, b≤muBase 1 a →
      nuVal R a b=rescaleNu a (kappaVal R a) (fixedOps.nu [a] b) := by
  have ai := eps_first_sector_bho_inf H
  obtain ⟨a1,ad⟩ := admissible_epsilon E
  have ap := a1.pos
  let k := kappaVal R a
  let S := singletonScope a E ai
  have SM := singleton_scope_mu E ai
  have Ev : eval [a]=a :=
    (DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval (epsP₁₉ E) ai).symm.trans
      (first_sector_epsilon_grid_identity E H)
  have C := mu_le_next_epsilon_through_BHO E H
  have mono := repaired_nu_strict_through_BHO E H
  have dv : ∀ {b : O}, b≤muBase 1 a → a∣fixedOps.nu [a] b :=
    fun {_} b => fixed_nu_singleton_dvd_through_bho E H b
  intro b
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    intro N M
    by_cases Nz : b=0
    · subst b
      rw [nuVal_zero hR a1 aA ad,fixed_singleton_fullNu E ai M,fullNu_zero]
      change k=rescaleNu a k (eval [a])
      rw [Ev]
      simpa using (rescale_grid (k:=k) (i:=1) ap).symm
    by_cases Succ : ∃ g : O, b=g+1
    · obtain ⟨g,rfl⟩ := Succ
      have gn := (lt_add_one g).trans_le N
      have gm := (lt_add_one g).trans_le M
      obtain ⟨WD,We⟩ := native_width_rescale hR aA E H gn gm
      rw [←nuWidth_endpoint hR aA E gn,We,
        ih g (lt_add_one _) gn.le gm.le,fixed_singleton_fullNu E ai M,fullNu_successor,
        ←fixed_singleton_fullNu E ai gm.le]
      change rescaleNu a k (fixedOps.nu [a] g) +
        rescaleNu a k (fixedOffset a g+(dualAt a g:O)*a)=
        rescaleNu a k (fixedOps.nu [a] g+fixedOffset a g+(dualAt a g:O)*eval [a])
      rw [Ev,add_assoc,rescale_add_grid ap (dv gm.le) WD]
    have lim : IsSuccLimit b := by
      rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
      refine ⟨Nz,fun x X => (Order.succ_le_of_lt X).lt_of_ne ?_⟩
      intro Eq
      exact Succ ⟨x,by simpa [Order.succ_eq_add_one] using Eq.symm⟩
    by_cases P : IsAddPrincipal b
    · have b1 := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit lim)
      have F := repaired_principal_nu_next_epsilon E H P b1 M (M.trans C) S SM
      refine le_antisymm ?_ ?_
      · rw [nuVal_isLimit_eq_iSup hR a1 aA ad lim N]
        exact Ordinal.iSup_le fun q =>
          (ih q.1 q.2 (q.2.le.trans N) (q.2.le.trans M)).trans_le
            (rescale_le_of_grid ap (dv (q.2.le.trans M)) (dv M) (mono _ _ q.2 M).le)
      · rw [F,rescale_grid ap]
        exact nuVal_grid_lower hR aA E N
    · let g := (lastSplit b).1
      let d := (lastSplit b).2
      have W : IsLastSplit g d b := lastSplit_spec Nz
      have gx : g<b := W.lt
      have g0 : g≠0 := by
        intro z
        have e := W.1
        rw [z,zero_add] at e
        exact P (e.symm ▸ ⟨W.2.1,W.2.2.1⟩)
      have d1 : 1<d := by
        refine (Order.one_le_iff_ne_zero.2 W.2.2.1).lt_of_ne ?_
        intro Eq
        have e := W.1
        rw [←Eq] at e
        exact (not_isSuccLimit_add_one g) (e ▸ lim)
      have dx : d<b := by
        refine (W.1.symm ▸ (le_add_self : d≤g+d)).lt_of_ne ?_
        intro E'
        exact P (E' ▸ ⟨W.2.1,W.2.2.1⟩)
      have gn := gx.trans_le N
      have gm := gx.trans_le M
      have dn := dx.le.trans N
      have dm := dx.le.trans M
      have Z : (g+1)+d=b := by rw [add_assoc,W.2.1.add_eq_right d1,←W.1]
      have Vn := nuVal_add_succ hR a1 aA ad gn dn
      rw [Z] at Vn
      have dE := repaired_principal_nu_next_epsilon E H ⟨W.2.1,W.2.2.1⟩ d1 dm (dm.trans C) S SM
      have Dp : IsPrincipal (·+·) (fixedOps.nu [a] d) := by
        rw [dE]
        exact (eval_mul_principal (epsP₁₉ E) ⟨W.2.1,W.2.2.1⟩).1
      have aD : a<fixedOps.nu [a] d := by
        rw [dE]
        simpa only [mul_one] using mul_lt_mul_of_pos_left d1 ap
      have dn1 : dualAt a g≤1 := Nat.sub_le _ _
      have cast : ((dualAt a g:ℕ):O)≤1 := by exact_mod_cast dn1
      have du : ((dualAt a g:ℕ):O)*a≤a := by
        simpa only [one_mul] using mul_le_mul_left cast a
      have J := nuWidth_endpoint hR aA E gn
      rw [nuVal_succ_eq_lh2_add_kappa hR a1 aA ad gn] at J
      obtain ⟨WD,We⟩ := native_width_rescale hR aA E H gn gm
      have start_d := ih d dx dn dm
      have dK : nuVal R a d=k*d := start_d.trans (by rw [dE,rescale_grid ap])
      have abs : k+nuVal R a d=nuVal R a d := by
        rw [dK]
        calc
          _ = k*1+k*d := congrArg (·+k*d) (mul_one k).symm
          _ = _ := by rw [←mul_add,W.2.1.add_eq_right d1]
      have AE : fixedOps.nu [a] b=
          fixedOps.nu [a] g+(fixedOffset a g+(dualAt a g:O)*a)+fixedOps.nu [a] d := by
        rw [fixed_singleton_fullNu E ai M,fullNu_lim [a] a _ _ lim W g0,
          ←fixed_singleton_fullNu E ai gm.le,←fixed_singleton_fullNu E ai dm]
        change fixedOps.nu [a] g+fixedOffset a g+fixedOps.nu [a] d=_
        rw [add_assoc,add_assoc,add_assoc,Dp.add_eq_right (du.trans_lt aD)]
      rw [Vn,←abs,←add_assoc,←J,We,ih g gx gn.le gm.le,start_d,AE]
      rw [rescale_add_grid ap (dvd_add (dv gm.le) WD) (dv dm),
        rescale_add_grid ap (dv gm.le) WD,add_assoc]

theorem native_repaired_nu_index_quotients_agree {R : Rows}
    (hR : presents (·≤2) false R) {a b : O} (aA : a<A) (E : IsEps a)
    (H : a≤towerID 1) (N : b≤muVal R a) (M : b≤muBase 1 a) :
    nuVal R a b/kappaVal R a=fixedOps.nu [a] b/a := by
  rw [native_repaired_nu_rescaled_entire_common_domain hR aA E H b N M,rescaleNu,
    Ordinal.mul_div_cancel _ (native_kappa_gt_one hR aA E).pos.ne']

#print axioms native_width_rescale
#print axioms native_repaired_nu_rescaled_entire_common_domain
#print axioms native_repaired_nu_index_quotients_agree
end
end LogicUnity.CrossRepo.DotWilkenBridgeScaledNu
