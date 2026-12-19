import LogicUnity.CrossRepo.DotWilkenBridgeExactWidthBeforeNext
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenHeight DotWilkenBridgePowerStarts DotWilkenBridgeLowKappaLinear
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeRepairedLowRho DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeExactWidthBeforeNext
open HeightStopsTerminalCaps (nextEps)
open Wilken2021W26PrincipalComponents (eval)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W37FullLocalNu (fullNu_zero fullNu_successor fullNu_lim dualAt)
open DotWilkenBridgeNuRayReduction (fixedOffset)
noncomputable section
set_option maxHeartbeats 1500000

theorem native_width_matches_repaired_before_BHO {R : Rows}
    (hR : presents (·≤2) false R) {a g : O}
    (aA : a<A) (E : IsEps a) (H : a≤towerID 1) (K : kappaVal R a=a)
    (N : g<muVal R a) (M : g<muBase 1 a) :
    nuWidth R a g=fixedOffset a g+(dualAt a g:O)*a := by
  have P := native_powerCap_matches_repaired_offset hR aA E H N M
  suffices K1 : powerCap R a (logend g)=nuWidth R a g from K1.symm.trans P
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  rcases eq_zero_or_pos g with rfl|gp
  · have w0 : nuWidth R a 0=a := by
      rw [nuWidth,nuVal_succ_eq_lh2_add_kappa hR a1 aA ai N,
        lh2_nuVal_zero hR a1 aA ai,nuVal_zero hR a1 aA ai,Ordinal.add_sub_cancel,K]
    have nt : (ω:O)^(0:O)<muVal R a := by
      rw [opow_zero]; exact one_lt_omega0.trans_le (omega0_le_muVal hR aA E)
    rw [show logend (0:O)=0 by simp [logend],powerCap_below_base hR aA E a1.pos nt,
      zero_add,mul_one,w0]
  · let z := (lastSplit g).1
    have D := lastSplit_spec gp.ne'
    have T : (ω:O)^logend g=(lastSplit g).2 := opow_logend gp.ne'
    have F : z+(ω:O)^logend g=g := (congrArg (z+·) T).trans D.1.symm
    have qg := (le_add_self : (ω:O)^logend g≤z+(ω:O)^logend g).trans_eq F
    have Q := powerWidthIdx_mul hR aA E (qg.trans_lt N)
    rw [K] at Q
    rw [powerCap,Q]
    conv_rhs =>
      rw [←F,nuWidth_shift hR aA E (opow_pos _ omega0_pos) (F.symm ▸ N)]

theorem native_repaired_nu_entire_common_domain {R : Rows}
    (hR : presents (·≤2) false R) {a : O}
    (aA : a<A) (E : IsEps a) (H : a≤towerID 1) (K : kappaVal R a=a) :
    ∀ b≤muVal R a, b≤muBase 1 a → nuVal R a b=fixedOps.nu [a] b := by
  have ai := eps_first_sector_bho_inf H
  obtain ⟨a1,ad⟩ := admissible_epsilon E
  let S := singletonScope a E ai
  have SM := singleton_scope_mu E ai
  have Ev : eval [a]=a :=
    (DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval (epsP₁₉ E) ai).symm.trans
      (first_sector_epsilon_grid_identity E H)
  have C := mu_le_next_epsilon_through_BHO E H
  have mono := repaired_nu_strict_through_BHO E H
  intro b
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    intro N M
    by_cases Nz : b=0
    · subst b
      rw [nuVal_zero hR a1 aA ad,K,fixed_singleton_fullNu E ai M,fullNu_zero]
      exact Ev.symm
    by_cases Succ : ∃ g : O, b=g+1
    · obtain ⟨g,rfl⟩ := Succ
      have gn := (lt_add_one g).trans_le N
      have gm := (lt_add_one g).trans_le M
      rw [←nuWidth_endpoint hR aA E gn,native_width_matches_repaired_before_BHO hR aA E H K gn gm,
        ih g (lt_add_one _) gn.le gm.le,fixed_singleton_fullNu E ai M,fullNu_successor,
        ←fixed_singleton_fullNu E ai gm.le]
      change fixedOps.nu [a] g+(fixedOffset a g+(dualAt a g:O)*a)=
        fixedOps.nu [a] g+fixedOffset a g+(dualAt a g:O)*eval [a]
      rw [Ev,add_assoc]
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
          ((ih q.1 q.2 (q.2.le.trans N) (q.2.le.trans M)).trans_lt
            (mono _ _ q.2 M)).le
      · have L := nuVal_grid_lower hR aA E N
        rw [K] at L
        exact F.trans_le L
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
        simpa only [mul_one] using mul_lt_mul_of_pos_left d1 (zero_lt_one.trans a1)
      have dn1 : dualAt a g≤1 := Nat.sub_le _ _
      have cast : ((dualAt a g:ℕ):O)≤1 := by exact_mod_cast dn1
      have du : ((dualAt a g:ℕ):O)*a≤a := by
        simpa only [one_mul] using mul_le_mul_left cast a
      have J := nuWidth_endpoint hR aA E gn
      rw [nuVal_succ_eq_lh2_add_kappa hR a1 aA ad gn,K] at J
      rw [Vn,ih d dx dn dm,
        fixed_singleton_fullNu E ai M,fullNu_lim [a] a _ _ lim W g0,
        ←fixed_singleton_fullNu E ai gm.le,←fixed_singleton_fullNu E ai dm]
      change lh2 R (nuVal R a g)+fixedOps.nu [a] d =
        fixedOps.nu [a] g+fixedOffset a g+fixedOps.nu [a] d
      conv_lhs => rw [←Dp.add_eq_right aD,←add_assoc,←J,
        native_width_matches_repaired_before_BHO hR aA E H K gn gm,
        ih g gx gn.le gm.le,add_assoc,add_assoc,Dp.add_eq_right (du.trans_lt aD),←add_assoc]

theorem native_row_two_from_repaired_nonterminal {R : Rows}
    (hR : presents (·≤2) false R) {a b y : O}
    (aA : a<A) (E : IsEps a) (H : a≤towerID 1) (K : kappaVal R a=a)
    (N : b<muVal R a) (M : b+1≤muBase 1 a) :
    R 2 (fixedOps.nu [a] b) y ↔
      fixedOps.nu [a] b≤y ∧ y<fixedOps.nu [a] (b+1) ∧ a∣y := by
  obtain ⟨a1,ad⟩ := admissible_epsilon E
  have P := rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ad N.le (x:=y)
  rw [blockJBar,if_pos N,K] at P
  rw [native_repaired_nu_entire_common_domain hR aA E H K b N.le ((lt_add_one b).le.trans M),
    native_repaired_nu_entire_common_domain hR aA E H K (b+1) (Order.add_one_le_of_lt N) M] at P
  exact P.trans and_assoc

theorem native_terminal_nextEps_row_two_exact {R : Rows}
    (hR : presents (·≤2) false R) {a y : O}
    (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (M : muVal R a=nextEps a) :
    R 2 (nextEps a) y ↔
      nextEps a≤y ∧ y≤nextEps a*(ω+1) ∧ a∣y := by
  let c := nextEps a
  let e := c*(ω+1)
  obtain ⟨a1,ad⟩ := admissible_epsilon E
  have ap := zero_lt_one.trans a1
  have Q := DotWilkenBridgeNativeEndpointCell.native_terminal_wall_nextEps_cell hR aA E K M
  have P := rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ad M.ge (x:=y)
  rw [blockJBar,if_neg (by rw [M]; exact lt_irrefl _),K,
    DotWilkenBridgeNativeNextEpsNu.native_nu_at_admitted_nextEps hR aA E K M.ge] at P
  change (R 2 c y ↔ (c≤y ∧ y≤lhVal a) ∧ a∣y) at P
  rw [P]
  constructor
  · rintro ⟨⟨cy,yl⟩,dvd⟩
    refine ⟨cy,?_ ,dvd⟩
    by_contra! ey
    obtain ⟨j,Y⟩ := dvd
    have F : a*e=e := by
      change a*(c*(ω+1))=c*(ω+1)
      rw [←mul_assoc,NativeMuFirstLevel.mul_absorb E (HeightStopsTerminalCaps.nextEps_isEps a)
        (HeightStopsTerminalCaps.lt_nextEps a)]
    have ej := (mul_lt_mul_iff_right₀ ap).1 (F.trans_lt (ey.trans_eq Y))
    have G : a*(e+1)=e+a := by rw [mul_add_one,F]
    have L : e+a≤y := G.symm.trans_le ((mul_le_mul_right (Order.add_one_le_of_lt ej) a).trans_eq Y.symm)
    exact (yl.trans_lt Q.2).not_ge L
  · rintro ⟨cy,ye,dvd⟩
    exact ⟨⟨cy,ye.trans Q.1⟩,dvd⟩

#print axioms native_row_two_from_repaired_nonterminal
#print axioms native_terminal_nextEps_row_two_exact
#print axioms native_width_matches_repaired_before_BHO
#print axioms native_repaired_nu_entire_common_domain
end
end LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu
