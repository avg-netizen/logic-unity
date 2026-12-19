import LogicUnity.CrossRepo.DotWilkenBridgeCycleKappa
import LogicUnity.CrossRepo.DotWilkenBridgeRepairedLowRho
namespace LogicUnity.CrossRepo.DotWilkenBridgeRepairedFirstCycles
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation (O)
open Wilken2021W26PrincipalComponents (eval)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W86CanonicalTrackingOperators (Scope scope_unique)
open Wilken2021W85ReferenceStackRealization (nu_query_scope)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W37FullLocalNu hiding O
open Wilken2021W87CheckedTrackingOperands (ValidNu)
open Wilken2021W186StrictNuLower (operator_nu_strict_base)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeLowKappaLinear
open DotWilkenBridgeFirstMultiplicationCone
open DotWilkenBridgeNuRayReduction (fixedOffset)
noncomputable section
set_option maxHeartbeats 700000

open DotWilkenBridgeRepairedLowRho (fixed_singleton_fullNu)
open DotWilkenBridgeCycleKappa (fixed_offset_first_cycles)

theorem fixed_nu_cycle_successor {a g : O} (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (G : g+1 ≤ muBase 1 a) (L : logend g < a*ω) :
    fixedOps.nu [a] (g+1)=fixedOps.nu [a] g+a*logend g+a := by
  have ai := eps_first_sector_bho_inf H
  have gt := (lt_add_one g).trans_le G
  have K := first_sector_epsilon_grid_identity A H
  have E : eval [a]=a :=
    (DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval (epsP₁₉ A) ai).symm.trans K
  rw [fixed_singleton_fullNu A ai G,fullNu_successor,←fixed_singleton_fullNu A ai gt.le]
  change fixedOps.nu [a] g+fixedOffset a g+(dualAt a g:O)*eval [a]=_
  rcases fixed_offset_first_cycles A H gt L with ⟨v,V,D,χ⟩|⟨D,χ⟩
  · rw [D,E,χ,Nat.cast_one,one_mul,add_assoc,add_assoc,(principal_of_eps A).add_eq_right V,add_assoc]
  · simp [D,χ,add_assoc]

theorem fixed_nu_cycle_limit_split {a g d b : O} (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (B : b ≤ muBase 1 a) (W : IsLastSplit g d b) (limit : IsSuccLimit b)
    (g0 : g≠0) (d1 : 1 < d) (L : logend g < a*ω) :
    fixedOps.nu [a] b=fixedOps.nu [a] g+a*logend g+fixedOps.nu [a] d := by
  have ai := eps_first_sector_bho_inf H
  let S := singletonScope a A ai
  have sm := singleton_scope_mu A ai
  have gx := W.lt.trans_le B
  have dx : d ≤ muBase 1 a := (W.1.symm ▸ (le_add_self : d ≤ g+d)).trans B
  have nv : ValidNu [a] d := ⟨S,by simp,sm.symm ▸ dx⟩
  have E : eval [a]=a := (DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval
    (epsP₁₉ A) ai).symm.trans (first_sector_epsilon_grid_identity A H)
  have dgt := operator_nu_strict_base nv W.2.2.1
  rw [E] at dgt
  have ep : IsPrincipal (·+·) (fixedOps.nu [a] d) := by
    rw [fixed_nu_principal (by simp) S (sm.symm ▸ dx) ⟨W.2.1,W.2.2.1⟩ d1]
    exact (Wilken2021W25Evaluator.evalO_isAddPrincipal _).1
  rw [fixed_singleton_fullNu A ai B,fullNu_lim [a] a _ _ limit W g0,
    ←fixed_singleton_fullNu A ai gx.le,←fixed_singleton_fullNu A ai dx]
  change fixedOps.nu [a] g+fixedOffset a g+fixedOps.nu [a] d=_
  rcases fixed_offset_first_cycles A H gx L with ⟨v,V,D,_⟩|⟨D,_⟩
  · rw [D,add_assoc,add_assoc,ep.add_eq_right (V.trans dgt),add_assoc]
  · rw [D,add_assoc,add_assoc,ep.add_eq_right dgt,add_assoc]

open OriginalProblems.Patterns
open RnKappaRecursion RnCarlsonRow2Recurrence
open DotAnswerCoreWall (admissible_epsilon)
open DotWilkenBridgeHighStarts (nuVal_power_exact_through_first_cycles)

private theorem cycle_logend {a x : O} (A : IsEps a) (X : x < a^ω) :
    logend x < a*ω := by
  by_cases N : x=0
  · subst x
    rw [show logend (0:O)=0 by simp [logend]]
    exact mul_pos (one_lt_of_eps A).pos omega0_pos
  have q := (opow_logend N).trans_le (tEnd_le N)
  have exp : a^ω=(ω:O)^(a*ω) := by rw [opow_mul,A]
  exact (opow_lt_opow_iff_right one_lt_omega0).1 (q.trans_lt (exp ▸ X))

theorem native_lh2_at_cycle_exponent {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ : O} (aa : a < DotAnswerCoreWall.A) (A : IsEps a)
    (N : ξ < muVal R a) (L : logend ξ < a*ω) :
    lh2 R (nuVal R a ξ)=nuVal R a ξ+kappaVal R a*logend ξ := by
  by_cases zero : ξ=0
  · subst ξ
    exact DotWilkenHeight.native_lh2_at_low_trailing_exponent hR aa A N (by simp [logend])
  · have le : (ω:O)^logend ξ ≤ ξ := (opow_logend zero).trans_le (tEnd_le zero)
    have cap := DotWilkenHeight.powerCap_first_cycles hR aa A L (le.trans_lt N)
    exact DotWilkenHeight.native_lh2_from_powerCap_at_exponent hR aa A N
      (pos_iff_ne_zero.2 zero) rfl cap

theorem native_repaired_nu_eq_through_repeating_cycles {R : Rows}
    (hR : presents (· ≤ 2) false R) {a : O} (aa : a < DotAnswerCoreWall.A)
    (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1) (K : kappaVal R a=a) :
    ∀ b ≤ a^ω, b ≤ muVal R a → b ≤ muBase 1 a →
      nuVal R a b=fixedOps.nu [a] b := by
  have ai := eps_first_sector_bho_inf H
  obtain ⟨a1,ad⟩ := admissible_epsilon A
  let S := singletonScope a A ai
  have SM := singleton_scope_mu A ai
  have Ev : eval [a]=a :=
    (DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval (epsP₁₉ A) ai).symm.trans
      (first_sector_epsilon_grid_identity A H)
  intro b
  induction b using Ordinal.lt_wf.induction with
  | h b IH =>
    intro C N M
    by_cases zero : b=0
    · subst b
      rw [nuVal_zero hR a1 aa ad,K,fixed_singleton_fullNu A ai M,fullNu_zero]
      exact Ev.symm
    by_cases sb : ∃ g : O, b=g+1
    · obtain ⟨g,rfl⟩ := sb
      have gx := (lt_add_one g).trans_le C
      have gn := (lt_add_one g).trans_le N
      have gm := (lt_add_one g).trans_le M
      have L := cycle_logend A gx
      rw [nuVal_succ_eq_lh2_add_kappa hR a1 aa ad gn,
        native_lh2_at_cycle_exponent hR aa A gn L,
        K,fixed_nu_cycle_successor A H M L,IH g (lt_add_one _) gx.le gn.le gm.le]
    · have lim : IsSuccLimit b := by
        rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
        refine ⟨zero,fun x X => (Order.succ_le_of_lt X).lt_of_ne ?_⟩
        intro E
        exact sb ⟨x,by simpa [Order.succ_eq_add_one] using E.symm⟩
      by_cases P : IsAddPrincipal b
      · have b1 := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit lim)
        have bm := C
        have repaired := repaired_nu_principal_at_or_below_first_multiplication_cone A H P b1 M bm S SM
        obtain ⟨η,F⟩ := principal_eq_opow P.1 P.2
        have η0 : 0 < η := (opow_lt_opow_iff_right one_lt_omega0).1 (by rwa [opow_zero,F])
        have ωE : a^ω=(ω:O)^(a*ω) := by rw [opow_mul,A]
        have ηC := (opow_le_opow_iff_right one_lt_omega0).1 (F.trans_le (C.trans_eq ωE))
        have E := DotWilkenBridgeHighStarts.nuVal_power_exact_through_first_cycles hR aa A ηC η0
          (F.symm ▸ N)
        rw [F,K] at E
        exact E.trans repaired.symm
      · let g := (lastSplit b).1
        let d := (lastSplit b).2
        have W : IsLastSplit g d b := lastSplit_spec zero
        have gx : g < b := W.lt
        have g0 : g≠0 := by
          intro z
          have eq := W.1
          rw [z,zero_add] at eq
          exact P (eq.symm ▸ ⟨W.2.1,W.2.2.1⟩)
        have d1 : 1 < d := by
          refine (Order.one_le_iff_ne_zero.2 W.2.2.1).lt_of_ne ?_
          intro eq
          have E := W.1
          rw [←eq] at E
          exact (not_isSuccLimit_add_one g) (E ▸ lim)
        have dx : d < b := by
          have le : d ≤ b := W.1.symm ▸ le_add_self
          refine le.lt_of_ne ?_
          intro E
          exact P (E ▸ ⟨W.2.1,W.2.2.1⟩)
        have lc := cycle_logend A (gx.trans_le C)
        have gn := gx.trans_le N
        have dm := dx.le.trans M
        have z : (g+1)+d=b := by
          rw [add_assoc,W.2.1.add_eq_right d1,←W.1]
        have E := nuVal_add_succ hR a1 aa ad gn (dx.le.trans N)
        rw [z,native_lh2_at_cycle_exponent hR aa A gn lc,K] at E
        rw [E,fixed_nu_cycle_limit_split A H M W lim g0 d1 lc,
          IH g gx (gx.le.trans C) gn.le (gx.le.trans M),IH d dx (dx.le.trans C) (dx.le.trans N) dm]

theorem native_repaired_nu_eq_below_ternary_limit_all_common {R : Rows}
    (hR : presents (· ≤ 2) false R) {a : O}
    (A : IsEps a) (H : a ≤ RnTernaryVeblen.phiOmega00) :
    ∀ b, b ≤ muVal R a → b ≤ muBase 1 a →
      nuVal R a b=fixedOps.nu [a] b := by
  have bH := H.trans DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le
  have k := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
    (H.trans RnTernaryVeblen.phiOmega00_le_valueIndex_chain2) A
  intro b N M
  exact native_repaired_nu_eq_through_repeating_cycles hR
    (H.trans_lt RnTernaryVeblen.phiOmega00_lt_canonicalAnswer) A bH k b
    (M.trans (mu_first_cone_through_ternary_limit A H)) N M

/-- Actual native row-two edges from every agreed nonterminal start:
the repaired value is not merely an ordinal-coordinate calculation. -/
theorem native_row_two_from_repaired_cycle_start {R : Rows}
    (hR : presents (· ≤ 2) false R) {a ξ y : O}
    (A : IsEps a) (H : a ≤ RnTernaryVeblen.phiOmega00)
    (N : ξ < muVal R a) (M : ξ < muBase 1 a) :
    R 2 (fixedOps.nu [a] ξ) y ↔
      (fixedOps.nu [a] ξ ≤ y ∧ y ≤ fixedOps.nu [a] ξ+a*logend ξ) ∧ a∣y := by
  have aA := H.trans_lt RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
  obtain ⟨a1,ad⟩ := admissible_epsilon A
  have k := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
    (H.trans RnTernaryVeblen.phiOmega00_le_valueIndex_chain2) A
  have X := M.trans_le (mu_first_cone_through_ternary_limit A H)
  have pq := native_repaired_nu_eq_below_ternary_limit_all_common hR A H ξ N.le M.le
  have wall := native_lh2_at_cycle_exponent hR aA A N (cycle_logend A X)
  have Q := rowTwo_nuVal_iff_mem_blockJ_dvd (δ:=y) hR a1 aA ad N.le
  rw [blockJ,wall,k,pq] at Q
  exact Q

#print axioms native_repaired_nu_eq_through_repeating_cycles
#print axioms native_repaired_nu_eq_below_ternary_limit_all_common
#print axioms native_row_two_from_repaired_cycle_start
end
end LogicUnity.CrossRepo.DotWilkenBridgeRepairedFirstCycles
