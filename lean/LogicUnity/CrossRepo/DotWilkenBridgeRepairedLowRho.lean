import LogicUnity.CrossRepo.DotWilkenBridgeLowKappaLinear
import LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge

namespace LogicUnity.CrossRepo.DotWilkenBridgeRepairedLowRho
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

theorem fixed_singleton_fullNu {a g : O} (A : IsEps a) (ai : a < infOp 1)
    (B : g ≤ muBase 1 a) : fixedOps.nu [a] g =
    fullNu [a] a (fun y => (trackingPair [a] y).1) (fun y => (trackingPair [a] y).2) g := by
  let S := singletonScope a A ai
  change trackingNu [a] g=_
  let N : [a]≠[] ∧ Nonempty (Scope [a]) := ⟨by simp,⟨S⟩⟩
  rw [trackingNu,dif_pos N]
  dsimp only
  have E := singleton_scope_mu A ai
  rw [scope_unique N.1 (Classical.choice N.2) S,E,if_pos B]
  rfl

private theorem mu_lt_inf {a : O} (A : IsEps a) (ai : a < infOp 1) :
    muBase 1 a < oneInf (baseΩ a) :=
  (evalMuBounds (.inl rfl : IsE1 (1:O)) A (one_lt_of_eps A) ai).2

private theorem chi_of_low_exponent {a g : O} (A : IsEps a)
    (ai : a < infOp 1) (G : g < muBase 1 a) (L : logend g ≤ a) :
    (logend g < a → chiExt (baseΩ a) g=0) ∧
    (logend g=a → chiExt (baseΩ a) g=1) := by
  have gi := G.trans (mu_lt_inf A ai)
  rw [chiExt_of_ne gi.ne]
  by_cases N : g=0
  · subst g
    have z : logend (0:O)=0 := by simp [logend]
    rw [z]
    have p := (one_lt_of_eps A).pos
    exact ⟨fun _ => chi_of_lt (by simpa [baseΩ_zero] using p),fun E => (p.ne' E.symm).elim⟩
  · have E := opow_logend N
    change (ω:O)^logend g=tEnd g at E
    rw [chi_tEnd (baseLadder (.inr A)) N,←E]
    constructor
    · intro lt
      apply chi_of_lt
      rw [baseΩ_zero,←A]
      exact (opow_lt_opow_iff_right one_lt_omega0).2 lt
    · intro eq
      rw [eq,A,←baseΩ_zero a]
      exact chi_Omega0

private theorem fixed_offset_low_split {a g : O} (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (G : g < muBase 1 a) (L : logend g ≤ a) :
    (logend g < a → ∃ u < a, fixedOffset a g=a*logend g+u) ∧
    (logend g=a → fixedOffset a g=a*a+a) := by
  have ai := eps_first_sector_bho_inf H
  let S := singletonScope a A ai
  have M : S.stack.μ=muBase 1 a := singleton_scope_mu A ai
  have gi := G.trans (mu_lt_inf A ai)
  have eq : queried a g=a*logend g := by
    rw [queried,rhoExt_of_ne gi.ne]
    exact DotWilkenHeight.wilken_rho_at_low_exponent A L
  obtain ⟨C,_⟩ := nu_query_scope S.legal (M.symm ▸ G)
  change queried a g ≤ S.stack.cap at C
  rw [eq] at C
  constructor
  · intro lt
    obtain ⟨κ,depth⟩ := singleton_kappa_linear_low_grid A H (logend g) lt C
    refine ⟨_,depth,?_⟩
    simp only [fixedOffset,depthOffset,eq,κ]
  · intro E
    rw [E] at C
    have p := singleton_square_kappa_depth A H C
    simp only [fixedOffset,depthOffset,eq,E,p]

theorem fixed_nu_low_successor {a g : O} (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (G : g+1 ≤ muBase 1 a) (L : logend g ≤ a) :
    fixedOps.nu [a] (g+1)=fixedOps.nu [a] g+a*logend g+a := by
  have ai := eps_first_sector_bho_inf H
  have gt := (lt_add_one g).trans_le G
  have K := first_sector_epsilon_grid_identity A H
  have E : eval [a]=a :=
    (DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval (epsP₁₉ A) ai).symm.trans K
  have ⟨z,o⟩ := chi_of_low_exponent A ai gt L
  have ⟨dlt,deq⟩ := fixed_offset_low_split A H gt L
  rw [fixed_singleton_fullNu A ai G,fullNu_successor,←fixed_singleton_fullNu A ai gt.le]
  change fixedOps.nu [a] g+fixedOffset a g+(dualAt a g:O)*eval [a]=_
  rcases L.lt_or_eq with lt|eq
  · obtain ⟨u,U,Q⟩ := dlt lt
    rw [Q,E,show dualAt a g=1 by simp [dualAt,z lt],Nat.cast_one,one_mul,
      add_assoc,add_assoc,(principal_of_eps A).add_eq_right U]
    rw [add_assoc]
  · simp [deq eq,E,eq,dualAt,o eq,add_assoc]

theorem fixed_nu_low_limit_split {a g d b : O} (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (B : b ≤ muBase 1 a) (W : IsLastSplit g d b) (limit : IsSuccLimit b)
    (g0 : g≠0) (d1 : 1 < d) (L : logend g ≤ a) :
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
  obtain ⟨D1,D2⟩ := fixed_offset_low_split A H gx L
  rcases L.lt_or_eq with lt|eq
  · obtain ⟨u,ul,uu⟩ := D1 lt
    rw [uu,add_assoc,add_assoc,ep.add_eq_right (ul.trans dgt),add_assoc]
  · rw [D2 eq,eq,add_assoc,add_assoc,ep.add_eq_right dgt,add_assoc]

open OriginalProblems.Patterns
open RnKappaRecursion RnCarlsonRow2Recurrence
open DotAnswerCoreWall (admissible_epsilon)
open DotWilkenBridgeHighStarts (nuVal_power_exact_through_first_cycles)

private theorem low_logend {a x : O} (A : IsEps a) (X : x < a*ω) : logend x ≤ a := by
  by_cases N : x=0
  · subst x; simp [logend]
  have q := (opow_logend N).trans_le (tEnd_le N)
  have exp : a*ω=(ω:O)^(a+1) := by rw [opow_add_one,A]
  exact Order.lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 (q.trans_lt (exp ▸ X)))

private theorem aω_le_aωpow {a : O} (A : IsEps a) : a*ω ≤ a^ω := by
  have W := omega0_le_of_opow_self A
  have h : a*ω ≤ a*a := mul_le_mul_right W a
  have e : a*a=a^((2:ℕ):O) := by
    rw [show ((2:ℕ):O)=(1:O)+1 by norm_num,opow_add_one,opow_one]
  exact h.trans (e.trans_le (opow_le_opow_right (one_lt_of_eps A).pos (natCast_lt_omega0 2).le))

/-- Exact native and repaired ν on the entire common initial cycle,
including nonprincipal starts and the endpoint. This uses the native
low-trailing-exponent theorem, not a Wilken semantic identification. -/
theorem native_repaired_nu_eq_through_first_cycle {R : Rows}
    (hR : presents (· ≤ 2) false R) {a : O} (aa : a < DotAnswerCoreWall.A)
    (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1) (K : kappaVal R a=a) :
    ∀ b ≤ a*ω, b ≤ muVal R a → b ≤ muBase 1 a →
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
      have L := low_logend A gx
      rw [nuVal_succ_eq_lh2_add_kappa hR a1 aa ad gn,
        DotWilkenHeight.native_lh2_at_low_trailing_exponent hR aa A gn L,
        K,fixed_nu_low_successor A H M L,IH g (lt_add_one _) gx.le gn.le gm.le]
    · have lim : IsSuccLimit b := by
        rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
        refine ⟨zero,fun x X => (Order.succ_le_of_lt X).lt_of_ne ?_⟩
        intro E
        exact sb ⟨x,by simpa [Order.succ_eq_add_one] using E.symm⟩
      by_cases P : IsAddPrincipal b
      · have b1 := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit lim)
        have bm := C.trans (aω_le_aωpow A)
        have repaired := repaired_nu_principal_at_or_below_first_multiplication_cone A H P b1 M bm S SM
        obtain ⟨η,F⟩ := principal_eq_opow P.1 P.2
        have η0 : 0 < η := (opow_lt_opow_iff_right one_lt_omega0).1 (by rwa [opow_zero,F])
        have ωE : a*ω=(ω:O)^(a+1) := by rw [opow_add_one,A]
        have ηB := (opow_le_opow_iff_right one_lt_omega0).1 (F.trans_le (C.trans_eq ωE))
        have ηC : η ≤ a*ω := ηB.trans (by
          have e : a*2 ≤ a*ω := mul_le_mul_right (by simpa using (natCast_lt_omega0 2).le) _
          rw [Ordinal.mul_two] at e
          exact (add_le_add_right (one_lt_of_eps A).le _).trans e)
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
        have lc := low_logend A (gx.trans_le C)
        have gn := gx.trans_le N
        have dm := dx.le.trans M
        have z : (g+1)+d=b := by
          rw [add_assoc,W.2.1.add_eq_right d1,←W.1]
        have E := nuVal_add_succ hR a1 aa ad gn (dx.le.trans N)
        rw [z,DotWilkenHeight.native_lh2_at_low_trailing_exponent hR aa A gn lc,K] at E
        rw [E,fixed_nu_low_limit_split A H M W lim g0 d1 lc,
          IH g gx (gx.le.trans C) gn.le (gx.le.trans M),IH d dx (dx.le.trans C) (dx.le.trans N) dm]

theorem native_repaired_nu_eq_below_ternary_limit_first_cycle {R : Rows}
    (hR : presents (· ≤ 2) false R) {a : O}
    (A : IsEps a) (H : a ≤ RnTernaryVeblen.phiOmega00) :
    ∀ b ≤ a*ω, b ≤ muVal R a → b ≤ muBase 1 a →
      nuVal R a b=fixedOps.nu [a] b := by
  have bH := H.trans DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le
  have k := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
    (H.trans RnTernaryVeblen.phiOmega00_le_valueIndex_chain2) A
  exact native_repaired_nu_eq_through_first_cycle hR
    (H.trans_lt RnTernaryVeblen.phiOmega00_lt_canonicalAnswer) A bH k

/-- Actual native row-two edges from every agreed nonterminal start:
the repaired value is not merely an ordinal-coordinate calculation. -/
theorem native_row_two_from_repaired_low_start {R : Rows}
    (hR : presents (· ≤ 2) false R) {a ξ y : O}
    (A : IsEps a) (H : a ≤ RnTernaryVeblen.phiOmega00)
    (X : ξ < a*ω) (N : ξ < muVal R a) (M : ξ ≤ muBase 1 a) :
    R 2 (fixedOps.nu [a] ξ) y ↔
      (fixedOps.nu [a] ξ ≤ y ∧ y ≤ fixedOps.nu [a] ξ+a*logend ξ) ∧ a∣y := by
  have aA := H.trans_lt RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
  obtain ⟨a1,ad⟩ := admissible_epsilon A
  have k := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
    (H.trans RnTernaryVeblen.phiOmega00_le_valueIndex_chain2) A
  have pq := native_repaired_nu_eq_below_ternary_limit_first_cycle hR A H ξ X.le N.le M
  have wall := DotWilkenHeight.native_lh2_at_low_trailing_exponent hR aA A N (low_logend A X)
  have Q := rowTwo_nuVal_iff_mem_blockJ_dvd (δ:=y) hR a1 aA ad N.le
  rw [blockJ,wall,k,pq] at Q
  exact Q

#print axioms native_repaired_nu_eq_below_ternary_limit_first_cycle
#print axioms native_row_two_from_repaired_low_start
#print axioms native_repaired_nu_eq_through_first_cycle
#print axioms fixed_nu_low_successor
#print axioms fixed_nu_low_limit_split
end
end LogicUnity.CrossRepo.DotWilkenBridgeRepairedLowRho
