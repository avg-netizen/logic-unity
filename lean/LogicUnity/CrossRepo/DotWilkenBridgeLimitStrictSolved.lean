import LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictCopy
import LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictSolved
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeLimitStrictNative DotWilkenBridgeLimitStrictCopy
open DotWilkenBridgeLimitStrictArithmetic DotWilkenBridgeLimitStrictWall
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeNativeRestartGrid
open AnswerCoreFirstChainThreshold
open Wilken2021W82CountableBlockKappaDepth Wilken2021W98RecursiveEmptyScopeKappa Wilken2021W177CriticalKappaEvaluation
noncomputable section
set_option maxHeartbeats 2500000

theorem limit_strict_native_wall_exact {R : Rows} (hR : presents (·≤2) false R) :
    let a := limitStrict
    lhVal a=a^ω*ω+a*(a*ω+2)+1 := by
  let a := limitStrict
  let q := (ω:O)^(a*ω+1)
  let d := nuVal R a q+a*(a*ω+2)
  have E := limit_strict_eps
  have BH := limitStrict_le_first_three_chain hR
  have aA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨Mu,Lo,Up⟩ := first_limit_strict_native_mu_and_wall_bracket hR
  have DC : d+1<Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (Lo.trans_lt (lhVal_lt_coreBound aA))
  obtain ⟨a1,ai⟩ := DotAnswerCoreWall.admissible_epsilon E
  have AV : a≤d+1 := K.symm.trans_le ((nuVal_mem_nuSet hR a1 aA ai Mu.ge).1.1.trans
    (le_self_add.trans (lt_add_one d).le))
  have S (z : O) (Z : z<a) : ∃ b,z<b ∧ b<a ∧ IsEps b ∧ kappaVal R b=b ∧
      (ω:O)^(b*ω+1)=muVal R b ∧ nuVal R b ((ω:O)^(b*ω+1))+b*(b*ω+2)≤lhVal b := by
    change z<limitStrict at Z
    rw [finiteStrict_cofinal_in_limit] at Z
    obtain ⟨n,N⟩ := Ordinal.lt_iSup_iff.1 Z
    let b := finiteStrict n
    obtain ⟨D⟩ := native_finite_strict_data hR n
    have BE := finiteStrict_eps n
    have KB := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR D.below.le BE
    have NL := native_first_restart_grid_start hR (D.below.trans (nativeChainIndex_lt_A 1)) BE D.mu.ge
    refine ⟨b,N,(isNormal_deriv _).strictMono (natCast_lt_omega0 n),BE,KB,D.mu.symm,?_⟩
    rw [NL,KB,opow_add_one,opow_mul,BE,←mul_assoc,
      ←show b^((1:O)+ω)=b*b^ω by rw [opow_add,opow_one],one_add_omega0]
    exact D.wall.ge
  have Reach := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR aA E K AV DC
    (fun F FB=>by
      obtain ⟨b,B,f,C,Top⟩ := strict_cap_component_diagram_copy hR aA E K Mu.symm S F
        (fun y J=>⟨(FB y J).1,Order.lt_add_one_iff.1 (FB y J).2⟩) Lo
      exact ⟨f,C.toCovering,fun y J=>(Top y J).2.trans_lt
        ((lhVal_lt_kappaVal_of_lt hR B aA).trans_eq K)⟩)
  have R' : R 1 (kappaVal R a) (d+1) := by rw [K]; exact Reach
  have W : lhVal a=d+1 := Up.antisymm ((kappaVal_spec hR aA).2.1.2 R')
  have N := native_first_restart_grid_start hR aA E Mu.ge
  change lhVal a=(nuVal R a q+a*(a*ω+2))+1 at W
  rw [N,K,opow_add_one,opow_mul,E,←mul_assoc,
    ←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0] at W
  exact W

theorem limit_strict_unconditional_full_agreement {R : Rows} (hR : presents (·≤2) false R) :
    let a := limitStrict
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧
      lhVal a=(trackingPair [] a).total := by
  obtain ⟨K,M,N,_⟩ := first_limit_strict_comparison hR
  exact ⟨K,M,N,(limit_strict_native_wall_exact hR).trans limit_strict_repaired_wall_exact.symm⟩

#print axioms limit_strict_native_wall_exact
#print axioms limit_strict_unconditional_full_agreement
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictSolved
