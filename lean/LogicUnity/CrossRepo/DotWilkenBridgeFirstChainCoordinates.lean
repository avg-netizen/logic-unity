import LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCover

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstChainCoordinates
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenHeight NativeMuFirstLevel
open NativeMuFirstLevel (mul_absorb)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open RnCarlsonWilkenTracking (not_rowTwo_of_min1)
open RnChainVeblenCube (chainValue)
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeFullCommonNu
open DotWilkenBridgeNativeCover
noncomputable section

theorem first_native_host_no_proper_row_two {R : Rows}
    (hR : presents (·≤2) false R) {y : O} (L : nativeChainIndex 1<y) :
    ¬R 2 (nativeChainIndex 1) y := by
  have K := kappa_nativeChainIndex_one_fixed hR
  have P := (kappaVal_spec hR (nativeChainIndex_lt_A 1)).1
  rw [K] at P
  exact not_rowTwo_of_min1 hR (by decide) le_rfl P L

theorem first_native_chain_literal_coordinates {R : Rows} (hR : presents (·≤2) false R) :
    let a := nativeChainIndex 1
    let c := nextEps a
    let e := c*(ω+1)
    R 1 a c ∧ ¬R 2 a c ∧ c<c*ω ∧ c*ω<e ∧
      R 2 c (c*ω) ∧ R 2 (c*ω) e ∧ chainValue 3=e := by
  let a := nativeChainIndex 1
  let c := nextEps a
  let e := c*(ω+1)
  have aA := nativeChainIndex_lt_A 1
  have ⟨_,E,M⟩ := (nativeChainIndex_one_isLeast_mu hR).1
  have K := kappa_nativeChainIndex_one_fixed hR
  have T := nativeChainIndex_one_data hR
  have μ : muVal R a=c := T.2.1
  have V := T.2.2.2.1
  change nuVal R a (muVal R a)=c at V
  rw [μ] at V
  have ca := lt_nextEps a
  have ce := nextEps_isEps a
  have cp := (admissible_epsilon ce).1.pos
  have ap := (admissible_epsilon E).1.pos
  have l : c<c*ω := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 cp
  have W : lhVal a=e := by
    have W' : lhVal a=c+e := T.2.2.2.2
    rw [W']
    change c+c*(ω+1)=c*(ω+1)
    rw [mul_add_one,←add_assoc]
    have P : IsPrincipal (·+·) (c*ω) :=
      (Wilken2021.eval_mul_principal (Wilken2021.epsP₁₉ ce) ⟨isPrincipal_add_omega0,omega0_ne_zero⟩).1
    rw [P.add_eq_right l]
  have re : c*ω<e := by rw [show e=c*ω+c from mul_add_one _ _]; exact lt_add_of_pos_right _ cp
  have absorb : a*c=c := mul_absorb E ce ca
  have CV (t : O) (T1 : 1<t) (Tl : (1:O)+t=t) :
      liftChart R a (nuVal R a c) (c*t)=c*t := by
    have Z : a*(c*t)+0=c*t := by rw [add_zero,←mul_assoc,absorb]
    calc
      _ = liftChart R a (nuVal R a c) (a*(c*t)+0) :=
        congrArg (liftChart R a (nuVal R a c)) Z.symm
      _ = _ := by
        rw [lift_mul_add ap,kappaVal_zero hR,add_zero,K,V,←mul_assoc,absorb]
        calc c+c*t = c*(1+t) := by rw [mul_add,mul_one]
          _ = c*t := congrArg (c*·) Tl
  have cl := CV ω one_lt_omega0 one_add_omega0
  have er : liftChart R a (nuVal R a c) e=e :=
    CV (ω+1) (one_lt_omega0.trans (lt_add_one _)) (by rw [←add_assoc,one_add_omega0])
  have b : liftChart R a (nuVal R a c) e ∈ blockJBar R a c := by
    rw [er,blockJBar,if_neg (by rw [μ]; exact lt_irrefl _),V,W]
    exact ⟨l.le.trans re.le,le_rfl⟩
  have eB : liftChart R a (nuVal R a c) e<coreBound := by
    rw [er,←W]
    exact lhVal_lt_coreBound aA
  have r := (chart_order_reduction_bar hR aA E μ.ge (mul_pos cp omega0_pos) b eB).2.1
    ((firstRelativePair_eps E).pair)
  rw [cl,er] at r
  have first := (native_terminal_nextEps_row_two_exact hR aA E K μ).2
    ⟨l.le,re.le,⟨c*ω,by rw [←mul_assoc,absorb]⟩⟩
  exact ⟨(native_nextEps_admitted_iff_row_one hR aA E K).1 M,
    first_native_host_no_proper_row_two hR ca,l,re,first,r,chainValue_three hR⟩

#print axioms first_native_host_no_proper_row_two
#print axioms first_native_chain_literal_coordinates
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstChainCoordinates
