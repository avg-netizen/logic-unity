import LogicUnity.CrossRepo.DotWilkenBridgePureLimitTail

namespace LogicUnity.CrossRepo.DotWilkenBridgePureTailReflection
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence
open DotWilkenHeight DotWilkenBridgePureLimitTail
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open HeightStopsTerminalCaps (nextEps)

/-- A strict overshoot at a host reflects a whole pure four-point
tail to below its component root. The reduction preserves both
actual native rows, and does not assume a grid at the new source. -/
theorem strict_overshoot_reflects_pure_tail {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) (nt : (ω:O)^(a*ω)<muVal R a) :
    ∃ x y z u : O, x<y ∧ y<z ∧ z<u ∧ u<kappaVal R a ∧ R 2 x y ∧ R 2 x z ∧ R 1 y u := by
  -- Construct the tail specifically in the nonterminal power block.
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (DotAnswerCoreWall.native_kappa_gt_one hR aA ep)
  let q := a*ω
  let ξ : O := ω^q
  let v := nuVal R a ξ
  let k := kappaVal R a
  let r := kappaVal R 1
  let y := v+k*q
  let z := v+k*(q+1)
  let u := z+r
  have oa := a1.trans aA
  have rk : r<k := kappaVal_strictMono hR a1 aA
  have rp : 0<r := (le_kappaVal hR oa).trans_lt' zero_lt_one
  have qp := mul_pos ap omega0_pos
  have vy : v<y := lt_add_of_pos_right _ (mul_pos kp qp)
  have yz : y<z := (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono (lt_add_one _))
  have zu : z<u := lt_add_of_pos_right _ rp
  have H := nuVal_mem_nuSet hR a1 aA ai nt.le
  have C := powerCap_cycle_limit_exact hR aA ep nt
  have I : powerWidthIdx R a q=q+2 := mul_left_cancel₀ ap.ne' C
  have Y := nuWidth_endpoint hR aA ep nt
  rw [←powerWidthIdx_mul hR aA ep nt,I] at Y
  rw [show q+2=(q+1)+1 by rw [add_assoc,one_add_one_eq_two],mul_add_one,←add_assoc] at Y
  have un : u<nuVal R a (ξ+1) := ((add_lt_add_iff_left _).2 rk).trans_eq Y
  have ub : u∈blockJBar R a ξ := by
    rw [blockJBar,if_pos nt]
    exact ⟨(vy.trans (yz.trans zu)).le,un⟩
  have rvy : R 2 v y := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai nt.le).2
    ⟨bar_bounds ub vy.le (yz.trans zu).le,dvd_add H.2.1 (dvd_mul_right _ _)⟩
  have rvz : R 2 v z := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai nt.le).2
    ⟨bar_bounds ub (vy.trans yz).le zu.le,dvd_add H.2.1 (dvd_mul_right _ _)⟩
  obtain ⟨_,LR,_⟩ := relative_first_cycle_limit_exact_lh ep
  simp only [relative_first_cycle_limit_ordinal ep] at LR
  have ryu : R 1 y u := (native_grid_to_residual hR aA ep nt.le qp rk ub).1.2
    (by rw [kIndex_kappaVal hR oa,mul_add_one]; exact LR.1)
  have uL := un.trans_le (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt nt)).1.2
  let Z : Finset O := {v,y,z,u}
  have allL (w : O) (hw : w∈Z) : w<lhVal a := by
    rcases (by simpa [Z] using hw : w=v ∨ w=y ∨ w=z ∨ w=u) with rfl|rfl|rfl|rfl
    · exact vy.trans (yz.trans (zu.trans uL))
    · exact yz.trans (zu.trans uL)
    · exact zu.trans uL
    · exact uL
  obtain ⟨f,F,fb,_⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 allL
  have vZ : v∈Z := by simp [Z]
  have yZ : y∈Z := by simp [Z]
  have zZ : z∈Z := by simp [Z]
  have uZ : u∈Z := by simp [Z]
  exact ⟨f v,f y,f z,f u,F.1 _ vZ _ yZ vy,F.1 _ yZ _ zZ yz,F.1 _ zZ _ uZ zu,
    fb _ uZ,F.2.2 _ vZ _ yZ rvy,F.2.2 _ vZ _ zZ rvz,F.2.1 _ yZ _ uZ ryu⟩

/-- The pure pattern has a realization strictly below the first
native three-chain host. Thus comparison of the least pure
witness is not blocked by the height of the first 3-chain. -/
theorem pure_tail_strictly_below_first_native_three_chain_host {R : Rows}
    (hR : presents (·≤2) false R) :
    ∃ x y z u : O, x<y ∧ y<z ∧ z<u ∧ u<nativeChainIndex 1 ∧
      R 2 x y ∧ R 2 x z ∧ R 1 y u := by
  let a := nativeChainIndex 1
  have aA : a<A := nativeChainIndex_lt_A 1
  obtain ⟨_,E,G⟩ := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1
  have L := NativeMuFirstLevel.nextEps_spec a
  have ep : (ω:O)^nextEps a=nextEps a := L.2.1
  have w : (ω:O)<nextEps a := ((opow_one (ω:O)).symm.trans_lt
      ((opow_lt_opow_iff_right one_lt_omega0).2 (Wilken2021.one_lt_of_eps ep))).trans_eq ep
  have nt : (ω:O)^(a*ω)<muVal R a :=
    (((opow_lt_opow_iff_right one_lt_omega0).2
      ((Wilken2021.epsMult₁₉ ep).1 L.1 w)).trans_eq ep).trans_le G
  have K := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
  simpa only [a,K] using strict_overshoot_reflects_pure_tail hR aA E nt

set_option pp.fullNames true in
#print axioms strict_overshoot_reflects_pure_tail
set_option pp.fullNames true in
#print axioms pure_tail_strictly_below_first_native_three_chain_host
end LogicUnity.CrossRepo.DotWilkenBridgePureTailReflection
