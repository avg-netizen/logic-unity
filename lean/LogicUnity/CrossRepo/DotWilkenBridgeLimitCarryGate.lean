import LogicUnity.CrossRepo.DotWilkenBridgeMarkedNativeCut
import LogicUnity.CrossRepo.DotWilkenHeightCycleLimitNative
import LogicUnity.CrossRepo.DotWilkenHeightCycleChainBarrier

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitCarryGate
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open DotWilkenBridgeMarkedNativeCut

/-- Sharp gate for reaching the first cycle-limit grid. No native ν
block reaches it below this μ threshold; at or above it the exact
power block has room for that grid and the very next grid. -/
theorem first_cycle_limit_grid_gate {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) :
    (ω:O)^(a*ω)≤muVal R a ↔
      ∃ ξ≤muVal R a, R 2 (nuVal R a ξ) (cutGrid R a ξ (a*ω+1)) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<kappaVal R a := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  let q := a*ω
  let ξ : O := ω^q
  let k := kappaVal R a
  let v := nuVal R a ξ
  constructor
  · intro h
    have hμ : ξ≤muVal R a := h
    have H := nuVal_mem_nuSet hR a1 aA ai hμ
    have bar : cutGrid R a ξ (q+1)∈blockJBar R a ξ := by
      rcases hμ.lt_or_eq with nt|t
      · have C := powerCap_cycle_limit_exact hR aA ep nt
        have I : powerWidthIdx R a q=q+2 := mul_left_cancel₀ ap.ne' C
        have Y := nuWidth_endpoint hR aA ep nt
        rw [←powerWidthIdx_mul hR aA ep nt,I] at Y
        rw [blockJBar,if_pos nt,cutGrid]
        exact ⟨le_self_add,((add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono
          (by simpa only [add_assoc,one_add_one_eq_two] using lt_add_one (q+1)))).trans_eq Y⟩
      · have P := (terminalCap_cycle_limit_exact_bounds hR aA ep t).1
        have G : a*(q+1)≤terminalCap R a q := le_self_add.trans P
        have Z : liftChart R a v (a*(q+1))≤lhVal a := by
          apply (chart_adjunction hR aA ep H.1.2).2
          rwa [show lowerChart R a v (lhVal a)=terminalCap R a q by
            rfl]
        have V : liftChart R a v (a*(q+1))=cutGrid R a ξ (q+1) := by
          rw [←add_zero (a*(q+1)),lift_mul_add ap,kappaVal_zero hR,add_zero,cutGrid]
        rw [blockJBar,if_neg t.not_lt]
        exact ⟨le_self_add,V ▸ Z⟩
    exact ⟨ξ,hμ,(rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hμ).2
      ⟨bar,dvd_add H.2.1 (dvd_mul_right _ _)⟩⟩
  · rintro ⟨ζ,ζμ,E⟩
    by_contra! low
    have J := ((isLhK_two_lh2_of_mem_compI hR aA
      (nuVal_mem_nuSet hR a1 aA ai ζμ).1).2 _ E)
    exact (lt_add_one q).not_ge
      (native_last_grid_below_first_cycle_limit hR aA ep low ζμ J).le

set_option pp.fullNames true in
#print axioms first_cycle_limit_grid_gate
/-- The gate may equally be tested by its signed, explicitly marked
native triple. Neither a raw order coincidence nor a row-two edge
between the two moving grid points is substituted for the carry. -/
theorem first_cycle_limit_carry_gate {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) :
    (ω:O)^(a*ω)≤muVal R a ↔
      ∃ ξ≤muVal R a,
        R 2 (nuVal R a ξ) (cutGrid R a ξ (a*ω)) ∧
        R 2 (nuVal R a ξ) (cutGrid R a ξ (a*ω+1)) ∧
        R 1 (cutGrid R a ξ (a*ω)) (cutGrid R a ξ (a*ω+1)) ∧
        ¬ R 2 (cutGrid R a ξ (a*ω)) (cutGrid R a ξ (a*ω+1)) := by
  let q := a*ω
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have qp : 0<q := mul_pos ap omega0_pos
  constructor
  · intro G
    obtain ⟨ξ,hξ,hy⟩ := (first_cycle_limit_grid_gate hR aA ep).1 G
    let v := nuVal R a ξ
    let x := cutGrid R a ξ q
    let y := cutGrid R a ξ (q+1)
    have E := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hξ).1 hy
    have lx : v≤x := le_self_add
    have xy : x<y := (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono (lt_add_one q))
    have hx : R 2 v x := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hξ).2
      ⟨DotWilkenBridgeNativeCellFold.bar_bounds E.1 lx xy.le,
        dvd_add (nuVal_mem_nuSet hR a1 aA ai hξ).2.1 (dvd_mul_right _ _)⟩
    obtain ⟨_,L,_⟩ := relative_first_cycle_limit_exact_lh ep
    simp only [relative_first_cycle_limit_ordinal ep] at L
    have B : DotAnswerCoreWall.rel1 a (a*q) (a*(q+1)) := by
      rw [mul_add_one]
      exact DotAnswerCoreWall.rel1_between le_self_add le_self_add L.1
    have T := native_grid_to_residual hR aA ep hξ (i:=q) (j:=q+1) (s:=0) qp kp
      (by simpa only [cutGrid,add_zero] using E.1)
    refine ⟨ξ,hξ,hx,hy,?_,?_⟩
    · have U := T.1.2 (by simpa only [RnCarlsonIncompressible.kIndex_zero,add_zero] using B)
      simpa only [cutGrid,add_zero] using U
    · intro U
      have N := (T.2.1 (by simpa only [cutGrid,add_zero] using U)).2
      exact no_proper_rel2_into_succ_multiple ap
        ((Ordinal.isNormal_mul_right ap).strictMono (lt_add_one q)) N
  · rintro ⟨ξ,hξ,_,hy,_,_⟩
    exact (first_cycle_limit_grid_gate hR aA ep).2 ⟨ξ,hξ,hy⟩

set_option pp.fullNames true in
#print axioms first_cycle_limit_carry_gate
end LogicUnity.CrossRepo.DotWilkenBridgeLimitCarryGate
