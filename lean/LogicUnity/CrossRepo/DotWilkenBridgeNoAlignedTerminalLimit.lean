import LogicUnity.CrossRepo.DotWilkenBridgePowerCapBaseChange

namespace LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RelativeKappaWallRecurrence
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
noncomputable section
set_option maxHeartbeats 1150000

/-- The terminal native limit power cannot have a successor-grid
relative wall. This extends the exclusion from aligned finite
powers to *every* nonzero limit exponent in the actual μ domain. -/
theorem terminal_limit_no_successor_grid {R : Rows} (hR : presents (·≤2) false R)
    {a e : O} (aA : a<A) (E : (ω:O)^a=a) (L : IsSuccLimit e)
    (H : (ω:O)^e=muVal R a) :
    ¬∃ j, relativeWallIndex a (a*e)=a*(j+1) := by
  rintro ⟨j,J⟩
  let v := nuVal R a ((ω:O)^e)
  let k := kappaVal R a
  let c := limitPowerCut R a e
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have K := power_limit_grid_cut_exact hR aA E L.bot_lt H.le
  obtain ⟨w,cw,W,Hard,_,lo,_⟩ :=
    terminal_power_component_cell_at hR aA E H K.1 K.2.2.1 K.2.2.2
  have ⟨_,_,C⟩ := limitPowerCut_roots_cofinal hR aA E L H.le
  have rt : relRoot a c=c := by
    apply le_antisymm (DotAnswerCoreWall.rel1_le (relRoot_reaches _ _))
    exact not_lt.mp (fun h=>C _ h (relRoot_reaches _ _))
  have W1 : w=a*(j+1) := by
    change RnKappaIndex.IsLh (rel1 a) (relRoot a c) w at W
    rw [rt,show c=relKappa a (a*e) from limit_cut_is_indexed_relative_root hR aA E L H.le] at W
    exact (relLh_eq_of_isLh W).symm.trans J
  rw [W1,←add_zero (a*(j+1)),lift_mul_add a1.pos,kappaVal_zero hR,add_zero] at lo
  have inB : v+k*(j+1)∈blockJBar R a ((ω:O)^e) := by
    unfold blockJBar
    rw [if_neg H.not_lt]
    exact ⟨le_self_add,lo⟩
  have P := (nuVal_mem_nuSet hR a1 aA ai H.le).2.1
  have row := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai H.le).2
    ⟨inB,dvd_add P (dvd_mul_right _ _)⟩
  refine power_wall_no_interior_successor_grid hR aA E H.le
    (fun z _ Z=>by rw [←W1]; exact Hard z (Z.trans_eq W1.symm)) ?_ row
  intro g gt
  have ge := (opow_lt_opow_iff_right one_lt_omega0).1 gt
  have capc := limitPowerCut_bounds hR aA E L ge H.le
  have capw : powerCap R a g<a*(j+1) := (capc.trans_le cw).trans_eq W1
  have G : powerWidthIdx R a g<j+1 := (mul_lt_mul_iff_right₀ a1.pos).1 capw
  rw [←powerWidthIdx_mul hR aA E (gt.trans_eq H)]
  exact (isNormal_mul_right (native_kappa_gt_one hR aA E).pos).strictMono G

#print axioms terminal_limit_no_successor_grid
end
end LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit
