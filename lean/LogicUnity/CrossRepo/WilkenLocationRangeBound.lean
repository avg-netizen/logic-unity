import LogicUnity.CrossRepo.WilkenLocationTerminal

/-!
# The normalized bar cannot meet a later finite diagonal if its power is missing
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open RnCarlson2016Part1Sec2
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgePostDiagonalTransfinite DotWilkenBridgeMixedCapGeometry
open DotAnswerCoreWall (native_kappa_gt_one on_grid)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeUniformRestartFan DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeLimitWeakNormalize DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalFan DotWilkenBridgePostDiagonalRealize
open DotWilkenBridgeMixedCapExact
open RnKappaIndex (laws)
noncomputable section
set_option maxHeartbeats 5400000

theorem width_le_top {R : Rows} (hR : presents (·≤2) false R)
    {a u ξ : O} (AA : a<A) (E : IsEps a) {n : ℕ}
    (EU : diagonalExp a≤u) (T : u<edge a (n+1)) (HU : muVal R a=(ω:O)^u)
    (I : ξ<muVal R a) : nuWidth R a ξ≤kappaVal R a*u := by
  let e := diagonalExp a
  have Low : diagonalPower a≤muVal R a :=
    ((isNormal_opow one_lt_omega0).monotone EU).trans_eq HU.symm
  rcases lt_or_ge ξ (diagonalPower a) with F | F
  · exact (pre_diagonal_width_le hR AA E (omega0_le_of_opow_self E) le_rfl Low F).trans
      (mul_le_mul_right EU _)
  · have X0 : 0 < ξ := (opow_pos _ omega0_pos).trans_le F
    obtain ⟨ζ, f, G⟩ := exact_last_power X0
    have NE : (ω : O) ^ ζ ≤ ξ := by
      rw [G]
      conv_lhs => rw [← mul_one ((ω : O) ^ ζ)]
      exact mul_le_mul_right (one_le_iff_pos.2 (lt_add_one f).bot_lt) _
    have N := NE.trans_lt I
    have ZU := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (N.trans_eq HU)
    have W0 : nuWidth R a ξ = kappaVal R a * powerWidthIdx R a ζ := by
      have H : ξ = (ω : O) ^ ζ * f + (ω : O) ^ ζ := G.trans (mul_add_one _ _)
      rw [H, nuWidth_shift hR AA E (opow_pos _ omega0_pos) (H ▸ I), ← powerWidthIdx_mul hR AA E N]
    rw [W0]
    rcases lt_or_ge ζ e with Z | Z
    · have Z0 : (ω : O) ^ ζ < diagonalPower a := (isNormal_opow one_lt_omega0).strictMono Z
      have Z1 := pre_diagonal_width_le hR AA E (omega0_le_of_opow_self E) le_rfl Low Z0
      rw [← powerWidthIdx_mul hR AA E N] at Z1
      exact Z1.trans (mul_le_mul_right EU _)
    · rw [width_between hR AA E Z (ZU.trans T) N]
      exact mul_le_mul_right (add_one_le_of_lt ZU) _

theorem grid_at_top {R : Rows} (hR : presents (·≤2) false R)
    {a u ξ p j : O} (AA : a<A) (E : IsEps a) {n : ℕ}
    (EU : diagonalExp a≤u) (T : u<edge a (n+1)) (HU : muVal R a=(ω:O)^u)
    (Q : ξ≤muVal R a) (B : p∈blockJBar R a ξ) (Grid : p=nuVal R a ξ+kappaVal R a*j) :
    j<u ∨ ξ=muVal R a ∧ a*j≤terminalCap R a u := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  rcases Q.lt_or_eq with I|I
  · have Wd := width_le_top hR AA E EU T HU I
    unfold blockJBar at B
    rw [if_pos I,←nuWidth_endpoint hR AA E I,Grid] at B
    exact .inl ((mul_lt_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1
      ((add_lt_add_iff_left _).1 (B.2.trans_le ((add_le_add_iff_left _).2 Wd))))
  · have V : liftChart R a (nuVal R a ξ) (a*j)=p := by
      rw [←add_zero (a*j),lift_mul_add a1.pos,kappaVal_zero hR,add_zero,Grid]
    have Wall := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2
    have L := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (V.trans_le Wall)
    refine .inr ⟨I,?_⟩
    change a*j≤lowerChart R a (nuVal R a ((ω:O)^u)) (lhVal a)
    rw [←HU,←I]
    exact L

theorem before_edge {R : Rows} (hR : presents (·≤2) false R)
    {a ξ p j : O} (AA : a<A) (E : IsEps a) {n : ℕ}
    (Cut : phaseIndex a 0≤muVal R a) (Small : muVal R a<(ω:O)^edge a (n+1))
    (Q : ξ≤muVal R a) (B : p∈blockJBar R a ξ) (Grid : p=nuVal R a ξ+kappaVal R a*j) :
    j<edge a (n+1) := by
  rcases lt_or_ge (muVal R a) (diagonalPower a) with Z|Z
  · have J := grid_coeff_bound_up_to_diagonal hR AA E (omega0_le_of_opow_self E) le_rfl
      Cut Z Q B Grid
    exact J.trans_le ((edge_one _).symm.trans_le ((edge_strict E).monotone (by omega)))
  obtain ⟨u,_,HU⟩ := muVal_exists_opow hR AA E
  have EU : diagonalExp a≤u := (isNormal_opow one_lt_omega0).strictMono.le_iff_le.1 (Z.trans_eq HU)
  have T := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (HU.symm.trans_lt Small)
  rcases grid_at_top hR AA E EU T HU Q B Grid with L|⟨_,H⟩
  · exact L.trans T
  exact (mul_lt_mul_iff_right₀ (one_lt_of_eps E).pos).1
    (H.trans_lt (terminal_before hR AA E EU T HU))

#print axioms width_le_top
#print axioms grid_at_top
#print axioms before_edge
end
end LogicUnity.CrossRepo.WilkenLocation
