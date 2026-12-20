import LogicUnity.CrossRepo.DotWilkenThirdDiagonalClimb
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalGrid
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open DotAnswerCoreWall (on_grid native_kappa_gt_one)
open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonTowerEnvelope DotWilkenBridgeBarAssembly
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeLimitStrictNative
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgePostDiagonalTransfinite
noncomputable section
set_option maxHeartbeats 12000000


theorem bandExp_mem {a u δ : O} (E : IsEps a) {n : ℕ} (D : δ<a)
    (L : edge a (n+1)≤u) (U : u≤bandExp n a δ) :
    ∃ s<a,u=edge a (n+1)+s := by
  obtain ⟨s,S⟩ := exists_add_of_le L
  exact ⟨s,((add_le_add_iff_left _).1 (S.symm.trans_le U)).trans_lt (modeExp_lt E D),S⟩

theorem band_grid_read {R : Rows} (hR : presents (·≤2) false R)
    {a δ ξ p j : O} (AA : a<A) (E : IsEps a) {n : ℕ} (D : δ<a)
    (Low : (ω:O)^edge a (n+1)≤muVal R a) (Small : muVal R a≤bandMode n a δ)
    (Q : ξ≤muVal R a) (B : p∈blockJBar R a ξ)
    (Grid : p=nuVal R a ξ+kappaVal R a*j) :
    j≤bandExp n a δ ∧ (j=bandExp n a δ→ ξ=muVal R a ∧ muVal R a=bandMode n a δ) := by
  obtain ⟨u,_,HU⟩ := muVal_exists_opow hR AA E
  have F := (isNormal_opow one_lt_omega0).strictMono
  have L : edge a (n+1)≤u := F.le_iff_le.1 (Low.trans_eq HU)
  have U : u≤bandExp n a δ := F.le_iff_le.1 (HU.symm.trans_le Small)
  have X : u<edge a (n+1+1) := U.trans_lt
    (by rw [edge_succ]; exact (add_lt_add_iff_left _).2 (modeExp_lt E D))
  have EU : diagonalExp a≤u := (edge_one a).symm.trans_le
    (((edge_strict E).monotone (Nat.succ_le_succ (Nat.zero_le n))).trans L)
  rcases grid_at_top hR AA E EU X HU Q B Grid with J|⟨I,J⟩
  · have T := J.trans_le U
    exact ⟨T.le,fun Eq=>(T.ne Eq).elim⟩
  obtain ⟨s,SA,S⟩ := bandExp_mem E D L U
  have SP : 0<s := by
    rcases eq_zero_or_pos s with rfl|P
    · rw [add_zero] at S
      have Eq : (ω:O)^edge a (n+1)=muVal R a := (congrArg ((ω:O)^·) S).symm.trans HU.symm
      exact (terminal_limit_no_successor_grid hR AA E (edge_limit E n) Eq ⟨_,(edge_carry E n).2.1⟩).elim
    · exact P
  have H := (terminal_interior hR AA E n SP SA (HU.trans (congrArg ((ω:O)^·) S))).2
  rw [←S] at H
  have J' := lt_add_one_iff.1 ((mul_lt_mul_iff_right₀ (one_lt_of_eps E).pos).1 (J.trans_lt H))
  exact ⟨J'.trans U,fun Eq=>⟨I,HU.trans (congrArg ((ω:O)^·) (U.antisymm (Eq.symm.trans_le J')))⟩⟩

theorem band_terminal_grid {R : Rows} (hR : presents (·≤2) false R)
    {a δ ξ p : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) {n : ℕ} (D : δ<a)
    (M : muVal R a=bandMode n a δ) (Q : ξ≤muVal R a)
    (LOW : nuVal R a ξ+bandGrid n a δ≤p) (P : R 2 (nuVal R a ξ) p) :
    ξ=bandMode n a δ ∧ p=bandCrest n R a δ := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 P
  obtain ⟨j,J⟩ := on_grid (native_kappa_gt_one hR AA E).pos
    (nuVal_mem_nuSet hR a1 AA ai Q).2.1 PP.2 (in_bar_lower PP.1)
  have L : (ω:O)^edge a (n+1)≤muVal R a :=
    ((isNormal_opow one_lt_omega0).monotone le_self_add).trans_eq M.symm
  obtain ⟨V,W⟩ := band_grid_read hR AA E D L M.le Q PP.1 J
  have JL : bandExp n a δ≤j := (mul_le_mul_iff_right₀ a1.pos).1
    ((add_le_add_iff_left _).1 (LOW.trans_eq (J.trans (by rw [K]))))
  have JE := V.antisymm JL
  have I := (W JE).1.trans M
  exact ⟨I,by rw [J,I,JE,K,bandCrest,bandGrid]⟩

theorem band_raw_tail {a δ : O} (E : IsEps a) (P : 0<δ) (D : δ<a) (n : ℕ) :
    ReachWall (rel1 a) (a*(edge a (n+1)+δ)) (a*(edge a (n+1)+δ)+logend δ) := by
  rw [edge_tail,←cutGrid]
  exact tail_reach E (base_mul_lt E (n+1)) (edge_bound E (n+1)) P D

#print axioms band_grid_read
#print axioms band_terminal_grid
#print axioms band_raw_tail
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalGrid
