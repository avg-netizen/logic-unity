import LogicUnity.CrossRepo.WilkenLocationAgreement
import LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalRoom
open WilkenLocation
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


def bandExp (n : ℕ) (a δ : O) : O := edge a (n+1)+modeExp δ
def bandMode (n : ℕ) (a δ : O) : O := (ω:O)^bandExp n a δ
def bandGrid (n : ℕ) (a δ : O) : O := a*bandExp n a δ
def BandHost (n : ℕ) (R : Rows) (δ a : O) : Prop :=
  δ<a ∧ a≤nativeChainIndex 1 ∧ IsEps a ∧ bandMode n a δ≤muVal R a

theorem modeExp_pos (δ : O) : 0<modeExp δ := by
  unfold modeExp
  split
  · exact (lt_add_one _).bot_lt
  · exact omega0_pos.trans_le (le_of_not_gt ‹¬δ<ω›)

theorem bandWidth {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (D : δ<a) (Q : bandMode n a δ<muVal R a) :
    nuWidth R a (bandMode n a δ)=kappaVal R a*(bandExp n a δ+1) := by
  change nuWidth R a ((ω:O)^bandExp n a δ)=_
  rw [←powerWidthIdx_mul hR AA E Q]
  apply congrArg (kappaVal R a*·)
  apply mul_left_cancel₀ (one_lt_of_eps E).pos.ne'
  exact tail_cap hR AA E n _ (modeExp_lt E D) Q

theorem bandBounds {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (D : δ<a) (Q : muVal R a=bandMode n a δ) :
    a*bandExp n a δ≤terminalCap R a (bandExp n a δ) ∧
      terminalCap R a (bandExp n a δ)<a*(bandExp n a δ+1) :=
  terminal_interior hR AA E n (modeExp_pos δ) (modeExp_lt E D) Q
def bandCrest (n : ℕ) (R : Rows) (a δ : O) : O := nuVal R a (bandMode n a δ)+bandGrid n a δ
def bandOffset (n : ℕ) (a δ r : O) : O := bandGrid n a δ+r
def bandRoom (n : ℕ) (R : Rows) (a δ r : O) : Prop := r<a ∧ bandCrest n R a δ+r≤lhVal a

theorem bandRoom_in_bar {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a δ r x : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (D : δ<a) (H : bandMode n a δ≤muVal R a) (W : bandRoom n R a δ r)
    (X : x≤bandOffset n a δ r) :
    nuVal R a (bandMode n a δ)+x∈blockJBar R a (bandMode n a δ) := by
  have S := (add_le_add_iff_left (nuVal R a (bandMode n a δ))).2 X
  unfold blockJBar
  rcases H.lt_or_eq with NT|T
  · rw [if_pos NT]
    have Q := nuWidth_endpoint hR aA E NT
    rw [bandWidth hR aA E D NT,K,mul_add_one] at Q
    exact ⟨le_self_add,S.trans_lt (((add_lt_add_iff_left _).2
      ((add_lt_add_iff_left _).2 W.1)).trans_eq Q)⟩
  · rw [if_neg T.not_lt]
    exact ⟨le_self_add,S.trans (by simpa only [bandCrest,bandOffset,add_assoc] using W.2)⟩

theorem bandRoom_zero {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a)
    (H : bandMode n a δ≤muVal R a) : bandRoom n R a δ 0 := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai H
  refine ⟨a1.pos,?_⟩
  rw [add_zero]
  rcases H.lt_or_eq with M|M
  · have L := nuWidth_endpoint hR AA E M
    rw [bandWidth hR AA E D M,K,mul_add_one,←add_assoc] at L
    exact (le_self_add.trans_eq L).trans ((nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt M)).1.2)
  · have L := (bandBounds hR AA E D M.symm).1
    have G := (chart_adjunction hR AA E V.1.2).2 L
    change liftChart R a (nuVal R a (bandMode n a δ)) (bandGrid n a δ)≤lhVal a at G
    rwa [bandGrid,←add_zero (a*bandExp n a δ),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero] at G

theorem bandWall_before_next_cell {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a)
    (H : muVal R a=bandMode n a δ) :
    lhVal a<bandCrest n R a δ+a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai H.ge
  have Cap := (bandBounds hR AA E D H).2
  have Q : liftChart R a (nuVal R a (bandMode n a δ)) (a*(bandExp n a δ+1))=bandCrest n R a δ+a := by
    rw [←add_zero (a*(bandExp n a δ+1)),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero,
      mul_add_one,bandCrest,bandGrid,add_assoc]
  exact lt_of_not_ge fun P=>Cap.not_ge ((chart_adjunction hR AA E V.1.2).1 (Q.trans_le P))

theorem bandHigher_all_room {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a δ r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a)
    (M : bandMode n a δ<muVal R a) (R0 : r<a) : bandRoom n R a δ r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have L := nuWidth_endpoint hR AA E M
  rw [bandWidth hR AA E D M,K,mul_add_one,←add_assoc] at L
  exact ⟨R0,(((add_lt_add_iff_left _).2 R0).trans_eq L).le.trans
    ((nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt M)).1.2)⟩

#print axioms bandWidth
#print axioms bandBounds
#print axioms bandRoom_in_bar
#print axioms bandRoom_zero
#print axioms bandWall_before_next_cell
#print axioms bandHigher_all_room
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalRoom
