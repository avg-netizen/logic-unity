import LogicUnity.CrossRepo.WilkenLocationDominance

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.WilkenLocation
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

def indexExp (a δ : O) : O := diagonalExp a + modeExp δ
def baseGrid (a δ : O) : O := a * indexExp a δ
def Host (R : Rows) (δ a : O) : Prop :=
  δ<a ∧ a≤nativeChainIndex 1 ∧ IsEps a ∧ mode a δ≤muVal R a

theorem modeExp_lt {δ a : O} (E : IsEps a) (D : δ<a) : modeExp δ<a := by
  unfold modeExp
  split
  · exact (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D
  · exact D

theorem indexExp_as_cut (a δ : O) : indexExp a δ = cutExp a (a+modeExp δ) := by
  rw [indexExp,diagonalExp,cutExp,cutExp,add_assoc]

theorem exp_lt_next {a δ : O} (E : IsEps a) (D : δ<a) :
    indexExp a δ < nextEps a := by
  rw [indexExp_as_cut]
  exact wide_cut_exp_lt_next E (added_subbase_lt_next E (modeExp_lt E D))

theorem grid_lt_next {a δ : O} (E : IsEps a) (D : δ<a) :
    baseGrid a δ < nextEps a := by
  rw [baseGrid,indexExp_as_cut]
  exact wide_cut_grid_lt_next E (added_subbase_lt_next E (modeExp_lt E D))

theorem indexExp_finite (a : O) (n : ℕ) : indexExp a n = postExp a n := by
  rw [indexExp,modeExp,if_pos (natCast_lt_omega0 n),postExp,add_assoc]

theorem indexExp_infinite (a : O) {δ : O} (W : ω≤δ) :
    indexExp a δ = postMixedExp a δ := by
  rw [indexExp_as_cut,modeExp,if_neg W.not_gt,postMixedExp]

theorem mode_width {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (D : δ<a) (Q : mode a δ<muVal R a) :
    nuWidth R a (mode a δ) = kappaVal R a*(indexExp a δ+1) := by
  rcases lt_or_ge δ ω with W|W
  · obtain ⟨n,rfl⟩ := lt_omega0.1 W
    rw [mode_finite] at Q ⊢
    rw [indexExp_finite]
    exact post_nonterminal_width hR AA E Q
  · rw [mode_infinite _ W] at Q ⊢
    rw [indexExp_infinite _ W]
    exact post_mixed_nonterminal_width hR AA E W D Q

theorem terminal_bounds {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (D : δ<a) (Q : muVal R a=mode a δ) :
    a*indexExp a δ≤terminalCap R a (indexExp a δ) ∧
      terminalCap R a (indexExp a δ)<a*(indexExp a δ+1) := by
  rcases lt_or_ge δ ω with W|W
  · obtain ⟨n,rfl⟩ := lt_omega0.1 W
    rw [mode_finite] at Q
    rw [indexExp_finite]
    exact post_terminal_cap_bounds hR AA E Q
  · rw [mode_infinite _ W] at Q
    rw [indexExp_infinite _ W]
    exact post_mixed_terminal_bounds hR AA E W D Q

def crest (R : Rows) (a δ : O) : O := nuVal R a (mode a δ)+baseGrid a δ
def offset (a δ r : O) : O := baseGrid a δ+r
def Room (R : Rows) (a δ r : O) : Prop := r<a ∧ crest R a δ+r≤lhVal a

theorem room_in_bar {R : Rows} (hR : presents (·≤2) false R)
    {a δ r x : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (D : δ<a) (H : mode a δ≤muVal R a) (Room : Room R a δ r)
    (X : x≤offset a δ r) :
    nuVal R a (mode a δ)+x∈blockJBar R a (mode a δ) := by
  have S := (add_le_add_iff_left (nuVal R a (mode a δ))).2 X
  unfold blockJBar
  rcases H.lt_or_eq with NT|T
  · rw [if_pos NT]
    have Q := nuWidth_endpoint hR aA E NT
    rw [mode_width hR aA E D NT,K,mul_add_one] at Q
    exact ⟨le_self_add,S.trans_lt (((add_lt_add_iff_left _).2
      ((add_lt_add_iff_left _).2 Room.1)).trans_eq Q)⟩
  · rw [if_neg T.not_lt]
    exact ⟨le_self_add,S.trans (by simpa only [crest,offset,add_assoc] using Room.2)⟩

theorem room_zero {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a)
    (H : mode a δ≤muVal R a) : Room R a δ 0 := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai H
  refine ⟨a1.pos,?_⟩
  rw [add_zero]
  rcases H.lt_or_eq with M|M
  · have L := nuWidth_endpoint hR AA E M
    rw [mode_width hR AA E D M,K,mul_add_one,←add_assoc] at L
    exact (le_self_add.trans_eq L).trans ((nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt M)).1.2)
  · have L := (terminal_bounds hR AA E D M.symm).1
    have G := (chart_adjunction hR AA E V.1.2).2 L
    change liftChart R a (nuVal R a (mode a δ)) (baseGrid a δ)≤lhVal a at G
    rwa [baseGrid,←add_zero (a*indexExp a δ),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero] at G

theorem wall_before_next_cell {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a)
    (H : muVal R a=mode a δ) :
    lhVal a<crest R a δ+a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai H.ge
  have Cap := (terminal_bounds hR AA E D H).2
  have Q : liftChart R a (nuVal R a (mode a δ)) (a*(indexExp a δ+1))=crest R a δ+a := by
    rw [←add_zero (a*(indexExp a δ+1)),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero,
      mul_add_one,crest,baseGrid,add_assoc]
  exact lt_of_not_ge fun P=>Cap.not_ge ((chart_adjunction hR AA E V.1.2).1 (Q.trans_le P))

theorem higher_all_room {R : Rows} (hR : presents (·≤2) false R)
    {a δ r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a)
    (M : mode a δ<muVal R a) (R0 : r<a) : Room R a δ r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have L := nuWidth_endpoint hR AA E M
  rw [mode_width hR AA E D M,K,mul_add_one,←add_assoc] at L
  exact ⟨R0,(((add_lt_add_iff_left _).2 R0).trans_eq L).le.trans
    ((nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt M)).1.2)⟩

#print axioms modeExp_lt
#print axioms indexExp_as_cut
#print axioms exp_lt_next
#print axioms grid_lt_next
#print axioms indexExp_finite
#print axioms indexExp_infinite
#print axioms mode_width
#print axioms terminal_bounds
#print axioms room_in_bar
#print axioms room_zero
#print axioms wall_before_next_cell
#print axioms higher_all_room
end
end LogicUnity.CrossRepo.WilkenLocation
