import LogicUnity.CrossRepo.DotWilkenCubeOuterCaps
import LogicUnity.CrossRepo.DotWilkenArbitraryBandCaps
import LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCubeOuterRoom
open DotWilkenArbitraryBandCaps DotWilkenMovingCoefficientRaw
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


open DotWilkenCubeOuterRaw DotWilkenCubeOuterCaps
def qAdmOffset (c δ : O) : O := if logend c=0 then modeExp δ else δ
def qArbExp (c a δ : O) : O := outerExp a c+qAdmOffset c δ
def qArbMode (c a δ : O) : O := (ω:O)^qArbExp c a δ
def qArbGridExp (c a δ : O) : O := outerExp a c+modeExp δ
def qArbGrid (c a δ : O) : O := a*qArbGridExp c a δ
def qArbResid (c δ : O) : O := outerInnerResid c (qAdmOffset c δ)
def QArbHost (c : O) (R : Rows) (δ a : O) : Prop :=
  0<c ∧ c<a ∧ δ<a ∧ a≤nativeChainIndex 1 ∧ IsEps a ∧ qArbMode c a δ≤muVal R a

theorem qAdmOffset_lt {a c δ : O} (E : IsEps a) (D : δ<a) :
    qAdmOffset c δ<a := by
  unfold qAdmOffset
  split
  · exact modeExp_lt E D
  · exact D

theorem outerInnerBase_eq_grid (c a δ : O) :
    outerInnerBase a c (qAdmOffset c δ)=qArbGridExp c a δ := by
  rcases eq_zero_or_pos (logend c) with Z|Z
  · rw [outerInnerBase,qArbGridExp,qAdmOffset,if_pos Z,outerPadding,if_neg (fun H=>H.1.ne' Z),add_zero]
  · rw [outerInnerBase,qAdmOffset,if_neg Z.ne',qArbGridExp,outerPadding,modeExp]
    by_cases D : δ<ω
    · rw [if_pos ⟨Z,D⟩,if_pos D,add_assoc]
    · rw [if_neg (fun J=>D J.2),if_neg D,add_zero]

theorem qArbWidth {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (PC : 0<c) (CA : c<a) (D : δ<a)
    (Q : qArbMode c a δ<muVal R a) :
    nuWidth R a (qArbMode c a δ)=kappaVal R a*(qArbGridExp c a δ+1) := by
  change nuWidth R a ((ω:O)^qArbExp c a δ)=_
  rw [←powerWidthIdx_mul hR AA E Q]
  apply congrArg (kappaVal R a*·)
  apply mul_left_cancel₀ (one_lt_of_eps E).pos.ne'
  rw [←outerInnerBase_eq_grid]
  exact cube_outer_nonterminal_cap hR AA E PC CA _ (qAdmOffset_lt E D) Q

theorem qArbBounds {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (PC : 0<c) (CA : c<a) (D : δ<a)
    (Q : muVal R a=qArbMode c a δ) :
    a*qArbGridExp c a δ+qArbResid c δ≤terminalCap R a (qArbExp c a δ) ∧
      terminalCap R a (qArbExp c a δ)<a*(qArbGridExp c a δ+1) := by
  rw [←outerInnerBase_eq_grid]
  exact cube_outer_terminal_bounds hR AA E PC CA (qAdmOffset_lt E D) Q

theorem qArbResid_lt {a c δ : O} (E : IsEps a) (CA : c<a) (D : δ<a) :
    qArbResid c δ<a := by
  unfold qArbResid outerInnerResid
  split
  · exact (Wilken2021.logend_le_self c).trans_lt CA
  · exact (Wilken2021.logend_le_self _).trans_lt (qAdmOffset_lt E D)

def qArbCrest (c : O) (R : Rows) (a δ : O) : O := nuVal R a (qArbMode c a δ)+qArbGrid c a δ
def qArbOffset (c : O) (a δ r : O) : O := qArbGrid c a δ+r
def QArbRoom (c : O) (R : Rows) (a δ r : O) : Prop := r<a ∧ qArbCrest c R a δ+r≤lhVal a

theorem QArbRoom_in_bar {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ r x : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (PC : 0<c) (CA : c<a) (D : δ<a) (H : qArbMode c a δ≤muVal R a) (W : QArbRoom c R a δ r)
    (X : x≤qArbOffset c a δ r) :
    nuVal R a (qArbMode c a δ)+x∈blockJBar R a (qArbMode c a δ) := by
  have S := (add_le_add_iff_left (nuVal R a (qArbMode c a δ))).2 X
  unfold blockJBar
  rcases H.lt_or_eq with NT|T
  · rw [if_pos NT]
    have Q := nuWidth_endpoint hR aA E NT
    rw [qArbWidth hR aA E PC CA D NT,K,mul_add_one] at Q
    exact ⟨le_self_add,S.trans_lt (((add_lt_add_iff_left _).2
      ((add_lt_add_iff_left _).2 W.1)).trans_eq Q)⟩
  · rw [if_neg T.not_lt]
    exact ⟨le_self_add,S.trans (by simpa only [qArbCrest,qArbOffset,add_assoc] using W.2)⟩

theorem QArbRoom_zero {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (PC : 0<c) (CA : c<a) (D : δ<a)
    (H : qArbMode c a δ≤muVal R a) : QArbRoom c R a δ 0 := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai H
  refine ⟨a1.pos,?_⟩
  rw [add_zero]
  rcases H.lt_or_eq with M|M
  · have L := nuWidth_endpoint hR AA E M
    rw [qArbWidth hR AA E PC CA D M,K,mul_add_one,←add_assoc] at L
    exact (le_self_add.trans_eq L).trans ((nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt M)).1.2)
  · have L := ((qArbBounds hR AA E PC CA D M.symm).1).trans' le_self_add
    have G := (chart_adjunction hR AA E V.1.2).2 L
    change liftChart R a (nuVal R a (qArbMode c a δ)) (qArbGrid c a δ)≤lhVal a at G
    rwa [qArbGrid,←add_zero (a*qArbGridExp c a δ),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero] at G

theorem qBandWall_before_next_cell {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (PC : 0<c) (CA : c<a) (D : δ<a)
    (H : muVal R a=qArbMode c a δ) :
    lhVal a<qArbCrest c R a δ+a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai H.ge
  have Cap := ((qArbBounds hR AA E PC CA D H).2)
  have Q : liftChart R a (nuVal R a (qArbMode c a δ)) (a*(qArbGridExp c a δ+1))=qArbCrest c R a δ+a := by
    rw [←add_zero (a*(qArbGridExp c a δ+1)),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero,
      mul_add_one,qArbCrest,qArbGrid,add_assoc]
  exact lt_of_not_ge fun P=>Cap.not_ge ((chart_adjunction hR AA E V.1.2).1 (Q.trans_le P))

theorem qBandHigher_all_room {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (PC : 0<c) (CA : c<a) (D : δ<a)
    (M : qArbMode c a δ<muVal R a) (R0 : r<a) : QArbRoom c R a δ r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have L := nuWidth_endpoint hR AA E M
  rw [qArbWidth hR AA E PC CA D M,K,mul_add_one,←add_assoc] at L
  exact ⟨R0,(((add_lt_add_iff_left _).2 R0).trans_eq L).le.trans
    ((nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt M)).1.2)⟩

theorem q_arb_baseline {R : Rows} (hR : presents (·≤2) false R)
    {a c δ : O} (H : QArbHost c R δ a) :
    QArbRoom c R a δ (lhVal (qArbResid c δ)) := by
  obtain ⟨CP,CA,D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let r := qArbResid c δ
  let g := qArbGridExp c a δ
  let v := nuVal R a (qArbMode c a δ)
  let p := qArbCrest c R a δ
  have RA : r<a := qArbResid_lt E CA D
  have LR := (lhVal_lt_kappaVal_of_lt hR RA AA).trans_eq K
  rcases Q.lt_or_eq with NT|TT
  · exact qBandHigher_all_room hR AH E CP CA D NT LR
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have L := (qArbBounds hR AA E CP CA D TT.symm).1
  have J := (chart_adjunction hR AA E V.1.2).2 L
  change liftChart R a v (a*g+r)≤lhVal a at J
  rw [lift_mul_add RA,K] at J
  have J' : p+kappaVal R r≤lhVal a := J
  refine ⟨LR,?_⟩
  change p+lhVal r≤lhVal a
  rcases eq_zero_or_pos r with R0|R0
  · simpa only [R0,kappaVal_zero hR,lhVal_zero,add_zero] using J'
  have DV : a∣v := (congrArg (fun k=>k∣v) K).mp V.2.1
  have DP : a∣p := dvd_add DV (dvd_mul_right _ _)
  obtain ⟨j,Jj⟩ := DP
  have S : R 1 (p+kappaVal R r) (p+lhVal r) := by
    rw [Jj]
    exact (by
      have L := (smallInterval_recurrence hR a1 AA ai j _ _
        (R0.trans_le (le_kappaVal hR (RA.trans AA))) (kappaVal_le_lhVal hR (RA.trans AA))
        (LR.le.trans_eq K.symm)).1.2 (kappaVal_spec hR (RA.trans AA)).2.1.1
      simpa only [K] using L)
  have H := (kappaVal_spec hR AA).2.1.1
  exact (kappaVal_spec hR AA).2.1.2 ((laws hR).trans
    ((laws hR).between H (V.1.1.trans (le_self_add.trans le_self_add)) J') S)

#print axioms qArbWidth
#print axioms qArbBounds
#print axioms QArbRoom_in_bar
#print axioms qBandWall_before_next_cell
#print axioms q_arb_baseline
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterRoom
