import LogicUnity.CrossRepo.DotWilkenArbitraryBandCaps
import LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenArbitraryBandRoom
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


def admOffset (c δ : O) : O := if logend c=0 then modeExp δ else δ
def arbExp (c a δ : O) : O := movingExp a c+admOffset c δ
def arbMode (c a δ : O) : O := (ω:O)^arbExp c a δ
def arbGridExp (c a δ : O) : O := movingExp a c+modeExp δ
def arbGrid (c a δ : O) : O := a*arbGridExp c a δ
def arbResid (c δ : O) : O := innerResid c (admOffset c δ)
def ArbHost (c : O) (R : Rows) (δ a : O) : Prop :=
  0<c ∧ c<a ∧ δ<a ∧ a≤nativeChainIndex 1 ∧ IsEps a ∧ arbMode c a δ≤muVal R a

theorem admOffset_lt {a c δ : O} (E : IsEps a) (D : δ<a) :
    admOffset c δ<a := by
  unfold admOffset
  split
  · exact modeExp_lt E D
  · exact D

theorem innerBase_eq_grid (c a δ : O) :
    innerBase a c (admOffset c δ)=arbGridExp c a δ := by
  rcases eq_zero_or_pos (logend c) with Z|Z
  · rw [innerBase,arbGridExp,admOffset,if_pos Z,padding,if_neg (fun H=>H.1.ne' Z),add_zero]
  · rw [innerBase,admOffset,if_neg Z.ne',arbGridExp,padding,modeExp]
    by_cases D : δ<ω
    · rw [if_pos ⟨Z,D⟩,if_pos D,add_assoc]
    · rw [if_neg (fun J=>D J.2),if_neg D,add_zero]

theorem arbWidth {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (PC : 0<c) (CA : c<a) (D : δ<a)
    (Q : arbMode c a δ<muVal R a) :
    nuWidth R a (arbMode c a δ)=kappaVal R a*(arbGridExp c a δ+1) := by
  change nuWidth R a ((ω:O)^arbExp c a δ)=_
  rw [←powerWidthIdx_mul hR AA E Q]
  apply congrArg (kappaVal R a*·)
  apply mul_left_cancel₀ (one_lt_of_eps E).pos.ne'
  rw [←innerBase_eq_grid]
  exact arbitrary_nonterminal_cap hR AA E PC CA _ (admOffset_lt E D) Q

theorem arbBounds {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (PC : 0<c) (CA : c<a) (D : δ<a)
    (Q : muVal R a=arbMode c a δ) :
    a*arbGridExp c a δ+arbResid c δ≤terminalCap R a (arbExp c a δ) ∧
      terminalCap R a (arbExp c a δ)<a*(arbGridExp c a δ+1) := by
  rw [←innerBase_eq_grid]
  exact arbitrary_terminal_bounds hR AA E PC CA (admOffset_lt E D) Q

theorem arbResid_lt {a c δ : O} (E : IsEps a) (CA : c<a) (D : δ<a) :
    arbResid c δ<a := by
  unfold arbResid innerResid
  split
  · exact (Wilken2021.logend_le_self c).trans_lt CA
  · exact (Wilken2021.logend_le_self _).trans_lt (admOffset_lt E D)

def arbCrest (c : O) (R : Rows) (a δ : O) : O := nuVal R a (arbMode c a δ)+arbGrid c a δ
def arbOffset (c : O) (a δ r : O) : O := arbGrid c a δ+r
def ArbRoom (c : O) (R : Rows) (a δ r : O) : Prop := r<a ∧ arbCrest c R a δ+r≤lhVal a

theorem ArbRoom_in_bar {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ r x : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (PC : 0<c) (CA : c<a) (D : δ<a) (H : arbMode c a δ≤muVal R a) (W : ArbRoom c R a δ r)
    (X : x≤arbOffset c a δ r) :
    nuVal R a (arbMode c a δ)+x∈blockJBar R a (arbMode c a δ) := by
  have S := (add_le_add_iff_left (nuVal R a (arbMode c a δ))).2 X
  unfold blockJBar
  rcases H.lt_or_eq with NT|T
  · rw [if_pos NT]
    have Q := nuWidth_endpoint hR aA E NT
    rw [arbWidth hR aA E PC CA D NT,K,mul_add_one] at Q
    exact ⟨le_self_add,S.trans_lt (((add_lt_add_iff_left _).2
      ((add_lt_add_iff_left _).2 W.1)).trans_eq Q)⟩
  · rw [if_neg T.not_lt]
    exact ⟨le_self_add,S.trans (by simpa only [arbCrest,arbOffset,add_assoc] using W.2)⟩

theorem ArbRoom_zero {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (PC : 0<c) (CA : c<a) (D : δ<a)
    (H : arbMode c a δ≤muVal R a) : ArbRoom c R a δ 0 := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai H
  refine ⟨a1.pos,?_⟩
  rw [add_zero]
  rcases H.lt_or_eq with M|M
  · have L := nuWidth_endpoint hR AA E M
    rw [arbWidth hR AA E PC CA D M,K,mul_add_one,←add_assoc] at L
    exact (le_self_add.trans_eq L).trans ((nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt M)).1.2)
  · have L := ((arbBounds hR AA E PC CA D M.symm).1).trans' le_self_add
    have G := (chart_adjunction hR AA E V.1.2).2 L
    change liftChart R a (nuVal R a (arbMode c a δ)) (arbGrid c a δ)≤lhVal a at G
    rwa [arbGrid,←add_zero (a*arbGridExp c a δ),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero] at G

theorem bandWall_before_next_cell {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (PC : 0<c) (CA : c<a) (D : δ<a)
    (H : muVal R a=arbMode c a δ) :
    lhVal a<arbCrest c R a δ+a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai H.ge
  have Cap := ((arbBounds hR AA E PC CA D H).2)
  have Q : liftChart R a (nuVal R a (arbMode c a δ)) (a*(arbGridExp c a δ+1))=arbCrest c R a δ+a := by
    rw [←add_zero (a*(arbGridExp c a δ+1)),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero,
      mul_add_one,arbCrest,arbGrid,add_assoc]
  exact lt_of_not_ge fun P=>Cap.not_ge ((chart_adjunction hR AA E V.1.2).1 (Q.trans_le P))

theorem bandHigher_all_room {R : Rows} {c : O} (hR : presents (·≤2) false R)
    {a δ r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (PC : 0<c) (CA : c<a) (D : δ<a)
    (M : arbMode c a δ<muVal R a) (R0 : r<a) : ArbRoom c R a δ r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have L := nuWidth_endpoint hR AA E M
  rw [arbWidth hR AA E PC CA D M,K,mul_add_one,←add_assoc] at L
  exact ⟨R0,(((add_lt_add_iff_left _).2 R0).trans_eq L).le.trans
    ((nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt M)).1.2)⟩

theorem arb_baseline {R : Rows} (hR : presents (·≤2) false R)
    {a c δ : O} (H : ArbHost c R δ a) :
    ArbRoom c R a δ (lhVal (arbResid c δ)) := by
  obtain ⟨CP,CA,D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let r := arbResid c δ
  let g := arbGridExp c a δ
  let v := nuVal R a (arbMode c a δ)
  let p := arbCrest c R a δ
  have RA : r<a := arbResid_lt E CA D
  have LR := (lhVal_lt_kappaVal_of_lt hR RA AA).trans_eq K
  rcases Q.lt_or_eq with NT|TT
  · exact bandHigher_all_room hR AH E CP CA D NT LR
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have L := (arbBounds hR AA E CP CA D TT.symm).1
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

#print axioms arbWidth
#print axioms arbBounds
#print axioms ArbRoom_in_bar
#print axioms bandWall_before_next_cell
#print axioms arb_baseline
end
end LogicUnity.CrossRepo.DotWilkenArbitraryBandRoom
