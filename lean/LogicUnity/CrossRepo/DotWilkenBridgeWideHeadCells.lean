import LogicUnity.CrossRepo.DotWilkenBridgeWideTailGeometry

namespace LogicUnity.CrossRepo.DotWilkenBridgeWideHeadCells
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeTransfiniteOrdinaryAdvance (first_strict_native_restart_eq_arithmetic)
open DotWilkenBridgeStackedRoofSyntax (RoofPredicate Head Transports)
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeVariableRoofGeometry (WeakBare)
open DotWilkenBridgeWideTailGeometry
open Wilken2021 (IsEps one_lt_of_eps)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2300000

def WideHeadCell (R : Rows) (P : RoofPredicate) (t : O) : Prop :=
  ∀ u e,e<nativeChainIndex 1 → Head P R u e →
    ∃ x y a,u<x ∧ y<e ∧ t≤a ∧ R 2 x y ∧ Cell R x y a

/-- The old earliest-occurrence bound, which only applies below the
first restart, calibrates the first cell of every occurrence below the
three-chain boundary. No inverse classification above restart is used. -/
theorem wide_head_cell_of_earliest_occurrence {R : Rows}
    (hR : presents (·≤2) false R) {P : RoofPredicate} {t : O}
    (TT : t≤point) (ET : IsEps t) (Tr : Transports P)
    (Bare : ∀ x e,P R x e→WeakBare R x e)
    (Min : ∀ u e,e<point→Head P R u e→t<e) :
    WideHeadCell R P t := by
  intro u e EH H
  obtain ⟨x,UX,F⟩ := H
  obtain ⟨y,z,s,T⟩ := Bare x e F
  obtain ⟨a,AH,E,d,DX,L,C,D,EL,EW⟩ := normalize_weak_roof_below_three_chain hR e EH T
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have CP := wide_normalized_grid_tail_supplies_cell hR EH AH E T DX L C D EL
  have TP : t≤a := by
    by_cases AP : a<point
    · have pH := (first_strict_native_restart_eq_arithmetic hR).symm ▸
        firstChartBeyondCycle_lt_nativeChainIndex_one hR
      have pA := pH.trans (nativeChainIndex_lt_A 1)
      have PK := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR pH.le point_eps
      have TK := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
        (TT.trans pH.le) ET
      have eP := EW.trans_lt ((lhVal_lt_kappaVal_of_lt hR AP pA).trans_eq PK)
      have TX : 0<x-d := (one_lt_of_eps E).pos.trans_le ((le_kappaVal hR aA).trans C.1)
      have A : P R (x-d) (e-d) := Tr F (f:=fun t : O=>t-d)
        (fun p q XP PQ QE=>(L p q XP (PQ.le.trans QE) (XP.trans PQ.le) QE).1.2 PQ)
        (fun p q XP PQ QE=>⟨(L p q XP (PQ.trans QE) (XP.trans PQ) QE).2.1.2,
          (L p q XP (PQ.trans QE) (XP.trans PQ) QE).2.2.2⟩)
      have T := Min 0 (e-d) eP ⟨_,TX,A⟩
      refine le_of_not_gt fun Q=>T.not_ge (EW.trans
        ((lhVal_lt_kappaVal_of_lt hR Q (TT.trans_lt pA)).trans_eq TK).le)
    · exact TT.trans (not_lt.1 AP)
  exact ⟨x,y,a,UX,T.1.2.1.trans (T.1.2.2.1.trans_le T.2.1),TP,T.1.2.2.2.1,CP⟩

theorem wide_cells_for_ordinary_anchor {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (S : DotWilkenBridgeAlignedRootedSeeds.Anchor R i) :
    WideHeadCell R S.pred (DotWilkenBridgeNativeSecondTower.G i) := by
  have J := first_strict_native_restart_eq_arithmetic hR
  exact wide_head_cell_of_earliest_occurrence hR ((S.before.trans_eq J).le)
    (DotWilkenBridgeNativeSecondTower.G_eps i) S.moves (S.bare R)
    (fun u e B T=>S.least u e (B.trans_eq J.symm) T)

#print axioms wide_head_cell_of_earliest_occurrence
#print axioms wide_cells_for_ordinary_anchor
end
end LogicUnity.CrossRepo.DotWilkenBridgeWideHeadCells
