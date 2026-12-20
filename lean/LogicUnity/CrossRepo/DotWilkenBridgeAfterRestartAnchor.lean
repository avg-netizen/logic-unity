import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictIndex
import LogicUnity.CrossRepo.DotWilkenBridgeWideRestartSeed

namespace LogicUnity.CrossRepo.DotWilkenBridgeAfterRestartAnchor
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open RnDepthTwo (Ex)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeWeakCycleOrder DotWilkenBridgeWeakCycleDemandGeometry
open DotWilkenBridgeWeakCycleDemandNormal DotWilkenBridgeSecondStrictIndex
open DotWilkenBridgeStackedRoofSyntax DotWilkenBridgeDemandRoofSyntax
open DotWilkenBridgeDemandRoofGeometry DotWilkenBridgePositiveCanonicalDemand
open DotWilkenBridgeVariableRoofGeometry DotWilkenBridgeWideHeadCells
open DotWilkenBridgeWideSeedFamily DotWilkenBridgeWideRestartSeed
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2300000

structure RestartAnchor (R : Rows) (a : O) where
  pred : RoofPredicate
  ex : ∀ R,Ex R (pred R)
  moves : Transports pred
  bare : ∀ R x y,pred R x y → WeakBare R x y
  least : ∀ u e,e<nativeChainIndex 1 → Head pred R u e → a<e
  actual : ∃ e≤lhVal a, Head pred R 0 e

theorem initial_restart_anchor {R : Rows} (hR : presents (·≤2) false R) :
    Nonempty (RestartAnchor R point) := by
  obtain ⟨L,T,M⟩ := actual_restart_pentagon hR
  exact ⟨⟨RestartPentagon,restart_pentagon_ex,restart_pentagon_moves,fun _ _ _=>pentagon_weak_bare,
    fun u e _=>M u e,_,le_rfl,T⟩⟩

theorem aligned_restart_anchor_with_wide_seed {R : Rows}
    (hR : presents (·≤2) false R) {s j : O}
    (M : IsLeast {b : O | NextStrict R b} s)
    (E : WeakCycleUpTo R s ≃o Set.Iio j)
    {t q : WeakCycleUpTo R s} (TP : point<t.1) (TS : t.1<s) (CP : point≤q.1)
    {β η : O} (ηP : 0<η) (I : (E t).1=β+(ω:O)^η)
    (Align : (ω:O)^η∣β) (QL : β≤(E q).1) (QT : q<t)
    (Q : RestartAnchor R q.1) {ι : Type} {F : ι→O}
    (FL : ∀ i,F i<t.1) (Cof : ∀ b<t.1,∃ i,b<F i)
    (S : ∀ i,WideSeed R (F i)) :
    Nonempty (RestartAnchor R t.1 × WideSeed R t.1) := by
  have TH := TS.trans_le M.1.2.1.1
  have tA := TH.trans (nativeChainIndex_lt_A 1)
  have ET := t.2.2.2.1
  have sA := M.1.2.1.1.trans_lt (nativeChainIndex_lt_A 1)
  have P := exact_between_point_and_next_strict M TP TS t.2.2
  have iT : (E t).1<t.1 := (weak_cycle_position_le_base E t).lt_of_ne fun H=>
    P.not_gt ((weak_cycle_strict_iff_position_eq_base hR E t).2 H)
  have ηT : η<t.1 := ((Ordinal.right_le_opow η one_lt_omega0).trans
    (show (ω:O)^η≤(E t).1 by rw [I]; exact le_add_self)).trans_lt iT
  have ηA := ηT.trans tA
  have AD : 1+η<t.1 := principal_of_eps ET (one_lt_of_eps ET) ηT
  have DV : (ω:O)^η∣(E t).1 := I.symm ▸ dvd_add Align (dvd_refl _)
  have ip : 0<(E t).1 := I.symm ▸ (lt_add_of_pos_right _ (opow_pos _ omega0_pos)).bot_lt
  have Room0 := (weak_cycle_room_iff_position_divisibility hR E η t AD).2 (.inr ⟨ip,DV⟩)
  have Room1 := (DotWilkenBridgeWeakCycleRoomOrder.weak_cycle_room_at_root_iff_room_at_wall
    hR TH.le ET t.2.2.2.2 (zero_lt_one.trans_le le_self_add) AD).1 Room0
  obtain ⟨c,PC,D⟩ := positive_demand_represents_wall hR ηA
  let r := lhVal (1+η)
  have RP : 1<r := by
    change 1<lhVal (1+η)
    rw [lhVal_add ((one_lt_of_eps ET).trans tA) ηA,lhVal_one]
    exact lt_add_of_pos_right 1 (ηP.trans_le
      ((le_kappaVal hR ηA).trans (kappaVal_le_lhVal hR ηA)))
  have Loft (u e : O) (EH : e<nativeChainIndex 1) (K : Head (DemandFrame Q.pred (PositiveCover c)) R u e) :
      ∃ a, a<e ∧ t.1≤a ∧ ∃ x y,u<x ∧ y<e ∧ R 2 x y ∧ DotWilkenBridgeStackedRoofGeometry.Cell R x y a := by
    obtain ⟨a,aE,AC,AR,Cell,b,BA,B0⟩ := weak_demand_frame_normalizes hR PC D Q.moves Q.bare EH K
    have qA := (Q.least 0 b (BA.trans (aE.trans EH)) B0).trans BA
    have T : t.1≤a := le_of_not_gt fun AT=>by
      have AS := AT.trans TS
      have AP := CP.trans_lt qA
      have X := exact_between_point_and_next_strict M AP AS AC
      have RR := AR X
      let a' : WeakCycleUpTo R s := ⟨a,AS.le,AC⟩
      have AQ : (E q).1 < (E a').1 := E.strictMono (show q<a' from qA)
      have α := ((le_kappaVal hR (AD.trans tA)).trans
        (kappaVal_le_lhVal hR (AD.trans tA))).trans_lt RR.1
      have RY := (DotWilkenBridgeWeakCycleRoomOrder.weak_cycle_room_at_root_iff_room_at_wall
        hR AC.1 AC.2.1 AC.2.2 (zero_lt_one.trans_le le_self_add) α).2 RR
      have Div := ((weak_cycle_room_iff_position_divisibility hR E η a' α).1 RY).resolve_left ηP.ne'
      have Al := aligned_room_next_index (opow_pos η omega0_pos) Align Div.2 (QL.trans_lt AQ)
      exact (show (E a').1<(E t).1 from E.strictMono (show a'<t from AT)).not_ge (I.trans_le Al)
    exact ⟨a,aE,T,Cell⟩
  have HC : WideHeadCell R (DemandFrame Q.pred (PositiveCover c)) t.1 := by
    intro u e EH H
    obtain ⟨a,_,T,x,y,X,Y,Rel,C⟩ := Loft u e EH H
    exact ⟨x,y,a,X,Y,T,Rel,C⟩
  obtain ⟨b,BL,B0⟩ := Q.actual
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR TH.le ET
  have BT : b<t.1 := BL.trans_lt ((lhVal_lt_kappaVal_of_lt hR (show q.1<t.1 from QT) tA).trans_eq K)
  have Proper (R : Rows) (x e : O) (T : Q.pred R x e) := weak_bare_lt (Q.bare R x e T)
  have Occ := weak_head_promotes_into_canonical_demand hR PC D RP Q.ex Proper Q.moves
    TH.le ET t.2.2.2.2 Room1 BT B0
  have W : ∃ e≤lhVal t.1,Head (DemandFrame Q.pred (PositiveCover c)) R 0 e := ⟨_,Room1.2,Occ⟩
  have X (R : Rows) : Ex R (DemandFrame Q.pred (PositiveCover c) R) :=
    demand_frame_ex (rooted_head_ex (Q.ex R) (fun x e T=>(Proper R x e T).le))
      (positive_cover_ex R c)
  have Tr : Transports (DemandFrame Q.pred (PositiveCover c)) :=
    demand_frame_transports Q.moves (positive_cover_transports hR PC) (fun R x e H=>(Proper R x e H).le)
  have Bare (R : Rows) (x e : O) (T : DemandFrame Q.pred (PositiveCover c) R x e) :=
    demand_frame_weak_bare T
  obtain ⟨Seed⟩ := wide_seed_from_arbitrary_family hR TH ET HC X
    (fun R x e H=>weak_bare_lt (Bare R x e H)) Tr FL Cof S W
  exact ⟨⟨⟨_,X,Tr,Bare,fun u e EH H=>by
    obtain ⟨a,AL,T,_⟩ := Loft u e EH H
    exact T.trans_lt AL,W⟩,Seed⟩⟩

#print axioms initial_restart_anchor
#print axioms aligned_restart_anchor_with_wide_seed
end
end LogicUnity.CrossRepo.DotWilkenBridgeAfterRestartAnchor
