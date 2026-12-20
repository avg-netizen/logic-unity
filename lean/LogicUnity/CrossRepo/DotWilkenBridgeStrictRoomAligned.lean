import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootIndex
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictIndex
import LogicUnity.CrossRepo.DotWilkenBridgeAfterRestartAnchor
namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomAligned
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open RnDepthTwo (Ex)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeWeakCycleDemandGeometry
open DotWilkenBridgeWeakCycleDemandNormal DotWilkenBridgeSecondStrictIndex
open DotWilkenBridgeStackedRoofSyntax DotWilkenBridgeDemandRoofSyntax
open DotWilkenBridgeDemandRoofGeometry DotWilkenBridgePositiveCanonicalDemand
open DotWilkenBridgeVariableRoofGeometry DotWilkenBridgeWideHeadCells
open DotWilkenBridgeWideSeedFamily DotWilkenBridgeWideRestartSeed
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeFiniteStrictIndex DotWilkenBridgeAfterRestartAnchor
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder DotWilkenBridgeStrictRoomFrame
open DotWilkenBridgeStrictRoomFrameNormal DotWilkenBridgeStrictRoomOvershootIndex
open DotWilkenBridgeStrictRoomSuccessor
noncomputable section
set_option maxHeartbeats 2300000

theorem aligned_strict_order_anchor {R : Rows}
    (hR : presents (·≤2) false R) {s j : O}
    (M : IsLeast {b : O | Overshoot R b} s)
    (E : StrictCycleUpTo R s ≃o Set.Iio j)
    {t q : StrictCycleUpTo R s} (TS : t.1<s)
    {β η : O} (ηP : 0<η) (I : (E t).1=β+(ω:O)^η)
    (Align : (ω:O)^η∣β) (QL : β≤(E q).1) (QT : q<t)
    (Q : RestartAnchor R q.1) {ι : Type} {F : ι→O}
    (FL : ∀ i,F i<t.1) (Cof : ∀ b<t.1,∃ i,b<F i)
    (S : ∀ i,WideSeed R (F i)) :
    Nonempty (RestartAnchor R t.1 × WideSeed R t.1) := by
  have TH := TS.trans_le M.1.1.1
  have tA := TH.trans (nativeChainIndex_lt_A 1)
  have ET := t.2.2.2.1
  have sA := M.1.1.1.trans_lt (nativeChainIndex_lt_A 1)
  have P := exact_first_restart_power_before_overshoot hR M TS t.2.2
  have iT : (E t).1<t.1 := (strict_cycle_position_le_base E t).lt_of_ne fun H=>
    P.not_gt ((strict_cycle_overshoot_iff_position_eq_base hR E t).2 H)
  have ηT : η<t.1 := ((Ordinal.right_le_opow η one_lt_omega0).trans
    (show (ω:O)^η≤(E t).1 by rw [I]; exact le_add_self)).trans_lt iT
  have ηA := ηT.trans tA
  have AD : η<t.1 := ηT
  have DV : (ω:O)^η∣(E t).1 := I.symm ▸ dvd_add Align (dvd_refl _)
  have ip : 0<(E t).1 := I.symm ▸ (lt_add_of_pos_right _ (opow_pos _ omega0_pos)).bot_lt
  have Room0 := (strict_cycle_room_iff_position_divisibility hR E η t AD).2 (.inr ⟨ip,DV⟩)
  have Room1 := (restart_room_at_root_iff_room_at_wall
    hR TH.le ET t.2.2.2.2 AD).1 Room0
  obtain ⟨θ,Jθ⟩ := exists_add_of_le (one_le_iff_pos.2 ηP)
  have θA : θ<A := (le_add_self.trans_eq Jθ.symm).trans_lt ηA
  obtain ⟨c,PC,D0⟩ := positive_demand_represents_wall hR θA
  let r := lhVal η
  have D (t : O) : PositiveCover c R 0 t ↔ r≤t := by
    simpa only [r,←Jθ] using D0 t
  have Loft (u e : O) (EH : e<nativeChainIndex 1) (K : Head (StrictDemandFrame Q.pred (PositiveCover c)) R u e) :
      ∃ a, a<e ∧ t.1≤a ∧ ∃ x y,u<x ∧ y<e ∧ R 2 x y ∧ DotWilkenBridgeStackedRoofGeometry.Cell R x y a := by
    obtain ⟨a,aE,AC,AR,Cell,b,BA,B0⟩ := strict_demand_frame_normalizes hR PC D Q.moves Q.bare EH K
    have qA := (Q.least 0 b (BA.trans (aE.trans EH)) B0).trans BA
    have T : t.1≤a := le_of_not_gt fun AT=>by
      have AS := AT.trans TS
      have X := exact_first_restart_power_before_overshoot hR M AS AC
      have RR := AR X
      let a' : StrictCycleUpTo R s := ⟨a,AS.le,AC⟩
      have AQ : (E q).1 < (E a').1 := E.strictMono (show q<a' from qA)
      have α := ((le_kappaVal hR (AD.trans tA)).trans
        (kappaVal_le_lhVal hR (AD.trans tA))).trans_lt RR.1
      have RY := (restart_room_at_root_iff_room_at_wall
        hR AC.1 AC.2.1 AC.2.2 α).2 RR
      have Div := ((strict_cycle_room_iff_position_divisibility hR E η a' α).1 RY).resolve_left ηP.ne'
      have Al := aligned_room_next_index (opow_pos η omega0_pos) Align Div.2 (QL.trans_lt AQ)
      exact (show (E a').1<(E t).1 from E.strictMono (show a'<t from AT)).not_ge (I.trans_le Al)
    exact ⟨a,aE,T,Cell⟩
  have HC : WideHeadCell R (StrictDemandFrame Q.pred (PositiveCover c)) t.1 := by
    intro u e EH H
    obtain ⟨a,_,T,x,y,X,Y,Rel,C⟩ := Loft u e EH H
    exact ⟨x,y,a,X,Y,T,Rel,C⟩
  obtain ⟨b,BL,B0⟩ := Q.actual
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR TH.le ET
  have BT : b<t.1 := BL.trans_lt ((lhVal_lt_kappaVal_of_lt hR (show q.1<t.1 from QT) tA).trans_eq K)
  have Proper (R : Rows) (x e : O) (T : Q.pred R x e) := weak_bare_lt (Q.bare R x e T)
  have Occ := restart_room_supplies_strict_demand_frame hR PC D Q.ex Proper Q.moves t.2.2 Room1 BT B0
  have W : ∃ e≤lhVal t.1,Head (StrictDemandFrame Q.pred (PositiveCover c)) R 0 e := ⟨_,Room1.2,Occ⟩
  have X (R : Rows) : Ex R (StrictDemandFrame Q.pred (PositiveCover c) R) :=
    strict_demand_ex (rooted_head_ex (Q.ex R) (fun x e T=>(Proper R x e T).le))
      (positive_cover_ex R c) (fun _ _=>positive_cover_bounds PC)
  have Tr : Transports (StrictDemandFrame Q.pred (PositiveCover c)) :=
    strict_demand_transports Q.moves (positive_cover_transports hR PC)
      (fun R x e H=>(Proper R x e H).le) (fun _ _ _=>positive_cover_bounds PC)
  have Bare (R : Rows) (x e : O) (T : StrictDemandFrame Q.pred (PositiveCover c) R x e) :=
    strict_demand_bare (fun _ _=>positive_cover_bounds PC) T
  obtain ⟨Seed⟩ := wide_seed_from_arbitrary_family hR TH ET HC X
    (fun R x e H=>weak_bare_lt (Bare R x e H)) Tr FL Cof S W
  exact ⟨⟨⟨_,X,Tr,Bare,fun u e EH H=>by
    obtain ⟨a,AL,T,_⟩ := Loft u e EH H
    exact T.trans_lt AL,W⟩,Seed⟩⟩

#print axioms aligned_strict_order_anchor
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomAligned
