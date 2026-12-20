import LogicUnity.CrossRepo.DotWilkenBridgeDemandRoofPackets
import LogicUnity.CrossRepo.DotWilkenBridgeArbitrarySeedFamily

namespace LogicUnity.CrossRepo.DotWilkenBridgeAlignedOrdinalRoof
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open RnDepthTwo (Ex)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeSecondTowerTheta (point)
open DotWilkenBridgeFirstRestartUpper (first_native_restart_le_point)
open DotWilkenBridgeNativeCycleLimitRoom (Room)
open DotWilkenBridgeNativeResidualUsesEarlierWall (room_at_native_root_iff_room_at_native_wall)
open DotWilkenBridgeFiniteCycleIteration DotWilkenBridgeCycleOrderCofinality
open DotWilkenBridgeOrdinaryOmegaBlock DotWilkenBridgeOrdinaryFiniteRoom
open DotWilkenBridgeOrdinaryPowerWall
open DotWilkenBridgeCappedCycleNoGap
open DotWilkenBridgeStackedRoofSyntax DotWilkenBridgeStackedRoofGeometry
open DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeDemandRoofSyntax DotWilkenBridgeDemandRoofPackets DotWilkenBridgeDemandRoofGeometry
open DotWilkenBridgePositiveCanonicalDemand
open DotWilkenBridgeAlignedRootedSeeds (Anchor)
open DotWilkenBridgeRootedRoofSeed (RootedHeadCell)
open DotWilkenBridgeArbitrarySeedFamily
open AnswerCoreFirstChainThreshold
open Wilken2021 (one_lt_of_eps principal_of_eps)
open private i_lt_G_before_fixed from LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
noncomputable section
set_option maxHeartbeats 3200000

theorem native_wall_room_at_ordinary_position {R : Rows}
    (hR : presents (·≤2) false R) {i η : O}
    (B : G i<FirstChartBeyondCycle R) (C : OnlyOrdinaryBelow R (G i))
    (L : 1+η<G i) :
    Room R (G i) (lhVal (1+η)) ↔ η=0 ∨ 0 < i ∧ (ω:O)^η∣i := by
  let q := native_ordinary_cycle_order_at_no_extra_frontier hR i B C
  let x : Set.Iio (i+1) := ⟨i,Set.mem_Iio.mpr (lt_add_one i)⟩
  have F : q.symm (q x)=x := q.symm_apply_apply _
  have J := cycle_room_iff_position_divisibility hR q.symm η (q x) L
  rw [F] at J
  obtain ⟨_,E,M⟩ := ordinary_exact_cycle_of_before_restart hR B
  exact (room_at_native_root_iff_room_at_native_wall hR B E M
    (zero_lt_one.trans_le le_self_add) L).symm.trans J

theorem ordinal_roof_cell_begins_at_next_aligned_power {R : Rows}
    (hR : presents (·≤2) false R) {i η : O} (ηP : 0<η) (S : Anchor R i)
    (A0 : (ω:O)^η∣i) (ιA : 1+η<A) {c : Nat} (PC : pattern 2 c)
    (D0 : ∀ t,PositiveCover c R 0 t ↔ lhVal (1+η)≤t)
    (C : OnlyOrdinaryBelow R (G (i+(ω:O)^η))) :
    RootedHeadCell R (DemandFrame S.pred (PositiveCover c)) (i+(ω:O)^η) := by
  intro u e EB H
  obtain ⟨a,AE,AC,RM,⟨x,y,U,Y,R2,Cell⟩,p,PA,PP⟩ :=
    demand_frame_normalizes_to_donor_with_earlier_inner hR PC D0 S.moves S.bare EB H
  have IA := (S.least 0 p (PA.trans AC.1) PP).trans PA
  have T : G (i+(ω:O)^η)≤a := le_of_not_gt fun L=>by
    have AH := AC.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
    have aA := AH.trans (nativeChainIndex_lt_A 1)
    obtain ⟨j,J⟩ := C a L AH AC.2.1 AC.2.2
    have B : G j<FirstChartBeyondCycle R := J.trans_lt AC.1
    have K : OnlyOrdinaryBelow R (G j) :=
      fun b U BH E M=>C b ((U.trans_eq J).trans L) BH E M
    have T := ((le_kappaVal hR ιA).trans (kappaVal_le_lhVal hR ιA)).trans_lt RM.1
    have U : Room R (G j) (lhVal (1+η)) := J.symm ▸ RM
    have DV := (native_wall_room_at_ordinary_position hR B K (T.trans_eq J.symm)).1 U
    have DJ := (DV.resolve_left ηP.ne').2
    have IJ := G_normal.strictMono.lt_iff_lt.1 (IA.trans_eq J.symm)
    exact L.not_ge (J ▸ G_normal.monotone (aligned_room_next_index (opow_pos _ omega0_pos) A0 DJ IJ))
  exact ⟨x,y,a,U,Y,T,R2,Cell⟩

theorem finish_aligned_ordinal_step {R : Rows} (hR : presents (·≤2) false R)
    {i η : O} (ηP : 0<η) (S : Anchor R i) (A0 : (ω:O)^η∣i)
    (B : G (i+(ω:O)^η)<FirstChartBeyondCycle R)
    (C : OnlyOrdinaryBelow R (G (i+(ω:O)^η))) {ι : Type} {F : ι→O}
    (Flt : ∀ n,F n < i+(ω:O)^η)
    (Cof : ∀ b<G (i+(ω:O)^η),∃ n,b<G (F n))
    (Seeds : ∀ n,CappedCycleSeed R (F n)) :
    Nonempty (Anchor R (i+(ω:O)^η)) := by
  let t := i+(ω:O)^η
  let a := G t
  have aP := B.trans_le (first_native_restart_le_point hR)
  have AP := i_lt_G_before_fixed aP
  have ηa : η<a := ((Ordinal.right_le_opow η one_lt_omega0).trans le_add_self).trans_lt AP
  have E := G_eps t
  have onea := one_lt_of_eps E
  have LA : 1+η<a := principal_of_eps E onea ηa
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have ηA := ηa.trans aA
  have I := (native_wall_room_at_ordinary_position hR B C LA).2
    (.inr ⟨(lt_add_of_pos_right i (opow_pos η omega0_pos)).bot_lt,
      by obtain ⟨m,Eq⟩ := A0; rw [Eq,←mul_add_one]; exact dvd_mul_right _ _⟩)
  obtain ⟨c,PC,D0⟩ := positive_demand_represents_wall hR ηA
  have AC := ordinary_exact_cycle_of_before_restart hR B
  obtain ⟨e,EV,H⟩ := S.actual
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have EA := EV.trans_lt ((lhVal_lt_kappaVal_of_lt hR
    (G_normal.strictMono (lt_add_of_pos_right i (opow_pos η omega0_pos))) aA).trans_eq K)
  have Proper (R : Rows) (x e : O) (T : S.pred R x e) := weak_bare_lt (S.bare R x e T)
  have RPos : 1<lhVal (1+η) := by
    rw [lhVal_add (onea.trans aA) ηA,lhVal_one]
    have P : 0<lhVal η := ηP.trans_le ((le_kappaVal hR ηA).trans (kappaVal_le_lhVal hR ηA))
    exact lt_add_of_pos_right 1 P
  have Occ := head_promotes_into_canonical_demand hR PC D0 RPos S.ex Proper S.moves AC I EA H
  have W : ∃ e≤lhVal (G t),Head (DemandFrame S.pred (PositiveCover c)) R 0 e := ⟨_,I.2,Occ⟩
  have P := ordinal_roof_cell_begins_at_next_aligned_power hR ηP S A0 (LA.trans aA) PC D0 C
  have X (R : Rows) : Ex R (DemandFrame S.pred (PositiveCover c) R) :=
    demand_frame_ex (rooted_head_ex (S.ex R) (fun x e T=>(Proper R x e T).le))
      (positive_cover_ex R c)
  have Tr : Transports (DemandFrame S.pred (PositiveCover c)) :=
    demand_frame_transports S.moves (positive_cover_transports hR PC) (fun R x e H=>(Proper R x e H).le)
  have L (R : Rows) (x e : O) (T : DemandFrame S.pred (PositiveCover c) R x e) :=
    weak_bare_lt (demand_frame_weak_bare T)
  obtain ⟨Seed⟩ := capped_rooted_seed_from_arbitrary_family hR B P X L Tr Flt Cof Seeds W
  refine ⟨⟨DemandFrame S.pred (PositiveCover c),X,Tr,fun _ _ _=>demand_frame_weak_bare,B,C,?_,W,Seed⟩⟩
  intro u e E H
  obtain ⟨x,y,b,U,Y,AB,_,CL⟩ := P u e E H
  exact AB.trans_lt ((le_add_self.trans CL.1).trans_lt Y)

#print axioms native_wall_room_at_ordinary_position
#print axioms ordinal_roof_cell_begins_at_next_aligned_power
#print axioms finish_aligned_ordinal_step
end
end LogicUnity.CrossRepo.DotWilkenBridgeAlignedOrdinalRoof
