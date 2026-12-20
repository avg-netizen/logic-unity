import LogicUnity.CrossRepo.DotWilkenBridgeRootedRoofSeed
import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryFiniteRoom

namespace LogicUnity.CrossRepo.DotWilkenBridgeAlignedRootedSeeds
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RnDepthTwo (Ex)
open RnKappaIndex (laws)
open RnSerialCalibration (rows2_rows1)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeNativeCycleLimitRoom (Room idx idx_power)
open DotWilkenBridgeFiniteCycleIteration
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open DotWilkenBridgeCappedCycleNoGap
open DotWilkenBridgeOrdinaryOmegaBlock
open DotWilkenBridgeOrdinaryFiniteRoom
open DotWilkenBridgeStackedRoofSyntax DotWilkenBridgeStackedRoofGeometry
open DotWilkenBridgeVariableRoofSyntax DotWilkenBridgeVariableRoofGeometry DotWilkenBridgeRootedRoofSeed
open DotWilkenBridgePromotedTail (bare_tail_ex)
open DotWilkenBridgeFirstSuccessorCycleExact (G_zero_eq_tau first_successor_cycle_before_native_restart
  tau_le_any_earlier_exact_cycle)
open DotWilkenBridgeTernaryCutoffExact (ternary_is_least_native_tail)
open DotWilkenBridgePureLimitTail (unmarked_tail_limit_gate)
open DotWilkenBridgeLeastPureTail (Tail4 least_tail_absolute_value_at_first_host)
open DotWilkenBridgeCycleSeedIteration (seed_at_initial_cycle)
open AnswerCoreFirstChainThreshold
open Wilken2021 (one_lt_of_eps)
open private omega_point from LogicUnity.CrossRepo.DotWilkenBridgeFiniteCycleIteration
noncomputable section
set_option maxHeartbeats 3200000

structure Anchor (R : Rows) (i : O) where
  pred : RoofPredicate
  ex : ∀ R, Ex R (pred R)
  moves : Transports pred
  bare : ∀ R x e,pred R x e→WeakBare R x e
  before : G i<FirstChartBeyondCycle R
  ordinary : OnlyOrdinaryBelow R (G i)
  least : ∀ u e,e<FirstChartBeyondCycle R→Head pred R u e→G i<e
  actual : ∃ e≤lhVal (G i),Head pred R 0 e
  seed : CappedCycleSeed R i

def BareFour (R : Rows) (x e : O) : Prop := ∃ y z,Tail4 R x y z e

-- Include the connected roof explicitly so transport is valid even in raw row structures.
def ConnectedFour (R : Rows) (x e : O) : Prop := BareFour R x e ∧ R 1 x e

theorem connected_four_weak_bare {R : Rows} {x e : O} (H : ConnectedFour R x e) :
    WeakBare R x e := by
  obtain ⟨⟨y,z,T⟩,R1⟩ := H
  exact ⟨y,z,e,T,le_rfl,R1⟩

theorem connected_four_ex (R : Rows) : Ex R (ConnectedFour R) :=
  bare_tail_ex.guard (by decide)

theorem connected_four_moves : Transports ConnectedFour := by
  rintro R x e f ⟨⟨y,z,⟨X,Y,Z,R1,R2,R3⟩⟩,RE⟩ F Row
  exact ⟨⟨f y,f z,F x y le_rfl X (Y.trans Z).le,F y z X.le Y Z.le,
    F z e (X.trans Y).le Z le_rfl,
    (Row x y le_rfl X.le (Y.trans Z).le).2 R1,
    (Row x z le_rfl (X.trans Y).le Z.le).2 R2,
    (Row y e X.le (Y.trans Z).le le_rfl).1 R3⟩,
    (Row x e le_rfl (X.trans (Y.trans Z)).le le_rfl).1 RE⟩

theorem initial_anchor {R : Rows} (hR : presents (·≤2) false R) : Nonempty (Anchor R 0) := by
  obtain ⟨S⟩ := seed_at_initial_cycle hR
  let Cap : CappedCycleSeed R 0 := ⟨S.lang,S.key,S.level,
    (fun i u e _ H b B=>S.rank i u e H b B),S.transport,S.witness⟩
  have B := (G_normal.strictMono zero_lt_one).trans (first_successor_cycle_before_native_restart hR)
  have A0 := ordinary_exact_cycle_of_before_restart hR B
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  obtain ⟨a1,ai⟩ := admissible_epsilon A0.2.1
  have MU : idx (G 0)≤muVal R (G 0) := (idx_power A0.2.1).trans_le A0.2.2.ge
  obtain ⟨i,I,y,z,s,X,Y,Z,R1,R2,R3,Bar⟩ :=
    (unmarked_tail_limit_gate hR aA A0.2.1).1 MU
  have Q := (mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨i,I,Bar⟩
  let v := nuVal R (G 0) i
  have VP : 0<v := a1.pos.trans_le ((le_kappaVal hR aA).trans
    (nuVal_mem_nuSet hR a1 aA ai I).1.1)
  have Actual : ∃ e≤lhVal (G 0),Head ConnectedFour R 0 e :=
    ⟨s,Q.2,v,VP,⟨y,z,X,Y,Z,R1,R2,R3⟩,(laws hR).trans (rows2_rows1 hR R1) R3⟩
  have Only : OnlyOrdinaryBelow R (G 0) := by
    intro a L aH E M
    exact (L.not_ge (G_zero_eq_tau.trans_le (tau_le_any_earlier_exact_cycle hR aH E M))).elim
  have Least : ∀ u e,e<FirstChartBeyondCycle R→Head ConnectedFour R u e→G 0<e := by
    rintro u e _ ⟨x,U,⟨y,z,T⟩,R1⟩
    obtain ⟨a,J,_,_,K⟩ := least_tail_absolute_value_at_first_host hR
    have Q := ternary_is_least_native_tail hR
    have Eq := (J.2 Q.1).antisymm (Q.2 J.1)
    obtain ⟨a1,ai⟩ := admissible_epsilon J.1.2.1
    have AP : a≤a*a^ω := by
      conv_lhs => rw [←mul_one a]
      exact (isNormal_mul_right a1.pos).monotone (one_le_iff_pos.2 (opow_pos _ a1.pos))
    exact (G_zero_eq_tau.trans Eq.symm).trans_lt
      ((AP.trans (le_self_add)).trans_lt ((lt_add_one _).trans_le (K.2 ⟨x,y,z,T⟩)))
  exact ⟨⟨ConnectedFour,connected_four_ex,connected_four_moves,fun _ _ _=>connected_four_weak_bare,
    B,Only,Least,Actual,Cap⟩⟩

def stepPower (k : Nat) : O := (ω:O)^((k+1:Nat):O)

theorem stepPower_pos (k : Nat) : 0<stepPower k := opow_pos _ omega0_pos

theorem step_power_room_frame_cell {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (k : Nat) (S : Anchor R i) (A : stepPower k∣i)
    (C : OnlyOrdinaryBelow R (G (i+stepPower k))) :
    RootedHeadCell R (Frame k S.pred) (i+stepPower k) := by
  intro u e EB H
  obtain ⟨a,AE,AC,RM,⟨x,y,U,Y,R2,Cell⟩,p,PA,PP⟩ :=
    long_frame_normalizes_to_donor_with_earlier_inner hR S.moves S.bare EB H
  have IA := (S.least 0 p (PA.trans AC.1) PP).trans PA
  have T : G (i+stepPower k)≤a := le_of_not_gt fun L=>by
    have AH := AC.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
    obtain ⟨j,J⟩ := C a L AH AC.2.1 AC.2.2
    have B : G j<FirstChartBeyondCycle R := J.trans_lt AC.1
    have K : OnlyOrdinaryBelow R (G j) :=
      fun b U BH E M=>C b ((U.trans_eq J).trans L) BH E M
    have U : Room R (G j) (((k+1)+1:Nat):O) := by
      rw [J]
      exact RM
    have DV := (native_room_on_ordinary_at_no_extra_frontier hR B K (k+1)).1 U
    have DJ : stepPower k∣j := (DV.resolve_left (by omega)).2
    have IJ := G_normal.strictMono.lt_iff_lt.1 (IA.trans_eq J.symm)
    exact L.not_ge (J ▸ G_normal.monotone (aligned_room_next_index (stepPower_pos k) A DJ IJ))
  exact ⟨x,y,a,U,Y,T,R2,Cell⟩

theorem finish_aligned_power_step {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (k : Nat) (S : Anchor R i) (A : stepPower k∣i)
    (B : G (i+stepPower k)<FirstChartBeyondCycle R)
    (C : OnlyOrdinaryBelow R (G (i+stepPower k))) {F : Nat→O}
    (Flt : ∀ n,F n < i+stepPower k)
    (Cof : ∀ b<G (i+stepPower k),∃ n,b<G (F n))
    (Seeds : ∀ n,CappedCycleSeed R (F n)) :
    Nonempty (Anchor R (i+stepPower k)) := by
  let t := i+stepPower k
  let a := G t
  have PC := room_at_next_aligned_power_frontier hR (k+1) A B C
  have AC := ordinary_exact_cycle_of_before_restart hR B
  obtain ⟨e,EV,H⟩ := S.actual
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le (G_eps t)
  have EA := EV.trans_lt ((lhVal_lt_kappaVal_of_lt hR
    (G_normal.strictMono (lt_add_of_pos_right i (stepPower_pos k))) aA).trans_eq K)
  have Proper (R : Rows) (x e : O) (T : S.pred R x e) := weak_bare_lt (S.bare R x e T)
  have PC2 : Room R (G t) ((k+2:Nat):O) := by
    have J : (k+1)+1=k+2 := by omega
    simpa only [t,stepPower,J] using PC
  have Occ := head_promotes_into_finite_room hR (k:=k) S.ex Proper S.moves AC PC2 EA H
  have W : ∃ e≤lhVal (G t),Head (Frame k S.pred) R 0 e := ⟨_,PC2.2,Occ⟩
  have P := step_power_room_frame_cell hR k S A C
  have X (R : Rows) : Ex R (Frame k S.pred R) :=
    variable_frame_ex k (rooted_head_ex (S.ex R) (fun x e T=>(Proper R x e T).le))
  have Tr : Transports (Frame k S.pred) := frame_transports k S.moves (fun R x e H=>(Proper R x e H).le)
  have L (R : Rows) (x e : O) (T : Frame k S.pred R x e) :=
    weak_bare_lt (frame_weak_bare T)
  obtain ⟨Seed⟩ := capped_rooted_seed hR B P X L Tr Flt Cof Seeds W
  refine ⟨⟨Frame k S.pred,X,Tr,fun _ _ _=>frame_weak_bare,B,C,?_,W,Seed⟩⟩
  intro u e E H
  obtain ⟨x,y,b,U,Y,AB,_,CL⟩ := P u e E H
  exact AB.trans_lt ((le_add_self.trans CL.1).trans_lt Y)

#print axioms initial_anchor
#print axioms step_power_room_frame_cell
#print axioms finish_aligned_power_step
end
end LogicUnity.CrossRepo.DotWilkenBridgeAlignedRootedSeeds
