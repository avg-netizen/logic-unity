import LogicUnity.CrossRepo.DotWilkenCubeInnerGeometry
import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeTransfer

/-! Closed room and linked finite-chart transfer for arbitrary cube-inner modes. -/
namespace LogicUnity.CrossRepo.DotWilkenCubeInnerRooms
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaIndex (laws)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence RnCarlsonIncompressible
open AnswerCoreFirstChainThreshold
open NativeMuFirstLevel
open DotWilkenCubeInnerGeometry
open DotWilkenQuaternaryIntervalRepair (cubeMode cubeGrid)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ)
open DotWilkenQuaternaryCubeTransfer (LinkedCut linked_room_diagram_copy)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open WilkenLocation (modeExp modeExp_lt)
open DotWilkenArbitraryBandCaps (logend_pos_of_limit)
open private one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
noncomputable section
set_option maxHeartbeats 6000000

theorem cube_mode_zero (a : O) : cubeMode a 0=ackQ a := by
  rw [cubeMode,ackQ,modeExp,if_pos omega0_pos,zero_add]

theorem cubeMode_strict (a : O) : StrictMono (cubeMode a) := by
  intro x y H
  rw [cubeMode,cubeMode,←one_add_eq_modeExp,←one_add_eq_modeExp]
  exact (isNormal_opow one_lt_omega0).strictMono
    ((add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 H))

theorem cubeMode_next {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (B : a≤nativeChainIndex 1) (E : IsEps a) :
    cubeMode a (δ+1)≤muVal R a ↔ cubeMode a δ<muVal R a := by
  refine ⟨((cubeMode_strict a) (lt_add_one δ)).trans_le,?_⟩
  intro H
  obtain ⟨e,_,M⟩ := muVal_exists_opow hR (B.trans_lt (nativeChainIndex_lt_A 1)) E
  let Q := (isNormal_opow one_lt_omega0).strictMono
  have J : ackExp a+modeExp δ<e := Q.lt_iff_lt.1 (H.trans_eq M)
  have Z : modeExp (δ+1)=modeExp δ+1 := by
    simp only [←one_add_eq_modeExp,add_assoc]
  rw [cubeMode,Z,←add_assoc,M]
  exact Q.monotone (add_one_le_of_lt J)

theorem cube_inner_endpoint {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a)
    (Q : cubeMode a δ<muVal R a) :
    cubeCrest R a δ+a=nuVal R a (cubeMode a δ+1) := by
  have V := nuWidth_endpoint hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E Q
  rw [cube_inner_width hR AH E D Q,←add_assoc] at V
  exact V

theorem cube_inner_room_of_strict {R : Rows} (hR : presents (·≤2) false R)
    {a δ r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a)
    (Q : cubeMode a δ<muVal R a) (W : r<a) : CInnerRoom R a δ r := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have B := cube_inner_endpoint hR AH E D Q
  have N := nuVal_mem_nuSet hR a1 (AH.trans_lt (nativeChainIndex_lt_A 1)) ai (add_one_le_of_lt Q)
  exact ⟨W,(((add_lt_add_iff_left _).2 W).trans_eq B).le.trans N.1.2⟩

theorem cube_inner_room_bar {R : Rows} (hR : presents (·≤2) false R)
    {a δ r p : O} (H : CInnerHost R δ a) (W : CInnerRoom R a δ r)
    (L : nuVal R a (cubeMode a δ)≤p) (U : p≤cubeCrest R a δ+r) :
    p∈blockJBar R a (cubeMode a δ) := by
  obtain ⟨D,AH,E,Q⟩ := H
  unfold blockJBar
  rcases Q.lt_or_eq with F|F
  · rw [if_pos F]
    exact ⟨L,(U.trans_lt ((add_lt_add_iff_left _).2 W.1)).trans_eq (cube_inner_endpoint hR AH E D F)⟩
  · rw [if_neg F.not_lt]
    exact ⟨L,U.trans W.2⟩

theorem cube_inner_room_baseline {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (H : CInnerHost R δ a) : CInnerRoom R a δ (lhVal (logend δ)) := by
  obtain ⟨D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have La := (Wilken2021.logend_le_self δ).trans_lt D
  have LR := (lhVal_lt_kappaVal_of_lt hR La AA).trans_eq K
  refine ⟨LR,?_⟩
  rcases Q.lt_or_eq with S|S
  · exact (cube_inner_room_of_strict hR AH E D S LR).2
  obtain ⟨r,RA,W⟩ := cube_inner_terminal hR AH E D S.symm
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨d,rfl⟩|L
  · rw [show logend (0:O)=0 by simp [logend],lhVal_zero,add_zero,W]
    exact le_self_add
  · rw [Order.succ_eq_add_one,Wilken2021.logend_add_one,lhVal_zero,add_zero]
    rw [W,Order.succ_eq_add_one]
    exact le_self_add
  let e := ackExp a+δ
  let v := nuVal R a (cubeMode a δ)
  let p := cubeCrest R a δ
  let z := logend δ
  have X : p=v+a*e := by
    change cubeCrest R a δ=v+a*e
    rw [cubeCrest,cubeGrid,add_assoc (ackExp a),two_add_of_omega_le (omega0_le_of_isSuccLimit L)]
  have Y := (cube_limit_cell hR AH E D L S.symm).1
  change liftChart R a v (a*e+z)≤lhVal a at Y
  rw [lift_mul_add La,K,←X] at Y
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have Ba : p+kappaVal R z∈blockJBar R a (cubeMode a δ) := by
    rw [blockJBar,if_neg S.not_lt]
    exact ⟨le_self_add.trans le_self_add,Y⟩
  have Div : a∣p := by
    rw [X]
    exact dvd_add ((congrArg (fun k : O=>k∣v) K).mp V.2.1) (dvd_mul_right _ _)
  have Rt : R 1 (p+kappaVal R z) (p+lhVal z) := by
    obtain ⟨i,PI⟩ := Div
    rw [PI]
    have Z := logend_pos_of_limit L
    simpa only [K] using (smallInterval_recurrence hR a1 AA ai i _ _
      (Z.trans_le (le_kappaVal hR (La.trans AA))) (kappaVal_le_lhVal hR (La.trans AA))
      (LR.le.trans_eq K.symm)).1.2 (kappaVal_spec hR (La.trans AA)).2.1.1
  have X0 := (laws hR).between (kappaVal_spec hR AA).2.1.1 V.1.1 V.1.2
  exact (kappaVal_spec hR AA).2.1.2 ((laws hR).trans X0
    ((laws hR).trans (bar_rowone hR a1 AA ai Q Ba) Rt))

theorem cube_inner_all_room_iff {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (H : CInnerHost R δ a) :
    cubeMode a δ<muVal R a ↔ ∀ r<a,CInnerRoom R a δ r := by
  obtain ⟨D,AH,E,Q⟩ := H
  refine ⟨fun T _ W=>cube_inner_room_of_strict hR AH E D T W,?_⟩
  intro F
  rcases Q.lt_or_eq with T|T
  · exact T
  obtain ⟨r,R,W⟩ := cube_inner_terminal hR AH E D T.symm
  have S := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt R
  exact ((lt_add_one r).not_ge ((add_le_add_iff_left _).1 ((F (r+1) S).2.trans_eq W))).elim

def cubeInnerOffset (a δ r : O) : O := cubeGrid a δ+r

theorem cube_inner_linked_cut {R : Rows} (hR : presents (·≤2) false R)
    {a δ r : O} (H : CInnerHost R δ a) (W : CInnerRoom R a δ r) :
    LinkedCut R a (cubeMode a δ) (cubeInnerOffset a δ r) :=
  ⟨H.2.2.2,cube_inner_room_bar hR H W le_self_add (by rw [cubeInnerOffset,cubeCrest,add_assoc])⟩

theorem cube_inner_room_diagram_copy {R : Rows} (hR : presents (·≤2) false R)
    {a δ r0 : O} (H : CInnerHost R δ a) (W : CInnerRoom R a δ r0)
    (S : ∀ z<a,∃ b,z<b ∧ b<a ∧ CInnerHost R δ b ∧ CInnerRoom R b δ r0)
    (Y : Finset O) (B : ∀ y∈Y,a≤y ∧ y≤cubeCrest R a δ+r0) :
    ∃ b<a,∃ f : O→O,IsIsoOn R Y f ∧ ∀ y∈Y,kappaVal R b≤f y ∧ f y≤lhVal b := by
  obtain ⟨D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have N := nextEps_isEps a
  have L := lt_nextEps a
  have Two : (2:O)<a := (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)
  have Weight : max r0 (max (2:O) (modeExp δ))<a := max_lt W.1 (max_lt Two (modeExp_lt E D))
  have G : ackExp a<nextEps a := (epsMult₁₉ N).1 L L
  have P : cubeMode a δ<nextEps a :=
    ((isNormal_opow one_lt_omega0).strictMono ((principal_of_eps N) G ((modeExp_lt E D).trans L))).trans_eq N
  have X : cubeInnerOffset a δ r0<nextEps a :=
    (principal_of_eps N) ((epsMult₁₉ N).1 L
      ((principal_of_eps N) ((principal_of_eps N) G (Two.trans L)) (D.trans L))) (W.1.trans L)
  refine linked_room_diagram_copy hR AA E K (fun b=>cubeMode b δ) (fun b=>cubeInnerOffset b δ r0)
    (cube_inner_linked_cut hR ⟨D,AH,E,Q⟩ W) P X Weight ?_ ?_ Y
    (by intro y Y; simpa only [cubeInnerOffset,cubeCrest,add_assoc] using B y Y)
  · intro b BA W B
    let SetUp : Setup a b b := ⟨E,B,B,BA.le,le_rfl⟩
    have T : (2:O)<b := ((le_max_left (2:O) (modeExp δ)).trans (le_max_right r0 _)).trans_lt W
    have U : modeExp δ<b := ((le_max_right (2:O) (modeExp δ)).trans (le_max_right r0 _)).trans_lt W
    have R : r0<b := (le_max_left _ (max (2:O) (modeExp δ))).trans_lt W
    have Db : δ<b := (by unfold modeExp; split <;> first | exact (lt_add_one _).le | exact le_rfl : δ≤modeExp δ).trans_lt U
    have C : Linked a b b (ackExp a) (ackExp b) := linked_mul_mark SetUp linked_mark
    exact ⟨linked_opow SetUp (linked_add SetUp C (linked_const U)),linked_add SetUp
      (linked_mul_mark SetUp (linked_add SetUp (linked_add SetUp C (linked_const T)) (linked_const Db))) (linked_const R)⟩
  · intro z Z
    obtain ⟨b,Zb,BA,HB,WB⟩ := S z Z
    exact ⟨b,Zb,BA,HB.2.2.1,
      HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR HB.2.1 HB.2.2.1,
      cube_inner_linked_cut hR HB WB⟩

#print axioms cube_inner_room_baseline
#print axioms cube_inner_all_room_iff
#print axioms cube_inner_room_diagram_copy
end
end LogicUnity.CrossRepo.DotWilkenCubeInnerRooms

