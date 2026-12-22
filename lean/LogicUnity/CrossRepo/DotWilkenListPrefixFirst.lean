import LogicUnity.CrossRepo.DotWilkenListPrefixFirstRead
import LogicUnity.CrossRepo.DotWilkenLeadingWordRealize

namespace LogicUnity.CrossRepo.DotWilkenListPrefixFirst
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaIndex (laws)
open RnCarlsonIncompressible RnCarlsonRow2Recurrence RnKappaRecursion
open DotWilkenHeight AnswerCoreFirstChainThreshold
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
open DotWilkenCompositeCoefficientWord DotWilkenCompositeCoefficientSupport
open DotWilkenBridgeNativeCellFold (bar_bounds)
open DotWilkenLeadingWordPattern DotWilkenLeadingWordRead DotWilkenLeadingWordRealize
open DotWilkenMixedLeadingGeometry DotWilkenMixedLeadingCell
open DotWilkenBridgeDiagonalCapRaw (diagonalExp)
open DotWilkenAckermannEndpointRaw (DoubleGrid ackExp double_grid_read diagonal_before_ack_exp)
open DotWilkenAckermannEndpointExact (ackQ)
open DotWilkenQuaternaryCubeLocation (high_iff_cube_host)
open DotWilkenBridgeUniformRestartCore (phaseIndex)
open WilkenLocation (CarryChain chain_support chain_grid chain_in_bar edge edge_one)
open RnSerialCalibration (rows2_rows1)
noncomputable section
set_option maxHeartbeats 8000000


open DotWilkenListPrefixFirstRead DotWilkenListPrefixFirstRealize
open DotWilkenShiftedDegreeRaw DotWilkenShiftedDegreeCell DotWilkenShiftedDegreeWord
open DotWilkenDegreeExhaustDetector (initial_two_steps)
open DotWilkenFiniteDegreeGrid DotWilkenDegreeExhaustDigits
open DotWilkenLimitInnerFan (InnerFan)
open DotWilkenQuinaryVertexRead (factor_two)
def InitialPrefix (R : Rows) (d : ℕ) (w : List Tag) (x j t : O) : Prop :=
  ∃ s,x < s ∧ CarryChain R x 0 s ∧ ShiftRead R d x w s j t ∧ R 1 x t

theorem initial_prefix_bounds {R : Rows} {d : ℕ} {w : List Tag} {x j t : O}
    (N : w≠[]) (H : InitialPrefix R d w x j t) : x < j ∧ j ≤ t ∧ R 2 x j ∧ R 1 x t := by
  obtain ⟨s,S,_,P,R⟩ := H
  obtain ⟨J,T,X⟩ := shift_read_bounds N P
  exact ⟨S.trans J,T,X,R⟩

theorem initial_prefix_support {R : Rows} {d : ℕ} {w : List Tag} {x j t : O}
    (N : w≠[]) (H : InitialPrefix R d w x j t) :
    ∃ U : Finset O,x∈U ∧ j∈U ∧ t∈U ∧ (∀ y∈U,x ≤ y ∧ y ≤ t) ∧
      ∀ f : O→O,IsCovering R U f→InitialPrefix R d w (f x) (f j) (f t) := by
  obtain ⟨s,S,C,P,Rroot⟩ := H
  obtain ⟨SJ,JT,_⟩ := shift_read_bounds N P
  obtain ⟨U,X,US,J,T,B,F⟩ := shift_read_support S.le (S.trans SJ).le P
  obtain ⟨V,_,_,D,G⟩ := chain_support C
  have i {y} (H : y∈U) : y∈U∪V := Finset.mem_union_left _ H
  have k {y} (H : y∈V) : y∈U∪V := Finset.mem_union_right _ H
  refine ⟨U∪V,i X,i J,i T,?_,?_⟩
  · intro y Y; rcases Finset.mem_union.1 Y with Y|Y
    · exact B _ Y
    · exact ⟨(D _ Y).1,(D _ Y).2.trans (SJ.le.trans JT)⟩
  · intro f Q
    exact ⟨f s,Q.1 _ (i X) _ (i US) S,G f (cover_restrict Q (fun _ Y=>k Y)),
      F f (cover_restrict Q (fun _ Y=>i Y)),Q.2.1 _ (i X) _ (i T) Rroot⟩

theorem initial_prefix_actual {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k ξ q : O} {d : ℕ} (DT : 2 ≤ d) (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (KA : k < a)
    (Q : ξ ≤ muVal R a) (B : q∈blockJBar R a ξ) (H : shiftCellTop R a ξ 0 d k ≤ q)
    {u : Tag} {w : List Tag} (T : wordValue (u::w)=k)
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0 < y ∧ y ≤ lhVal t.1) :
    InitialPrefix R d (u::w) (nuVal R a ξ) (shiftCellLast R a ξ 0 d k) q := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  let s := v+a*(edge a 1+1)
  let b := (ω:O)^u.1
  have BP : 0 < b := opow_pos _ omega0_pos
  have BC : b ≤ k := le_self_add.trans_eq T
  have Kp : 0 < k := BP.trans_le BC
  have DP : 0 < d := (by decide : 0 < 2).trans_le DT
  have A0 : edge a 1+1 < ackExp a := by
    rw [edge_one]
    have L := head_limit E (one_pos : (0:O) < 1)
    rw [headExp,mul_one] at L
    exact L.add_one_lt (diagonal_before_ack_exp E)
  have FD : ackExp a ≤ degreeFactor a d := (factor_two E).symm.trans_le (degree_factor_mono E DT)
  have Up : s < shiftCellStart R a ξ 0 d b := by
    apply (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono _)
    have X : degreeFactor a d ≤ shiftedExp a 0 d b := by
      rw [shiftedExp,zero_add]
      exact (mul_one _).symm.trans_le (mul_le_mul_right (one_le_iff_pos.2 BP) _)
    exact A0.trans_le (FD.trans X)
  have S0 : v < s := lt_add_of_pos_right _ (mul_pos a1.pos (lt_add_one _).bot_lt)
  have Head : shiftCellStart R a ξ 0 d b ≤ shiftCellTop R a ξ 0 d k := by
    have N : IsNormal (shiftedExp a 0 d) := (isNormal_add_right _).comp (isNormal_mul_right (degree_factor_pos a d))
    exact (((add_le_add_iff_left _).2 (mul_le_mul_right (N.monotone BC) a)).trans
      ((add_le_add_iff_left _).2 (mul_le_mul_right le_self_add a))).trans le_self_add
  have SBar : s∈blockJBar R a ξ := bar_bounds B S0.le (Up.le.trans (Head.trans H))
  have C := chain_in_bar hR AH E Q 0 SBar
  have EBar : shiftCellTop R a ξ 0 d k∈blockJBar R a ξ :=
    bar_bounds B (le_self_add.trans le_self_add) H
  have T' : (0:O)+wordValue (u::w)=k := by rwa [zero_add]
  have Up' : s < shiftCellStart R a ξ 0 d (0+b) := by rwa [zero_add]
  have Read := initial_word_realize hR AH E DP KA Q EBar T' Up' Seeds
  exact ⟨s,S0,C,shift_read_extend Read H,bar_rowone hR a1 AA ai Q B⟩


theorem initial_prefix_threshold {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k ξ j q : O} {N d : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (DT : 2 ≤ d) (DN : d ≤ N) (Ceil : shiftedExp a 0 d (k+1) ≤ degreeFactor a (N+1))
    (Cut : phaseIndex a 0 ≤ muVal R a) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    {w : List Tag} (N0 : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ t∈w,t.1 < a) (WC : wordValue w=k) (KP : 0 < k) (KA : k < a)
    (H : InitialPrefix R d w (nuVal R a ξ) j q) :
    (ω:O)^shiftedExp a 0 d k ≤ muVal R a ∧
    (muVal R a < (ω:O)^shiftedExp a 0 d (k+1)→shiftCellLast R a ξ 0 d k ≤ j) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨s,S,C,P,Rroot⟩ := H
  have F : ackQ a ≤ muVal R a := by
    cases w with
    | nil => exact (N0 rfl).elim
    | cons v w =>
      obtain ⟨p,u,e,SP,RP,F0,UE,EQ,RE,Seeds,Rest⟩ := P
      obtain ⟨t2,T2,J⟩ := initial_two_steps DT F0
      obtain ⟨t1,T1,J,R2⟩ := J
      obtain ⟨p0,T0,J,R1⟩ := J
      obtain ⟨E0,R0⟩ := J
      subst p0
      have D : DoubleGrid R (nuVal R a ξ) t2 :=
        ⟨⟨s,p,t1,C,SP,T0,T1,R0,R1,(RnKappaIndex.laws hR).between RE
          (T0.trans T1).le (T2.trans UE),rows2_rows1 hR R2⟩,R2⟩
      exact ((high_iff_cube_host hR AH).1 (double_grid_read hR AH E Cut Q D)).2.2
  obtain ⟨j0,Ds,Dj⟩ := chain_grid hR AA E Q C
  have D0 : nuVal R a ξ+a*diagonalExp a ≤ s := by
    rw [K] at Ds
    rw [edge_one] at Dj
    exact ((add_le_add_iff_left _).2 (mul_le_mul_right Dj.le _)).trans_eq Ds.symm
  exact initial_word_threshold hR AH E DT DN KP KA Ceil F Q W N0 Desc Rank Exps WC D0 P

#print axioms initial_prefix_actual
#print axioms initial_prefix_support
#print axioms initial_prefix_threshold
end
end LogicUnity.CrossRepo.DotWilkenListPrefixFirst
