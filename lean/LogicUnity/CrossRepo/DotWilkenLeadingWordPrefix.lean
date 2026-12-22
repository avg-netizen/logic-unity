import LogicUnity.CrossRepo.DotWilkenLeadingWordRealize

namespace LogicUnity.CrossRepo.DotWilkenLeadingWordPrefix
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

def LeadingPrefix (R : Rows) (w : List Tag) (x j t : O) : Prop :=
  ∃ s,x < s ∧ CarryChain R x 0 s ∧ LeadingRead R x w s j t ∧ R 1 x t

theorem leading_read_extend {R : Rows} {x s j t z : O} {w : List Tag}
    (H : LeadingRead R x w s j t) (L : t ≤ z) : LeadingRead R x w s j z := by
  induction w generalizing s with
  | nil => exact ⟨H.1.trans L,H.2⟩
  | cons u w IH =>
    obtain ⟨p,b,c,e,SP,PB,BC,CE,ET,RP,RB,RC,RE,Seed,F⟩ := H
    exact ⟨p,b,c,e,SP,PB,BC,CE,ET.trans L,RP,RB,RC,RE,Seed,
      F.imp id (fun ⟨N,H⟩=>⟨N,IH H⟩)⟩

theorem leading_prefix_bounds {R : Rows} {w : List Tag} {x j t : O}
    (N : w≠[]) (H : LeadingPrefix R w x j t) : x < j ∧ j ≤ t ∧ R 2 x j ∧ R 1 x t := by
  obtain ⟨s,S,_,P,R⟩ := H
  obtain ⟨J,T,X⟩ := leading_read_bounds N P
  exact ⟨S.trans J,T,X,R⟩

theorem leading_prefix_support {R : Rows} {w : List Tag} {x j t : O}
    (N : w≠[]) (H : LeadingPrefix R w x j t) :
    ∃ U : Finset O,x∈U ∧ j∈U ∧ t∈U ∧ (∀ y∈U,x ≤ y ∧ y ≤ t) ∧
      ∀ f : O→O,IsCovering R U f→LeadingPrefix R w (f x) (f j) (f t) := by
  obtain ⟨s,S,C,P,Rroot⟩ := H
  obtain ⟨SJ,JT,_⟩ := leading_read_bounds N P
  obtain ⟨U,X,US,J,T,B,F⟩ := leading_read_support S.le (S.trans SJ).le P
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

theorem leading_prefix_actual {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k ξ q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (KA : k < a)
    (Q : ξ ≤ muVal R a) (B : q∈blockJBar R a ξ) (H : leadCellTop R a ξ k ≤ q)
    {u : Tag} {w : List Tag} (T : wordValue (u::w)=k)
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0 < y ∧ y ≤ lhVal t.1) :
    LeadingPrefix R (u::w) (nuVal R a ξ) (leadCellLast R a ξ k) q := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  let s := v+a*(edge a 1+1)
  let b := (ω:O)^u.1
  have BP : 0 < b := opow_pos _ omega0_pos
  have BC : b ≤ k := le_self_add.trans_eq T
  have Kp : 0 < k := BP.trans_le BC
  have A0 : edge a 1+1 < ackExp a := by
    rw [edge_one]
    have L := head_limit E (one_pos : (0:O) < 1)
    rw [headExp,mul_one] at L
    exact L.add_one_lt (diagonal_before_ack_exp E)
  have Up : s < leadCellStart R a ξ b :=
    (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (A0.trans_le (head_above BP)))
  have S0 : v < s := lt_add_of_pos_right _ (mul_pos a1.pos (lt_add_one _).bot_lt)
  have Head : leadCellStart R a ξ b ≤ leadCellTop R a ξ k := by
    have N : IsNormal (headExp a) := isNormal_mul_right (mul_pos a1.pos a1.pos)
    exact (((add_le_add_iff_left _).2 (mul_le_mul_right (N.monotone BC) a)).trans
      ((add_le_add_iff_left _).2 (mul_le_mul_right le_self_add a))).trans le_self_add
  have SBar : s∈blockJBar R a ξ := bar_bounds B S0.le (Up.le.trans (Head.trans H))
  have C := chain_in_bar hR AH E Q 0 SBar
  have EBar : leadCellTop R a ξ k∈blockJBar R a ξ :=
    bar_bounds B (le_self_add.trans le_self_add) H
  have T' : (0:O)+wordValue (u::w)=k := by rwa [zero_add]
  have Up' : s < leadCellStart R a ξ (0+b) := by rwa [zero_add]
  have Read := leading_read_realize hR AH E KA Q EBar T' Up' Seeds
  exact ⟨s,S0,C,leading_read_extend Read H,bar_rowone hR a1 AA ai Q B⟩

theorem leading_prefix_threshold {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k ξ j q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (Cut : phaseIndex a 0 ≤ muVal R a) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    {w : List Tag} (N : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ t∈w,t.1 < a) (WC : wordValue w=k) (KP : 0 < k) (KA : k < a)
    (H : LeadingPrefix R w (nuVal R a ξ) j q) :
    (ω:O)^headExp a k ≤ muVal R a ∧
    (muVal R a < (ω:O)^headExp a (k+1)→leadCellLast R a ξ k ≤ j) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨s,S,C,P,Rroot⟩ := H
  have F : ackQ a ≤ muVal R a := by
    cases w with
    | nil => exact (N rfl).elim
    | cons v w =>
      obtain ⟨b,c,d,e,SB,BC,CD,DE,EQ,RB,RC,RD,RE,Seed,T⟩ := P
      have D : DoubleGrid R (nuVal R a ξ) d := ⟨⟨s,b,c,C,SB,BC,CD,RB,RC,
        (laws hR).between RE (BC.trans CD).le DE,rows2_rows1 hR RD⟩,RD⟩
      exact ((high_iff_cube_host hR AH).1 (double_grid_read hR AH E Cut Q D)).2.2
  obtain ⟨δ,Ds,Dδ⟩ := chain_grid hR AA E Q C
  have D0 : nuVal R a ξ+a*diagonalExp a ≤ s := by
    rw [K] at Ds
    rw [edge_one] at Dδ
    exact ((add_le_add_iff_left _).2 (mul_le_mul_right Dδ.le _)).trans_eq Ds.symm
  have Lim := NativeMuFirstLevel.eps_limit E a1.pos
  have S0 : nuVal R a ξ+a*headExp a 0 ≤ s := by rw [headExp,mul_zero,mul_zero,add_zero]; exact S.le
  have Read {b : O} (B2 : (2:O) ≤ b) (BA : b < a) (Sm : muVal R a < (ω:O)^headExp a b) :=
    leading_read_last_grid hR AH E B2 BA F Sm Q W N Desc Rank Exps
      (show (0:O)+wordValue w=k by rwa [zero_add]) (fun _ _=>dvd_zero _) D0 S0 P
  constructor
  · by_contra! Small
    rcases (one_le_iff_pos.2 KP).lt_or_eq with LT|Eq
    · exact (lt_irrefl k) (Read (by rw [show (2:O)=1+1 by norm_num]; exact add_one_le_of_lt LT) KA Small).2.2.2
    · rw [←Eq,headExp,mul_one] at Small
      exact Small.not_ge (((isNormal_opow one_lt_omega0).monotone le_self_add).trans F)
  · intro Small
    exact (Read (by
      rw [show (2:O)=1+1 by norm_num]
      exact add_le_add_left (one_le_iff_pos.2 KP) 1) (Lim.add_one_lt KA) Small).1

#print axioms leading_prefix_actual
#print axioms leading_prefix_support
#print axioms leading_prefix_threshold
end
end LogicUnity.CrossRepo.DotWilkenLeadingWordPrefix
