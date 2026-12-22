import LogicUnity.CrossRepo.DotWilkenLeadingOuterRealize

namespace LogicUnity.CrossRepo.DotWilkenLeadingOuterPrefix
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open RnCarlsonIncompressible RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenHeight AnswerCoreFirstChainThreshold
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
open DotWilkenCompositeCoefficientWord DotWilkenCompositeCoefficientSupport
open DotWilkenBridgeUniformRestartCore (phaseIndex)
open DotWilkenBridgeWideTailGeometry
open DotWilkenSuccessorOuterWide
open DotWilkenSuccessorOuterPrefix (wide_read_bounds)
open DotWilkenLeadingWordPattern DotWilkenLeadingWordPrefix
open DotWilkenMixedLeadingGeometry DotWilkenMixedLeadingCell
open DotWilkenLeadingOuterRead DotWilkenLeadingOuterCell DotWilkenLeadingOuterRealize
open DotWilkenLeadingOuterBound (split_mixed_coefficient)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ)
noncomputable section
set_option maxHeartbeats 8000000

def LeadingOuterPrefix (R : Rows) (w z : List Tag) (x j t : O) : Prop :=
  ∃ s,LeadingPrefix R w x s t ∧ WideRead R x z s j t

theorem outer_read_extend {R : Rows} {x s j t z : O} {w : List Tag}
    (H : WideRead R x w s j t) (L : t ≤ z) : WideRead R x w s j z := by
  induction w generalizing s with
  | nil => exact ⟨H.1.trans L,H.2⟩
  | cons u w IH =>
    obtain ⟨p,b,e,SP,PB,BE,ET,RP,RB,RE,Seed,F⟩ := H
    exact ⟨p,b,e,SP,PB,BE,ET.trans L,RP,RB,RE,Seed,F.imp id (fun ⟨N,H⟩=>⟨N,IH H⟩)⟩

theorem leading_outer_bounds {R : Rows} {w z : List Tag} {x j t : O}
    (N : w≠[]) (NZ : z≠[]) (H : LeadingOuterPrefix R w z x j t) :
    x < j ∧ j ≤ t ∧ R 2 x j ∧ R 1 x t := by
  obtain ⟨s,P,Q⟩ := H
  obtain ⟨XS,_,_,RT⟩ := leading_prefix_bounds N P
  obtain ⟨SJ,JT,RJ⟩ := wide_read_bounds NZ Q
  exact ⟨XS.trans SJ,JT,RJ,RT⟩

theorem leading_outer_support {R : Rows} {w z : List Tag} {x j t : O}
    (N : w≠[]) (NZ : z≠[]) (H : LeadingOuterPrefix R w z x j t) :
    ∃ U : Finset O,x∈U ∧ j∈U ∧ t∈U ∧ (∀ y∈U,x ≤ y ∧ y ≤ t) ∧
      ∀ f : O→O,IsCovering R U f→LeadingOuterPrefix R w z (f x) (f j) (f t) := by
  obtain ⟨s,P,Q⟩ := H
  obtain ⟨XS,_,_,RT⟩ := leading_prefix_bounds N P
  obtain ⟨SJ,JT,RJ⟩ := wide_read_bounds NZ Q
  obtain ⟨U,X,S,T,B,M⟩ := leading_prefix_support N P
  obtain ⟨V,_,_,J,_,D,F⟩ := wide_read_support XS.le (XS.trans SJ).le Q
  have i {y} (Y : y∈U) : y∈U∪V := Finset.mem_union_left _ Y
  have k {y} (Y : y∈V) : y∈U∪V := Finset.mem_union_right _ Y
  refine ⟨U∪V,i X,k J,i T,?_,?_⟩
  · intro y Y; rcases Finset.mem_union.1 Y with Y|Y
    · exact B _ Y
    · exact D _ Y
  · intro f H
    exact ⟨f s,M f (cover_restrict H (fun _ Y=>i Y)),F f (cover_restrict H (fun _ Y=>k Y))⟩

theorem mix_lt_next_head {a k c : O} (E : IsEps a) (C : c < a) :
    mixExp a k c < headExp a (k+1) := by
  have ap := (one_lt_of_eps E).pos
  rw [mixExp,headExp,headExp,mul_add_one]
  exact (add_lt_add_iff_left _).2 ((isNormal_mul_right ap).strictMono C)

theorem head_cell_before_outer {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ k c : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (KA : k < a) (CP : 0 < c) :
    leadCellTop R a ξ k < mixedCellStart R a ξ k c := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have R := (lhVal_lt_kappaVal_of_lt hR ((Wilken2021.logend_le_self k).trans_lt KA) AA).trans_eq K
  have ap := (one_lt_of_eps E).pos
  have S : (3:O) < a*c := ((natCast_lt_omega0 3).trans_le (omega0_le_of_opow_self E)).trans_le
    ((mul_one a).symm.trans_le (mul_le_mul_right (one_le_iff_pos.2 CP) a))
  rw [leadCellTop,leadCellLast,mixedCellStart,add_assoc _ (a*_) (lhVal _)]
  apply (add_lt_add_iff_left _).2
  calc
    _ < a*(headExp a k+2)+a := (add_lt_add_iff_left _).2 R
    _ = a*(headExp a k+3) := by rw [←mul_add_one,add_assoc,show (2:O)+1=3 by norm_num]
    _ < _ := (isNormal_mul_right ap).strictMono ((add_lt_add_iff_left _).2 S)

theorem leading_outer_actual {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c ξ q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (KA : k < a) (CA : c < a) (Q : ξ ≤ muVal R a) (B : q∈blockJBar R a ξ)
    (H : mixedCellTop R a ξ k c ≤ q)
    {w z : List Tag} {u v : Tag} (WK : wordValue (u::w)=k) (WC : wordValue (v::z)=c)
    (SK : ∀ t∈u::w,∀ y∈t.2,0 < y ∧ y ≤ lhVal t.1)
    (SC : ∀ t∈v::z,∀ y∈t.2,0 < y ∧ y ≤ lhVal t.1) :
    LeadingOuterPrefix R (u::w) (v::z) (nuVal R a ξ) (mixedOuterNext R a ξ k c) q := by
  have KP : 0 < k := (word_value_nonzero (List.cons_ne_nil _ _)).trans_eq WK
  have CP : 0 < c := (word_value_nonzero (List.cons_ne_nil _ _)).trans_eq WC
  have L : leadCellTop R a ξ k ≤ q := (head_cell_before_outer hR AH E KA CP).le.trans
    ((((add_le_add_iff_left _).2 (mul_le_mul_right (lt_add_one _).le _))).trans (le_self_add.trans H))
  have M : mixedCellTop R a ξ k c∈blockJBar R a ξ :=
    DotWilkenBridgeNativeCellFold.bar_bounds B (le_self_add.trans le_self_add) H
  have R0 := leading_prefix_actual hR AH E KA Q B L WK SK
  have U : leadCellLast R a ξ k < mixedCellStart R a ξ k (0+(ω:O)^v.1) :=
    le_self_add.trans_lt (head_cell_before_outer hR AH E KA ((opow_pos _ omega0_pos).trans_le le_add_self))
  have VC : (0:O)+wordValue (v::z)=c := by rwa [zero_add]
  have R1 := mixed_outer_read_realize hR AH E KP KA CA Q M VC U SC
  exact ⟨_,R0,outer_read_extend R1 H⟩

theorem leading_outer_threshold {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c ξ j q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (Cut : phaseIndex a 0 ≤ muVal R a) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    {w z : List Tag} (N : w≠[]) (NZ : z≠[]) (Desc : descendingWord w) (DZ : descendingWord z)
    (Rank : rankWord R w) (RZ : rankWord R z)
    (Exps : ∀ t∈w,t.1 < a) (EZ : ∀ t∈z,t.1 < a)
    (WK : wordValue w=k) (WZ : wordValue z=c) (K2 : (2:O) ≤ k) (KA : k < a) (CA : c < a)
    (H : LeadingOuterPrefix R w z (nuVal R a ξ) j q) :
    (ω:O)^mixExp a k c ≤ muVal R a ∧
    (muVal R a < (ω:O)^mixExp a k (c+1)→mixedOuterNext R a ξ k c ≤ j) := by
  obtain ⟨s,P,G⟩ := H
  have KP : 0 < k := (by norm_num : (0:O) < 2).trans_le K2
  obtain ⟨Head,Anchor⟩ := leading_prefix_threshold hR AH E Cut Q W N Desc Rank Exps WK KP KA P
  have L : ackExp a+1 < headExp a k := by
    have S : (1:O) < ackExp a := (one_lt_of_eps E).trans_le
      ((mul_one a).symm.trans_le (mul_le_mul_right (one_lt_of_eps E).le a))
    exact ((add_lt_add_iff_left _).2 S).trans_le
      ((Ordinal.mul_two (ackExp a)).symm.trans_le (mul_le_mul_right K2 _))
  have Low : ackQ a ≤ muVal R a := ((isNormal_opow one_lt_omega0).strictMono L).le.trans Head
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have Read {b : O} (B : b < a) (Sm : muVal R a < (ω:O)^mixExp a k b) :
      mixedOuterNext R a ξ k c ≤ j ∧ R 2 (nuVal R a ξ) j ∧ j ≤ q ∧ c < b := by
    have A := Anchor (Sm.trans ((isNormal_opow one_lt_omega0).strictMono (mix_lt_next_head E B)))
    have S : nuVal R a ξ+a*mixExp a k 0 ≤ s := by
      rw [mixExp,mul_zero,add_zero]
      exact (((add_le_add_iff_left _).2 (mul_le_mul_right le_self_add _))).trans A
    exact mixed_outer_read_last_grid hR AH E K2 KA B Low Head Sm Q W NZ DZ RZ EZ
      (show (0:O)+wordValue z=c by rwa [zero_add]) (fun _ _=>dvd_zero _) A S G
  constructor
  · by_contra! Sm
    exact (lt_irrefl c) (Read CA Sm).2.2.2
  · intro Sm
    exact (Read (Lim.add_one_lt CA) Sm).1

#print axioms leading_outer_support
#print axioms leading_outer_actual
#print axioms leading_outer_threshold
end
end LogicUnity.CrossRepo.DotWilkenLeadingOuterPrefix
