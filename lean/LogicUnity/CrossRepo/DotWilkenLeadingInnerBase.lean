import LogicUnity.CrossRepo.DotWilkenLeadingInnerSuffix

namespace LogicUnity.CrossRepo.DotWilkenLeadingInnerBase
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open RnCarlsonIncompressible RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenHeight AnswerCoreFirstChainThreshold
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
open DotWilkenCompositeCoefficientWord DotWilkenCompositeCoefficientSupport
open DotWilkenBridgeUniformRestartCore (phaseIndex)
open DotWilkenLeadingWordPattern DotWilkenLeadingWordPrefix
open DotWilkenLeadingOuterPrefix DotWilkenLeadingOuterCell DotWilkenLeadingOuterRead
open DotWilkenMixedLeadingGeometry DotWilkenMixedLeadingWidth DotWilkenMixedLeadingCell
open DotWilkenLeadingInnerMode DotWilkenLeadingInnerRoom DotWilkenLeadingInnerFan
open DotWilkenLeadingInnerSuffix
open DotWilkenCubeOuterBadge (positive_marked_word)
open DotWilkenSuccessorOuterPrefix (wide_read_bounds)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open WilkenLocation (CarryChain)
noncomputable section
set_option maxHeartbeats 8500000

structure LeadingBase (k c : O) (R : Rows) where
  test : O→O→O→Prop
  bounds : ∀ {x j t},test x j t→x < j ∧ j ≤ t ∧ R 2 x j ∧ R 1 x t
  support : ∀ {x j t},test x j t→∃ U : Finset O,x∈U ∧ j∈U ∧ t∈U ∧
    (∀ y∈U,x ≤ y ∧ y ≤ t) ∧ ∀ f : O→O,IsCovering R U f→test (f x) (f j) (f t)
  chain : ∀ {x j t},test x j t→∃ s,CarryChain R x 0 s ∧ s ≤ j
  realize : ∀ {a δ r},LeadingHost k c R δ a→lhVal (leadingResid k c δ) ≤ r→LeadingRoom k c R a δ r→
    test (nuVal R a (leadingMode a k c δ)) (leadingInnerAnchor R a (leadingMode a k c δ) k c) (leadingCrest k c R a δ+r)
  read : ∀ {a δ ξ j t},2 ≤ k→k < a→c < a→δ < a→a ≤ nativeChainIndex 1→IsEps a→phaseIndex a 0 ≤ muVal R a→
    ξ ≤ muVal R a→t ≤ lhVal a→test (nuVal R a ξ) j t→(ω:O)^mixExp a k c ≤ muVal R a ∧
      (muVal R a ≤ leadingMode a k c δ→leadingInnerAnchor R a ξ k c ≤ j)

theorem leading_resid_zero (k c : O) : leadingResid k c 0=innerLog k c := by
  by_cases H : innerLog k c=0
  · have L : logend (1:O)=0 := by simpa only [zero_add] using finite_logend_add_one 0
    simp [leadingResid,innerAdm,widthResid,H,L]
  · simp [leadingResid,innerAdm,widthResid,H]

theorem baseline_anchor_top {R : Rows} (hR : presents (· ≤ 2) false R) {a k c δ r : O}
    (H : LeadingHost k c R δ a) (B : lhVal (leadingResid k c δ) ≤ r) :
    leadingInnerAnchor R a (leadingMode a k c δ) k c+lhVal (innerLog k c) ≤ leadingCrest k c R a δ+r := by
  obtain ⟨K2,KA,CA,D,AH,E,Q⟩ := H
  let p := mixExp a k c+((innerLen c:O)+1)
  let v := nuVal R a (leadingMode a k c δ)
  change v+a*p+lhVal (innerLog k c) ≤ v+a*(p+δ)+r
  rcases eq_zero_or_pos δ with rfl|DP
  · rw [leading_resid_zero] at B
    rw [add_zero]
    exact (add_le_add_iff_left _).2 B
  · have RA : innerLog k c < a := by
      unfold innerLog; split
      · exact (Wilken2021.logend_le_self _).trans_lt KA
      · exact (Wilken2021.logend_le_self _).trans_lt CA
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    have RL := (lhVal_lt_kappaVal_of_lt hR RA AA).trans_eq K
    calc
      _ ≤ v+a*p+a := (add_le_add_iff_left _).2 RL.le
      _ = v+a*(p+1) := by rw [mul_add_one,add_assoc]
      _ ≤ v+a*(p+δ) := (add_le_add_iff_left _).2
        (mul_le_mul_right ((add_le_add_iff_left _).2 (one_le_iff_pos.2 DP)) a)
      _ ≤ _ := le_self_add

theorem actual_bar_top {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c δ r : O} (H : LeadingHost k c R δ a) (W : LeadingRoom k c R a δ r) :
    leadingCrest k c R a δ+r∈blockJBar R a (leadingMode a k c δ) := by
  obtain ⟨K2,KA,CA,D,AH,E,Q⟩ := H
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  simpa only [leadingCrest,leadingOffset,add_assoc] using
    LeadingRoom_in_bar hR AH E K ((by norm_num : (0:O) < 2).trans_le K2) KA CA D Q W
      (le_rfl : leadingOffset k c a δ r ≤ leadingOffset k c a δ r)

theorem marked_exponents {w : List Tag} {k a : O} (W : wordValue w=k) (L : k < a) :
    ∀ u∈w,u.1 < a := by
  intro u U
  exact ((Ordinal.right_le_opow u.1 one_lt_omega0).trans
    ((tag_pow_le_word_value U).trans_eq W)).trans_lt L

theorem all_leading_bases {R : Rows} (hR : presents (· ≤ 2) false R)
    {k c : O} (KP : 0 < k) (KA : k < A) (CA : c < A) : Nonempty (LeadingBase k c R) := by
  obtain ⟨u,w,WK,DK,RK,SK⟩ := positive_marked_word hR KP KA
  have N := List.cons_ne_nil u w
  rcases eq_zero_or_pos c with rfl|CP
  · refine ⟨⟨LeadingPrefix R (u::w),leading_prefix_bounds N,leading_prefix_support N,?_,?_,?_⟩⟩
    · rintro x j t ⟨s,S,C,P,Rx⟩
      exact ⟨s,C,(leading_read_bounds N P).1.le⟩
    · intro a δ r H B W
      have V := baseline_anchor_top hR H B
      obtain ⟨K2,KB,CA,D,AH,E,Q⟩ := H
      rw [leading_anchor_zero] at V ⊢
      have P : innerLog k 0=logend k := by simp [innerLog]
      rw [P] at V
      exact leading_prefix_actual hR AH E KB Q (actual_bar_top hR ⟨K2,KB,CA,D,AH,E,Q⟩ W) V WK SK
    · intro a δ ξ j t K2 KB CA D AH E Cut Q W P
      obtain ⟨Low,L⟩ := leading_prefix_threshold hR AH E Cut Q W N DK RK (marked_exponents WK KB) WK KP KB P
      refine ⟨by simpa only [mixExp,mul_zero,add_zero] using Low,?_⟩
      intro UB
      rw [leading_anchor_zero]
      exact L (UB.trans_lt ((leadingMode_next E D).trans ((isNormal_opow one_lt_omega0).strictMono
        (mix_lt_next_head E (by simpa only [zero_add] using one_lt_of_eps E)))))
  · obtain ⟨v,z,WC,DC,RC,SC⟩ := positive_marked_word hR CP CA
    have NZ := List.cons_ne_nil v z
    refine ⟨⟨LeadingOuterPrefix R (u::w) (v::z),leading_outer_bounds N NZ,leading_outer_support N NZ,?_,?_,?_⟩⟩
    · rintro x j t ⟨q,⟨s,S,C,P,Rx⟩,Z⟩
      exact ⟨s,C,(leading_read_bounds N P).1.le.trans (wide_read_bounds NZ Z).1.le⟩
    · intro a δ r H B W
      have V := baseline_anchor_top hR H B
      obtain ⟨K2,KB,CB,D,AH,E,Q⟩ := H
      rw [leading_anchor_pos _ _ _ _ _ CP] at V ⊢
      have P : innerLog k c=logend c := by simp [innerLog,CP.ne']
      rw [P] at V
      exact leading_outer_actual hR AH E KB CB Q (actual_bar_top hR ⟨K2,KB,CB,D,AH,E,Q⟩ W) V WK WC SK SC
    · intro a δ ξ j t K2 KB CB D AH E Cut Q W P
      obtain ⟨Low,L⟩ := leading_outer_threshold hR AH E Cut Q W N NZ DK DC RK RC
        (marked_exponents WK KB) (marked_exponents WC CB) WK WC K2 KB CB P
      refine ⟨Low,?_⟩
      intro UB
      rw [leading_anchor_pos _ _ _ _ _ CP]
      exact L (UB.trans_lt (leadingMode_next E D))

#print axioms all_leading_bases
end
end LogicUnity.CrossRepo.DotWilkenLeadingInnerBase
