import LogicUnity.CrossRepo.DotWilkenLeadingInnerBadge

namespace LogicUnity.CrossRepo.DotWilkenLeadingInnerMarker
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open RnCarlsonIncompressible RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenHeight AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore (phaseIndex)
open DotWilkenCompositeCoefficientSupport
open DotWilkenLeadingInnerMode DotWilkenLeadingInnerGrid DotWilkenLeadingInnerRoom
open DotWilkenLeadingInnerBase DotWilkenLeadingInnerBadge
open DotWilkenMixedLeadingGeometry
open WilkenLocation (CarryChain)
noncomputable section
set_option maxHeartbeats 8500000

structure LeadingMarker (k c : O) (R : Rows) (δ : O) where
  test : O→O→O→Prop
  bounds : ∀ {x p t},test x p t→x < p ∧ p ≤ t ∧ R 2 x p ∧ R 1 x t
  support : ∀ {x p t},test x p t→
    ∃ U : Finset O,x∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x ≤ y ∧ y ≤ t) ∧
      ∀ f : O→O,IsCovering R U f→test (f x) (f p) (f t)
  realize : ∀ {a r},LeadingHost k c R δ a→lhVal (leadingResid k c δ) ≤ r→LeadingRoom k c R a δ r→
    test (nuVal R a (leadingMode a k c δ)) (leadingCrest k c R a δ) (leadingCrest k c R a δ+r)
  read : ∀ {b ξ p t},2 ≤ k→k < b→c < b→δ < b→b ≤ nativeChainIndex 1→IsEps b→phaseIndex b 0 ≤ muVal R b→
    ξ ≤ muVal R b→t ≤ lhVal b→test (nuVal R b ξ) p t→
    leadingMode b k c δ ≤ muVal R b ∧
      (muVal R b=leadingMode b k c δ→nuVal R b ξ+leadingGrid b k c δ ≤ p)
  baseline : ∀ {a},LeadingHost k c R δ a→LeadingRoom k c R a δ (lhVal (leadingResid k c δ))
  anchor : ∀ {x p t},test x p t→∃ s,CarryChain R x 0 s ∧ s ≤ p

theorem all_leading_markers {R : Rows} (hR : presents (· ≤ 2) false R)
    {k c δ : O} (KP : 0 < k) (KA : k < A) (CA : c < A) (D : δ < A) :
    Nonempty (LeadingMarker k c R δ) := by
  obtain ⟨B⟩ := all_leading_bases hR KP KA CA
  have Suffix : Nonempty (LeadingSuffix k c R δ) := by
    rcases lt_or_ge δ ω with F|G
    · obtain ⟨m,rfl⟩ := lt_omega0.1 F
      exact ⟨leading_finite_suffix hR k c m⟩
    · exact leading_infinite_suffix hR G D
  obtain ⟨S⟩ := Suffix
  refine ⟨⟨(fun x p t=>∃ j,B.test x j t ∧ S.readPat x j p t),?_,?_,?_,?_,leading_baseline hR,?_⟩⟩
  · rintro x p t ⟨j,O,I⟩
    obtain ⟨X,JT,_,RT⟩ := B.bounds O
    obtain ⟨JP,PT,RP⟩ := S.bounds I
    exact ⟨X.trans_le JP,PT,RP,RT⟩
  · rintro x p t ⟨j,O,I⟩
    obtain ⟨U,X,J,T,BU,M⟩ := B.support O
    obtain ⟨V,X',J',P,T',BV,M'⟩ := S.support (B.bounds O).1.le I
    have i {y} (H : y∈U) : y∈U∪V := Finset.mem_union_left _ H
    have k {y} (H : y∈V) : y∈U∪V := Finset.mem_union_right _ H
    refine ⟨U∪V,i X,k P,i T,?_,?_⟩
    · intro y Y; rcases Finset.mem_union.1 Y with Y|Y
      · exact BU y Y
      · exact BV y Y
    · intro f C
      exact ⟨f j,M f (cover_restrict C (fun _ Y=>i Y)),M' f (cover_restrict C (fun _ Y=>k Y))⟩
  · intro a r H L W
    exact ⟨_,B.realize H L W,S.realize H L W⟩
  · rintro a ξ p t K2 KB CB DB AH E Cut Q U ⟨j,O,I⟩
    obtain ⟨Low,Start⟩ := B.read K2 KB CB DB AH E Cut Q U O
    have Read (Sml : muVal R a ≤ leadingMode a k c δ) :=
      S.read K2 KB CB DB AH E Low Sml Q U (Start Sml) I
    refine ⟨le_of_not_gt fun X=>?_,fun Eq=>Read Eq.le⟩
    exact X.ne (leading_terminal_at_grid hR AH E K2 KB CB DB Low X.le Q (Read X.le) (S.bounds I).2.2).1
  · rintro x p t ⟨j,O,I⟩
    obtain ⟨s,C,L⟩ := B.chain O
    exact ⟨s,C,L.trans (S.bounds I).1⟩

#print axioms all_leading_markers
end
end LogicUnity.CrossRepo.DotWilkenLeadingInnerMarker
