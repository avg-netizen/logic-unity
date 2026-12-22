import LogicUnity.CrossRepo.DotJointPinsReachLimitAnyOriginAnchor
import LogicUnity.CrossRepo.DotJointPinsReachLimitIntrinsicFlex

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitEssentialFlex
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAnyOriginAnchor DotJointPinsReachLimitStampFrontier
open DotJointPinsReachLimitStampWindow DotJointPinsReachLimitCoreReduction
open DotJointPinsReachLimitSourceStamp DotJointPinsReachLimitLocalCover
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {d p j a k : Ω}

/-- A root obstruction fails every proper-origin test;
a strict remote obstruction fails every past-origin test. -/
def EssentialFlex (d p j : Ω) :=
  ∃ a k, a < j ∧ a ⋖ k ∧
    ((IncomingPin d a ∧ ∀ b, PinnedFrom d b a → ¬PinStamp b a k) ∨
     (p < a ∧ (∃ b ≤ p, PinnedFrom d b a) ∧
       ∀ b ≤ p, PinnedFrom d b a → ¬PinStamp b a k))

theorem cover_successor_unique (A : a ⋖ k) {l : Ω} (B : a ⋖ l) : k = l :=
  (le_of_not_gt (A.2 B.lt)).antisymm (le_of_not_gt (B.2 A.lt))

/-- A stage gap cannot be localized merely to an arbitrary
failed stamp. It contains a site where every eligible origin
fails; all proper origins are eligible at a root. -/
theorem gap_requires_essential_flex (Gap : S < C) :
    ∃ q d t δ p j,
      δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧ EarlierSourceTests (o) d j t δ ∧
      EssentialFlex d p j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,Fail⟩ :=
    gap_interior_or_strong_anchor_or_fixed_stamp hreg Gap
  refine ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,?_⟩
  have Drop (a) (V : a < j) (A : AnyMotion (o) d a) (I : InteriorE d a t δ)
      (Rows : ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ) :
      EssentialFlex d p j := by
    obtain ⟨b,_,Pin⟩ := I.origins _ A.choose_spec.1
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder a
    exact ⟨a,k,V,K,.inl ⟨⟨b,Pin⟩,fun c Q =>
      interior_is_bad_fixed_stamp hreg U A (fun _ H => E _ (H.trans V)) Rows I Q K⟩⟩
  by_cases N : ∃ a < j, ¬Step a ∧ AnyMotion (o) d a ∧ ¬SourceRow (o) d a t δ
  · obtain ⟨a,V,A,I,Rows⟩ := missing_row_has_first_interior hreg U B E N
    exact Drop a V A I Rows
  have RS (a) (V : a < j) (K : ¬Step a) (A : AnyMotion (o) d a) : SourceRow (o) d a t δ :=
    of_not_not fun F => N ⟨a,V,K,A,F⟩
  rcases Fail with ⟨a,V,A,I,Rows⟩|Anch|Rem
  · exact Drop a V A I Rows
  · have F : ¬AnyOriginAnchorSupply (o) d p j :=
      fun W => Anch (strong_anchors_from_any_origin_or_bounded_ancestry hreg U P M B E RS W)
    unfold AnyOriginAnchorSupply at F
    push Not at F
    obtain ⟨c,r,v,Pivot,CJ,Rv,V,A,Pin,Control,F⟩ := F
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
    refine ⟨v,k,V.trans_le CJ,K,.inl ⟨Pin,?_⟩⟩
    intro z T H
    obtain ⟨l,W,N⟩ := F _ T
    exact N (cover_successor_unique K W ▸ pin_stamp_as_relative H)
  unfold RemoteStampSupply at Rem
  push Not at Rem
  obtain ⟨c,r,Pivot,CJ,R,k,K,All⟩ := Rem
  have E' := Pivot.site.resolve_left R.ne'
  exact ⟨r,k,Pivot.high.trans_le CJ,K,.inr ⟨R,E',
    fun b BP Pin H => All _ BP Pin (pin_stamp_as_relative H)⟩⟩

#print axioms gap_requires_essential_flex
end LogicUnity.CrossRepo.DotJointPinsReachLimitEssentialFlex
