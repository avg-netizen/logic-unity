import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPinnedShield

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPostPinHistory

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open DotJointPinsReachLimitPlainRows
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationCappedSeedDescent DotJointPinsAccumulationCappedAncestry
open DotJointPinsAccumulationEndpointTest

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w r s c : Ω}

/-- Ancestors across one resolved literal pin need not be all ordinary.
The two distinguished roots retain their source rows, and all other
reaching ancestors on either side are ordinary in the visible cap. -/
structure PostPinHistory (z d a w r c t δ : Ω) : Prop where
  parent : ReachParent a w
  right : Reach w r
  left_prior : CappedPrior d a c t δ
  plateau_row : SourceRow z d a t c
  child_row : SourceRow z d w t c
  right_prior : ∀ b, w < b → b < r → Reach b r → CappedAncestor d b c t δ
  block_exact : ∀ k, a < k → NoLift d a k

theorem PostPinHistory.source_rows (H : PostPinHistory (o) d a w r c t δ)
    (D : c ≤ δ) : SourceRowsBefore (o) d r t c := by
  intro b br M R
  have wr := reach_le H.right
  rcases lt_trichotomy b a with ba | Eq | ab
  · exact CappedAncestor.source_rows hreg
      (H.left_prior _ M.choose_spec.1 ba (R.lower ba.le (H.parent.lt.le.trans wr))) D
  · exact Eq.symm ▸ H.plateau_row
  rcases lt_trichotomy b w with bw | Eq | wb
  · exact (H.parent.gap _ ab bw (R.lower bw.le wr)).elim
  · exact Eq.symm ▸ H.child_row
  exact CappedAncestor.source_rows hreg (H.right_prior _ wb br R) D

/-- The early plateau does not require an ordinary row for arresting
rising replies. Its exact image is excluded separately. Its pinned
child has no outgoing pin, and the side between them cannot reach the
child. Thus a single ordinary short-pin test can still be used. -/
theorem post_pin_reject_landing (U : QuietObstruction q d t δ)
    (H : PostPinHistory (o) d a w r c t δ) (ct : c ≤ t)
    (Ar : w < r → CappedAncestor d r c t δ)
    {b u v : Ω} (ba : b ≠ a) (br : b ≤ r) (rv : r ≤ v) (B : Reach b v)
    (uc : u < c) (Pin : PinnedFrom d b u) : False := by
  have wv := (reach_le H.right).trans rv
  rcases lt_trichotomy b a with La | E | La
  · have Anc := H.left_prior _ Pin.low La (B.lower La.le (H.parent.lt.le.trans wv))
    exact capped_ancestor_no_pin hreg U Pin.low Anc uc ct Pin
  · exact ba E
  rcases lt_trichotomy b w with Lw | E | Lw
  · exact H.parent.gap _ La Lw (B.lower Lw.le wv)
  · exact H.parent.no_cofinal (E ▸ Pin.cofinal)
  rcases br.eq_or_lt with E | Lr
  · exact capped_ancestor_no_pin hreg U Pin.low (E.symm ▸ Ar (Lw.trans_le br)) uc ct Pin
  exact capped_ancestor_no_pin hreg U Pin.low
    (H.right_prior _ Lw Lr (B.lower Lr.le rv)) uc ct Pin

theorem PostPinHistory.extend (H : PostPinHistory (o) d a w r c t δ)
    (A : w < r → CappedAncestor d r c t δ)
    (P : CappedPocket d r s c δ) (R : Reach r s) :
    PostPinHistory (o) d a w s c t δ := by
  refine ⟨H.parent,reach_trans H.right R,H.left_prior,H.plateau_row,H.child_row,?_,H.block_exact⟩
  intro b wb bs B
  rcases lt_trichotomy b r with br | E | rb
  · exact H.right_prior _ wb br (B.lower br.le P.low.le)
  · exact E.symm ▸ A (wb.trans_le E.le)
  exact ((lt_irrefl s) (P.closed rb bs B)).elim

#print axioms PostPinHistory.source_rows
#print axioms post_pin_reject_landing
#print axioms PostPinHistory.extend
end LogicUnity.CrossRepo.DotJointPinsAccumulationPostPinHistory
