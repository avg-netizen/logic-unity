import LogicUnity.CrossRepo.DotJointPinsReachLimitMultiEscape

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitOriginOrder
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitOrigins DotJointPinsReachLimitMultiEscape
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d j k v : Ω} {s' : Ω} {F : Finset Ω} {f : Ω → Ω}

include hreg

theorem greatest_or_cofinal_origins (P : PinnedFrom d b v) :
    (∃ b, PinnedFrom d b v ∧ ∀ a, PinnedFrom d a v → a ≤ b) ∨
    ∀ x < v, ∃ a, x < a ∧ PinnedFrom d a v := by
  classical
  by_cases H : ∀ x < v, ∃ a, x < a ∧ PinnedFrom d a v
  · exact .inr H
  push Not at H
  obtain ⟨x,xv,M⟩ := H
  let U := {u | ∀ b, PinnedFrom d b v → b ≤ u}
  have Xu : x ∈ U := fun a A => le_of_not_gt fun a => M _ a A
  obtain ⟨a,Ta,Min⟩ := (@wellFounded_lt Ω _ _).has_min U ⟨x,Xu⟩
  have Ba := Ta _ P
  have av := (le_of_not_gt (Min x Xu)).trans_lt xv
  have da := P.low.trans_le Ba
  apply Or.inl
  refine ⟨a,?_,Ta⟩
  by_cases A : PinnedFrom d a v
  · exact A
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  apply origins_closed K av da
  intro z Z
  have B : z ∉ U := fun h => Min _ h Z
  change ¬∀ b, PinnedFrom d b v → b ≤ z at B
  push Not at B
  obtain ⟨b,T,G⟩ := B
  exact ⟨b,G,(Ta _ T).lt_of_ne (fun e => A (e ▸ T)),T⟩

/-- Once the top of an ancestry rises by a genuine pin, all lower
origins that rise in that copy rise by genuine pins as well. -/
theorem raised_ancestors_inherit_pin (A : PinnedFrom d a b) (B : b ≤ f b)
    (Rise : b < f b → PinnedFrom d b (f b))
    (P : PosCopy s' d F f) (Fa : a ∈ F) (Fb : b ∈ F) (L : a < f a) :
    PinnedFrom d a (f a) := by
  have R : Reach (f a) (f b) := P.keep _ _ _ A.reach (fun _ _ => ⟨Fa,Fb⟩)
  have C : PinnedFrom d a (f b) := by
    rcases B.eq_or_lt with e|e
    · exact e ▸ A
    exact pinned_trans hreg A (Rise e)
  exact C.trim hreg L R

#print axioms greatest_or_cofinal_origins
#print axioms raised_ancestors_inherit_pin
end LogicUnity.CrossRepo.DotJointPinsReachLimitOriginOrder
