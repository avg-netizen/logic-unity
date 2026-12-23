import LogicUnity.CrossRepo.DotJointPinsAccumulationPinWidthDescent
import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedAncestry

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPinAboveLegacy

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open DotJointPinsAccumulationPinWidthDescent DotJointPinsAccumulationSidePinWidth
open DotJointPinsAccumulationCappedSeedDescent DotJointPinsAccumulationCappedAncestry

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
variable {q d t δ f a c : Ω}
include hreg

/-- A bounded earlier exceptional history does not obstruct uniqueness
at the next cofinal root. One places its entire floor in the pin reply;
any reflected source must land strictly above that floor. -/
theorem pin_unique_above_legacy_floor (U : QuietObstruction q d t δ)
    (da : d < a) (fa : f < a) (ac : a ≤ c) (ct : c ≤ t)
    (Tail : ∀ b, f < b → d < b → b < a → Reach b a → CappedAncestor d b c t δ) :
    SinglePin a := by
  classical
  have Reject (u v i j : Ω) (P : DirectPin a u i) (Q : DirectPin a v j)
      (au : a < u) (av : a < v) (uv : u < v) : False := by
    have Width : PinWidth a (max i j) 2 := by
      refine ⟨⟨![u,v], ![i,j],?_,?_⟩⟩
      · intro x y xy
        fin_cases x <;> fin_cases y <;> simp_all
      · intro x
        fin_cases x
        · exact ⟨au,P.shape.right 0 1 (by decide) le_rfl,le_max_left _ _,P⟩
        · exact ⟨av,Q.shape.right 0 1 (by decide) le_rfl,le_max_right _ _,Q⟩
    obtain ⟨b,D,ba,R,⟨p,s,_,H⟩⟩ := pin_width_descends hreg (max_lt da fa) (m:=1) Width
    have db := (le_max_left _ _).trans_lt D
    have fb := (le_max_right _ _).trans_lt D
    have P₀ := H 0
    exact capped_ancestor_no_pin hreg U db (Tail _ fb db ba R)
      (P₀.2.1.trans_le (P₀.2.2.1.trans ac)) ct ⟨db,P₀.1,_,P₀.2.2.2⟩
  intro u i v j P au Q av
  rcases lt_trichotomy u v with L | E | L
  · exact (Reject _ _ _ _ P Q au av L).elim
  · exact E
  exact (Reject _ _ _ _ Q P av au L).elim

#print axioms pin_unique_above_legacy_floor
end LogicUnity.CrossRepo.DotJointPinsAccumulationPinAboveLegacy
