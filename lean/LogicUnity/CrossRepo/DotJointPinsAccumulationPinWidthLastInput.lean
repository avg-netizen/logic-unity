import LogicUnity.CrossRepo.DotJointPinsAccumulationSidePinWidth
import LogicUnity.CrossRepo.JointPinsClosureSiblingPins

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPinWidthLastInput

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open DotJointPinsAccumulationSidePinWidth

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
variable {b h : Ω}
include hreg

def PinInputs (b h : Ω) : Set Ω := {v | b < v ∧ v ≤ h ∧ ∃ k, DirectPin b v k}

/-- A last-input law gives finite pin width below any bounded horizon.
Unbounded width at one root therefore refutes the local last-input law,
not just a proposed numerical bound. -/
theorem pin_inputs_finite_of_last (Last : LastInput b) : (PinInputs b h).Finite := by
  classical
  by_contra Inf
  change (PinInputs b h).Infinite at Inf
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder h
  let Q (z : Ω) := PinInputs b h ∩ Set.Iio z
  have Init : (Q k).Infinite := by
    refine Inf.mono fun v V => ⟨V,(show v ≤ h from V.2.1).trans_lt K.lt⟩
  obtain ⟨a,H,Min⟩ := (@wellFounded_lt Ω _ _).has_min {z | (Q z).Infinite} ⟨k,Init⟩
  have ak := le_of_not_gt (Min _ Init)
  obtain ⟨v,⟨⟨bv,vh,u,D⟩,va⟩⟩ := H.nonempty
  obtain ⟨r,l,br,ra,P,T⟩ := Last a v u bv va D
  have rh := K.le_of_lt (ra.trans_le ak)
  have F : (Q r).Finite := Classical.byContradiction (fun X => Min _ X ra)
  exact H ((F.insert r).subset (fun w W => by
    obtain ⟨⟨bw,wh,c,Pin⟩,wa⟩ := W
    rcases (T w c bw wa Pin).eq_or_lt with E | L
    · exact Or.inl E
    exact Or.inr ⟨⟨bw,wh,c,Pin⟩,L⟩))

theorem unbounded_pin_width_not_last (W : ∀ m, PinWidth b h m) : ¬LastInput b := by
  classical
  intro Last
  let F := (pin_inputs_finite_of_last hreg (h:=h) Last).toFinset
  obtain ⟨⟨p,s,Mono,Data⟩⟩ := W (F.card + 1)
  have S : (Finset.univ.image p) ⊆ F := by
    intro v Mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp Mem
    have D := Data i
    have P : p i ∈ PinInputs b h := ⟨D.1,D.2.1.le.trans D.2.2.1,_,D.2.2.2⟩
    simpa [F] using P
  have Card := Finset.card_le_card S
  rw [Finset.card_image_of_injective _ Mono.injective,Finset.card_univ,Fintype.card_fin] at Card
  exact (Nat.not_succ_le_self _) Card

#print axioms pin_inputs_finite_of_last
#print axioms unbounded_pin_width_not_last
end LogicUnity.CrossRepo.DotJointPinsAccumulationPinWidthLastInput
