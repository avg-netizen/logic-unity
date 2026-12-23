import LogicUnity.CrossRepo.DotJointPinsAccumulationSidePinWidth

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPinWidthDescent

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationSidePinWidth DotJointPinsAccumulationRelativeBoundary

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
variable {d a h : Ω}
include hreg

/-- The largest of a finite chain of strict pin inputs transports all
the preceding short pins below the source, in one coherent copy.
This generalizes the uniqueness argument beyond ordinary ancestors. -/
theorem pin_width_descends (da : d < a) {m : ℕ}
    (W : PinWidth a h (m+1)) :
    ∃ b, d < b ∧ b < a ∧ Reach b a ∧ PinWidth b a m := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨⟨p,s,Mono,Data⟩⟩ := W
  let i₀ : Fin (m+1) := Fin.last m
  let top := p i₀
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder top
  have A : a < top := (Data i₀).1
  have D := pin_shorten_to_successor (Data i₀).2.2.2 K
  let low : Fin m → Ω := fun i => p i.castSucc
  have LT (i : Fin m) : low i < top := Mono (show i.castSucc < i₀ from i.isLt)
  choose z Z using (fun i : Fin m => exists_covBy_of_noMaxOrder (low i))
  have Bound (i : Fin m) : z i ≤ top := le_of_not_gt ((Z i).2 (LT i))
  have Pins (i : Fin m) := pin_shorten_to_successor (Data i.castSucc).2.2.2 (Z i)
  let F : Finset Ω := {d,a,top} ∪ (Finset.univ.image low ∪ Finset.univ.image z)
  have dF : d ∈ F := by simp [F]
  have aF : a ∈ F := by simp [F]
  have tF : top ∈ F := by simp [F]
  have lF (i : Fin m) : low i ∈ F := by simp [F]
  have zF (i : Fin m) : z i ∈ F := by simp [F]
  obtain ⟨f,Q⟩ := D.respond F (by
    intro v m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_image,Finset.mem_univ,true_and] at m
    rcases m with (rfl|rfl|rfl)|⟨i,rfl⟩|⟨i,rfl⟩
    exacts [da.trans (A.trans K.lt),A.trans K.lt,K.lt,(LT i).trans K.lt,(Bound i).trans_lt K.lt])
  have Eq : f top = a := Q.pin 0 (by decide) tF
  have Fr := (Q.fix _ dF da).symm.trans_lt (Q.mono _ dF _ aF da)
  have Fa := (Q.mono _ aF _ tF A).trans_eq Eq
  have R₀ : Reach (f a) (f top) := Q.keep _ _ _ D.reach (fun _ _ => ⟨aF,tF⟩)
  have R : Reach (f a) a := Eq ▸ R₀
  have Pc : PosCopy k a F f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
  refine ⟨f a,Fr,Fa,R,⟨⟨f ∘ low,f ∘ z,?_,?_⟩⟩⟩
  · intro i j L
    exact Q.mono _ (lF i) _ (lF j) (Mono L)
  · intro i
    have Hi : f (z i) ≤ a := ((Bound i).eq_or_lt.elim (fun E => (congrArg f E).le)
      (fun E => (Q.mono _ (zF i) _ tF E).le)).trans_eq Eq
    exact ⟨Q.mono _ aF _ (lF i) (Data i.castSucc).1,
      Q.mono _ (lF i) _ (zF i) (Z i).lt,Hi,(Pins i).map Pc aF (lF i) (zF i)⟩

#print axioms pin_width_descends
end LogicUnity.CrossRepo.DotJointPinsAccumulationPinWidthDescent
