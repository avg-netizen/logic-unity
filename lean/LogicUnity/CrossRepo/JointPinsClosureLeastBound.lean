import LogicUnity.CrossRepo.JointPinsClosureShortAmbient

/-!
# Equivalence of the least ambient and least maximum reductions

At the least obstruction bound, the maximum is absolutely minimal
over all ambient bounds. The bound is exactly two successors above it,
and every high witness has the same successor as both terminal pins.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {δ r : Ω}
open JointPinsClosureStrictDropRestart (least_obstruction_bound_in_gap)

def LeastObstructionBound (δ : Ω) :=
  ∀ u < δ, ∀ q d t, ¬RestartObstruction q d t u

theorem RestartObstruction.mixed (U : RestartObstruction q d t δ) : Mixed q t δ :=
  ⟨U.base,fun D => U.moving
    (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (U.limit.1.trans g))⟩

include hreg in
theorem LeastObstructionBound.endpoint (J : LeastObstructionBound δ)
    (U : RestartObstruction q d t δ) (w : t ⋖ b) : b ⋖ δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,z⟩ := exists_covBy_of_noMaxOrder b
  obtain ⟨v,H⟩ := U.minimal.short hreg U.mixed w z
  obtain ⟨s,f,t',_,W⟩ := H.minimal_obstruction hreg
  exact (v.eq_or_lt.resolve_right (fun k => J _ k s f t' W)) ▸ z

include hreg in
theorem LeastObstructionBound.absolute (J : LeastObstructionBound δ)
    (U : RestartObstruction q d t δ) : AbsoluteMinimum t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,w⟩ := exists_covBy_of_noMaxOrder t
  have z := J.endpoint hreg U w
  intro c r h a H
  obtain ⟨s,f,t',l,W⟩ := H.minimal_obstruction hreg
  obtain ⟨b',w'⟩ := exists_covBy_of_noMaxOrder t'
  obtain ⟨r',z'⟩ := exists_covBy_of_noMaxOrder b'
  obtain ⟨_,G⟩ := W.minimal.short hreg W.mixed w' z'
  have v := le_of_not_gt (w'.2 (l.trans_lt h))
  have v' := le_of_not_gt (z'.2 (v.trans_lt w.lt))
  obtain ⟨q',d',t'',_,Y⟩ := G.minimal_obstruction hreg
  exact J _ (v'.trans_lt z.lt) q' d' t'' Y

include hreg in
theorem LeastObstructionBound.roofs (J : LeastObstructionBound δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (h : t < x n) (v : y n < δ) : t ⋖ x n ∧ x n = y n ∧ y n ⋖ δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,w⟩ := exists_covBy_of_noMaxOrder t
  have z := J.endpoint hreg U w
  have k := le_of_not_gt (w.2 h)
  have l := z.le_of_lt v
  have X := le_antisymm ((e.shape.le _ le_rfl).trans l) k
  have Y := le_antisymm l (k.trans (e.shape.le _ le_rfl))
  exact ⟨X.symm ▸ w,X.trans Y.symm,Y.symm ▸ z⟩

theorem least_end_in_gap (gap : S < C) :
    ∃ q d t b δ, t ⋖ b ∧ b ⋖ δ ∧ δ ≤ S ∧ LeastObstructionBound δ ∧
      AbsoluteMinimum t ∧ RestartObstruction q d t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨δ,q,d,t,v,U,J⟩ := least_obstruction_bound_in_gap hreg gap
  obtain ⟨b,w⟩ := exists_covBy_of_noMaxOrder t
  have H : LeastObstructionBound δ := J
  exact ⟨q,d,t,b,δ,w,H.endpoint hreg U w,v,H,H.absolute hreg U,U⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LeastObstructionBound.absolute
#print axioms LogicUnity.CrossRepo.JointPinsClosure.least_end_in_gap
