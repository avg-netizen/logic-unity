import LogicUnity.CrossRepo.JointPinsClosureSuccessorEdges

/-!
# Motion at an unspecified roof is transitive

Covering the middle point permits composition even if the given
roofs differ. Thus every input supporting movement has a least
possible output, rigid at every roof. The corresponding incoming
motion certifies adjacency above its input in every positive copy
that fixes this least output.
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


open JointPinsFiniteGapRigidity
variable {r u' : Ω} {F : Finset Ω} {f : Ω → Ω}

def AnyMotion (r p q : Ω) := ∃ a, Motion r a p q

include hreg in
theorem moves_trans (M : Motion (o) a d p) (N : Motion (o) b p q) (w : q ⋖ t) :
    Motion (o) t d q := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s,h⟩ := exists_covBy_of_noMaxOrder p
  have E' := E.comp (M.trim h).2 (N.cover w h)
  exact send_up hreg E' (M.1.trans N.1) ((le_of_not_gt (h.2 N.1)).trans w.le)
    le_rfl w.lt

include hreg in
theorem moves_chain (M : AnyMotion (o) d p) (N : AnyMotion (o) p q) : AnyMotion (o) d q := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨t,w⟩ := exists_covBy_of_noMaxOrder q
  obtain ⟨_,m⟩ := M
  obtain ⟨_,n⟩ := N
  exact ⟨_,moves_trans hreg m n w⟩

structure FirstMove (r d q : Ω) : Prop where
  moves : AnyMotion r d q
  first : ∀ b, AnyMotion r b q → d ≤ b

theorem first_move (M : AnyMotion r p q) : ∃ d, FirstMove r d q := by
  obtain ⟨d,H,J⟩ := (@wellFounded_lt Ω _ _).has_min {z | AnyMotion r z q} ⟨p,M⟩
  exact ⟨d,H,fun _ h => le_of_not_gt (J _ h)⟩

theorem FirstMove.lt (D : FirstMove r d q) : d < q := D.moves.elim fun _ m => m.1

theorem FirstMove.low (D : FirstMove r d q) : r < d := D.moves.elim fun _ m => m.lo

theorem FirstMove.rigid (D : FirstMove (o) d q) : InputRigid (o) d :=
  fun _ _ M => M.1.not_ge (D.first _ (moves_chain hreg ⟨_,M⟩ D.moves))

theorem FirstMove.next (D : FirstMove (o) d q) (w : q ⋖ p) :
    Motion (o) p d q := D.moves.elim fun _ m => m.trim w

theorem FirstMove.adjacent (D : FirstMove (o) d q) (w : q ⋖ p)
    (H : PosCopy a b F f) (O : o ∈ F) (B : d ∈ F) (Q : q ∈ F) (P : p ∈ F)
    (Z : f d = d) : f q ⋖ f p := by
  have R := (D.next hreg w).map H O B Q P
  rw [Z] at R
  exact (finite_motion hreg R.2 (i:=1) (by decide) R.1 (D.rigid hreg)
    (JointPinsCoreHardWalls.reach_refl _) (iterSucc_zero.mpr rfl)).1

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.moves_chain
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstMove.adjacent
