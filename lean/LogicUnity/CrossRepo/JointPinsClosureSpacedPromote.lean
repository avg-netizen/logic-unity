import LogicUnity.CrossRepo.JointPinsClosureGuardedPromote
import LogicUnity.CrossRepo.JointPinsClosureOpenBand

/-!
# Promote marked responses through a quiet level with separated pairs allowed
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}

theorem ProperBand.promote_low (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : SpacedInputs hreg d a c)
    (M : Motion (o) p d a) (N : Motion (o) r d b) (L : LayerEnd a b)
    (e : E n x y) (V : y n < δ) (k : y n ≤ c) (h : i < n) (g : a ≤ x i)
    (l : x i ≤ j) (t' : j < y n) (J : ¬AnyMotion (o) d j)
    (R : Marked (Response n x y E E) (y n) d d) (H : FixThrough d n x y) :
    FixThrough a n x y := by
  have Y := (e.shape.right _ _ h le_rfl).le.trans k
  rcases lt_or_ge (x i) b with w|w
  · exact B.finite_promote hreg U e V h ((L.all _ w).resolve_left g.not_gt) Y R
  have m := (w.trans l).lt_of_ne fun z => J ⟨_,z ▸ N⟩
  have j' := t'.le.trans k
  by_cases X : ∃ z, b < z ∧ z ≤ j ∧ AnyMotion (o) d z
  · obtain ⟨z,f,o',s',A⟩ := X
    have q' := o'.lt_of_ne fun z => J ⟨_,z ▸ A⟩
    have G := B.guard_after hreg M K A (o'.trans j') N L.lt f
      ((le_of_not_gt ((U.immediate hreg N).2 f)).trans A.hi.le)
    exact B.guarded_promote hreg U G.anchor A.hi.le e V
      ((le_of_not_gt ((U.immediate hreg A).2 q')).trans_lt t') h g (.inr k) Y H
  have F := B.guard_last hreg U M K N L.lt (m.le.trans j') (v:=j)
    (fun z i t => le_of_not_gt fun v => X ⟨z,v,t,i⟩)
  exact B.guarded_promote hreg U F.anchor N.hi.le e V
    ((le_of_not_gt ((U.immediate hreg N).2 m)).trans_lt t') h g
    (.inl ⟨w.trans (e.shape.le _ h.le),le_min l (l.trans j')⟩) Y H

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.promote_low
