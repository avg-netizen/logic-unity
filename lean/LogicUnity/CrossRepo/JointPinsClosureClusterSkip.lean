import LogicUnity.CrossRepo.JointPinsClosureInnerSingle

/-!
# A positive copy of the window skips the first cofinal point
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
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
variable (D : InnerCluster hreg q d a p c t δ b r u w v j l)
include D

theorem InnerCluster.skip (P : PosCopy k d F f) (O : o ∈ F) (X : d ∈ F)
    (A : a ∈ F) (B : p ∈ F) (U : u ∈ F) (W : w ∈ F) : f d ≠ l := by
  intro E
  have M := D.first.map P O X A B
  have N := D.motion.map P O X U W
  have R : Reach (f d) (f u) := P.keep _ _ _
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower D.motion.1.le (D.low.trans D.band.high))
    (fun _ _ => ⟨X,U⟩)
  rw [E] at M N R
  have H : p ≤ u := le_of_not_gt (D.band.step.2 (D.start hreg))
  have V : f p ≤ f u := H.eq_or_lt.elim (fun t => (congrArg f t).le)
    (fun g => (P.mono _ B _ U g).le)
  exact D.single hreg M N (R.lower (M.1.trans M.hi).le V) R (V.trans_lt N.hi)

theorem InnerCluster.past (H : l ⋖ k) : Avoids hreg d a p u w v k := by
  intro s F f P O X A B U W m z
  have g := D.avoids P O X A B U W m z
  have V : l ≤ f d := by
    rcases g.eq_or_lt with e|e
    · exact (D.skip_mover hreg P O X A U W m z (e ▸ D.active)).elim
    exact le_of_not_gt fun y =>
      D.skip_inner hreg P O X A B U (D.inner_before hreg e y)
  exact le_of_not_gt (H.2 (V.lt_of_ne (Ne.symm (D.skip hreg P O X A B U W))))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerCluster.skip
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerCluster.past
