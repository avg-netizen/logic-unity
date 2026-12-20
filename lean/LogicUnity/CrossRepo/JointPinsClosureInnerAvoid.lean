import LogicUnity.CrossRepo.JointPinsClosureInnerTest
import LogicUnity.CrossRepo.JointPinsClosureWindowLift

/-!
# Ruling out displacement to the interior by copying the first motion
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

/-- No point strictly between the anchor and this start reaches the start. -/
def FreeStart (u j : Ω) := ∀ y, u < y → y < j → ¬Reach y j

theorem first_reaching (h : u < j) :
    ∃ x, u < x ∧ FreeStart u x ∧ Reach x j := by
  obtain ⟨x,⟨g,R⟩,N⟩ := (@wellFounded_lt Ω _ _).has_min
    {x | u < x ∧ Reach x j} ⟨j,h,reach_refl _⟩
  exact ⟨x,g,fun _ b v T => N _ ⟨b,reach_trans T R⟩ v,R⟩

theorem FreeStart.before (Z : FreeStart u j) (g : u < k) (h : k < j) (R : Reach k l) :
    l < j := lt_of_not_ge fun m => Z _ g h (R.lower h.le m)

variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.free (M : AnyMotion (o) d j) (G : u < j) (V : j ≤ v) :
    FreeStart u j := by
  intro z g h R
  exact g.ne' (D.unique M (V.trans D.inside) (D.start hreg) G
    ((D.reach hreg).lower G.le V) ((D.start hreg).trans g) h R)

theorem ShieldedWindow.skip_inner (P : PosCopy l d F f)
    (O : o ∈ F) (X : d ∈ F) (A : a ∈ F) (B : p ∈ F) (U : u ∈ F)
    (H : InnerControl k (f d)) : False := by
  have R : Reach (f d) (f u) := P.keep _ _ _
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower D.motion.1.le (D.low.trans D.band.high))
    (fun _ _ => ⟨X,U⟩)
  have L : p ≤ u := le_of_not_gt (D.band.step.2 (D.start hreg))
  exact H.no_move R (D.first.map P O X A B) (L.eq_or_lt.elim
    (fun e => (congrArg f e).le) (fun g => (P.mono _ B _ U g).le))

theorem ShieldedWindow.avoids_of_inner
    (Q : ∀ y, u < y → y < j → ¬Step y → AnyMotion (o) d y ∨ ∃ k, InnerControl k y) :
    Avoids hreg d a p u w v j := by
  intro s F f P O X A B U W m z
  have g := (D.skips hreg P O X A U W m z).1
  refine le_of_not_gt fun h => ?_
  rcases Q _ g h (D.skip_step hreg P X U) with M|⟨k,T⟩
  · exact D.skip_mover hreg P O X A U W m z M
  exact D.skip_inner hreg P O X A B U T

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_reaching
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.free
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.skip_inner
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.avoids_of_inner
