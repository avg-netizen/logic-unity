import LogicUnity.CrossRepo.JointPinsClosureWindowInterior

/-!
# Images of the lower start avoid both successors and moving inputs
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
variable {u' w' : Ω}
variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.skip_mover (P : PosCopy l d F f)
    (O : o ∈ F) (X : d ∈ F) (A : a ∈ F) (U : u ∈ F) (W : w ∈ F)
    (m : f u ≤ v) (z : u ≤ f d) : ¬AnyMotion (o) d (f d) := by
  intro R
  have M := D.motion.map P O X U W
  rw [P.fix _ O D.first.lo] at M
  have N := moves_chain hreg R ⟨_,M⟩
  have h := z.trans_lt (P.mono _ X _ A D.first.1)
  have g := P.mono _ A _ U (D.start hreg)
  have Q : Reach (f a) (f u) := P.keep _ _ _
    (Reach.lower D.band.top.1 (D.start hreg).le D.low) (fun _ _ => ⟨A,U⟩)
  exact h.ne (D.unique N (m.trans D.inside) (D.start hreg) (h.trans g)
    ((D.reach hreg).lower (h.trans g).le m) ((D.start hreg).trans h) g Q).symm

theorem ShieldedWindow.skip_step (P : PosCopy l d F f) (X : d ∈ F) (U : u ∈ F) :
    ¬Step (f d) := by
  have R : Reach (f d) (f u) := P.keep _ _ _
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower D.motion.1.le (D.low.trans D.band.high))
    (fun _ _ => ⟨X,U⟩)
  exact no_step_of_reach R (P.mono _ X _ U D.motion.1)

theorem ShieldedWindow.past_limits (H : ∀ j, u ≤ j → j < k → ¬Step j → AnyMotion (o) d j)
    (P : PosCopy l d F f) (O : o ∈ F) (X : d ∈ F) (A : a ∈ F) (U : u ∈ F) (W : w ∈ F)
    (m : f u ≤ v) (z : u ≤ f d) : k ≤ f d :=
  le_of_not_gt fun g => D.skip_mover hreg P O X A U W m z
    (H _ z g (D.skip_step hreg P X U))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.skip_mover
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.skip_step
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.past_limits
