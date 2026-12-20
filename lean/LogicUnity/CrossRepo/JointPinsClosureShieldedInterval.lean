import LogicUnity.CrossRepo.JointPinsClosureShieldedLimit

/-!
# The first prefix level above a shielded limit input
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

structure ShieldedWindow (q d a p c t δ b r u w v : Ω) : Prop extends
    ShieldedInput hreg q d a p c t δ b r u w where
  age : Age a w v
  inside : v ≤ c
  level : PrefixLevel a v

theorem ShieldedInput.window (D : ShieldedInput hreg q d a p c t δ b r u w) :
    ∃ v, ShieldedWindow hreg q d a p c t δ b r u w v := by
  have c' : PrefixLevel a c := by
    obtain ⟨A,L,J⟩ := D.band.level
    exact ⟨A,L,fun _ X _ _ _ H V =>
      J _ X _ _ _ H (fun _ m g => V _ m (g.trans D.first.1.le))⟩
  have z := D.room hreg
  obtain ⟨s,⟨l,L⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {s | w ≤ s ∧ PrefixLevel a s} ⟨c,z,c'⟩
  have A := age_no_level hreg ((D.start hreg).trans D.step.lt) l
    (fun _ g h V => K _ ⟨g,V⟩ h)
  exact ⟨s,D,A,le_of_not_gt (K _ ⟨z,c'⟩),L⟩

variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.upper : v ≤ t := D.inside.trans D.band.high

theorem ShieldedWindow.bound : v < δ := (D.upper hreg).trans_lt D.stuck.base.bound

theorem ShieldedWindow.up : u < v := D.step.lt.trans_le D.age.le

theorem ShieldedWindow.no_age (h : j < u) : ¬Age a j u := D.clear hreg h

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedInput.window
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.upper
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.bound
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.up
