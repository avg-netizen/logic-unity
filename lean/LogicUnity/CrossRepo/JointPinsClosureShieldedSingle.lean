import LogicUnity.CrossRepo.JointPinsClosureShieldedExit

/-!
# Ordinary separated intervals as a special case of exits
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

theorem ShieldedWindow.single (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (K : SeparatedInputs hreg d a c) : ShieldedInterval hreg q d a p c t δ b r u w v := by
  have J {j} (M : AnyMotion (o) d j) (k : j ≤ v) : j ≤ u :=
    le_of_not_gt fun l => K M (k.trans D.inside) (D.start hreg) l
      ((D.reach hreg).lower l.le k)
  refine ⟨D.immediate_exit le_rfl D.motion (D.up hreg).le (fun M => J M)
    ((PrefixLevel.base _).next D.step) (fun g l => (le_antisymm l g).symm ▸ InputBlock.base d u)
    ?_ ?_,K⟩
  · intro j _
    refine D.band.guard hreg D.first D.motion (D.start hreg) D.low ⟨∅,by simp,?_⟩
    intro F _ s f _ _ _ m V fa l R
    exact K V (m.trans (min_le_right _ _)) fa l R
  intro l F f H O X _ U W m p
  refine le_of_not_gt (D.step.2 (p.lt_of_ne ?_))
  intro z
  have M := D.motion.map H O X U W
  rw [H.fix _ O D.first.lo,←z] at M
  exact M.1.not_ge (J (moves_chain hreg ⟨_,D.motion⟩ ⟨_,M⟩) m)

theorem ShieldedInput.interval (D : ShieldedInput hreg q d a p c t δ b r u w)
    (K : SeparatedInputs hreg d a c) :
    ∃ v, ShieldedInterval hreg q d a p c t δ b r u w v := by
  obtain ⟨v,V⟩ := D.window hreg
  exact ⟨v,V.single hreg K⟩

theorem ShieldedInterval.no_last (D : ShieldedInterval hreg q d a p c t δ b r u w v) :
    ¬AnyMotion (o) d v := fun M => (D.up hreg).not_ge (D.last M le_rfl)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.single
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedInput.interval
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedInterval.no_last
