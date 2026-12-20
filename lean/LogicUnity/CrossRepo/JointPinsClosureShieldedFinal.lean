import LogicUnity.CrossRepo.JointPinsClosureShieldedTop

/-!
# Bounding the guard at a finite distance past the last reachable input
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

theorem ShieldedWindow.near_guard
    (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ u)
    (T : FiniteLayer v j) : InputGuard d a u w (min j c) := by
  have G := D.start hreg
  obtain ⟨A,L,Y⟩ := D.band.unique_last hreg D.stuck D.first D.unique D.motion G D.low J
  refine D.band.guard hreg D.first D.motion G D.low ⟨A,L,?_⟩
  intro F I s f H _ K m _ fa l R
  have g : v < f u := by
    by_contra! k
    have W := Y _ I _ _ H (le_min k (m.trans (min_le_right _ _)))
    exact K.elim (fun h => fa.not_ge (W.1 h)) W.2
  rcases le_or_gt (f a) v with h|h
  · exact g.not_ge (D.level.blocks (R.param fa) h)
  exact (T.lower h.le (l.le.trans (m.trans (min_le_left _ _)))).no_reach h l R

theorem ShieldedWindow.same_exit
    (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ u) :
    ShieldedExit hreg q d a p c t δ b r u w v u w := by
  refine D.immediate_exit le_rfl D.motion (D.up hreg).le (fun M => J _ M)
    ((PrefixLevel.base _).next D.step) (fun g l => (le_antisymm l g).symm ▸ InputBlock.base d u)
    (fun L => D.near_guard hreg J L) ?_
  intro l F f H O X _ U W m p
  refine le_of_not_gt (D.step.2 (p.lt_of_ne ?_))
  intro z
  have M := D.motion.map H O X U W
  rw [H.fix _ O D.first.lo,←z] at M
  exact M.1.not_ge (J _ (moves_chain hreg ⟨_,D.motion⟩ ⟨_,M⟩) m)

theorem ShieldedWindow.last_above (K : SpacedInputs hreg d a c) (G : u < u') (M : AnyMotion (o) d u')
    (X : AnyMotion (o) d j) (H : j ≤ v) : j ≤ u' :=
  le_of_not_gt fun z => K X (H.trans D.inside) (D.start hreg) (G.trans z)
    ((D.reach hreg).lower (G.trans z).le H) G z M

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.near_guard
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.same_exit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.last_above
