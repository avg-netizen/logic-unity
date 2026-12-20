import LogicUnity.CrossRepo.JointPinsClosureWindowPast
import LogicUnity.CrossRepo.JointPinsClosureShieldedDouble

/-!
# A cutoff beyond the last motion roof still gives a wider passage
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

open JointPinsClosureOverlapWide

theorem ShieldedWindow.later_exit (g : u < j) (M : Motion (o) k d j)
    (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j)
    (K : k ≤ l) (V : l ≤ v) (H : PrefixLevel u l)
    (B : ∀ z, u ≤ z → z < l → BlockThrough d u z l)
    (Z : ∀ z, u ≤ z → z < l → ¬Step z → AnyMotion (o) d z) :
    ShieldedExit hreg q d a p c t δ b r u w v j l k := by
  have U := M.hi.le.trans (K.trans V)
  have t := U.trans D.inside
  have Q := D.band.pre_guard hreg
    (D.band.pair_guard hreg D.first D.unique M (D.start hreg) g t
      ((D.reach hreg).lower g.le U))
    (D.start hreg) g.le t M.hi.le
  refine D.exit_from_blocks g.le M U (fun A => J _ A) H (fun h => B _ h) ?_
    (fun P O X A _ => D.past_limits hreg Z P O X A) K (.inr V)
  intro z _
  obtain ⟨A,L,T⟩ := Q
  exact ⟨A,fun _ m => (L _ m).trans K,fun _ I _ _ P m =>
    T _ I _ _ P (m.trans (min_le_right _ _))⟩

omit D in
theorem ShieldedExit.forces_wide {edge : Ω}
    (T : ShieldedExit hreg q d a p c t δ b r u w v j l edge)
    (A : ∀ z, HasShields hreg q d a p c t δ b r z → z ≤ u) :
    WideDoubled d t δ := by
  rcases (T.upper hreg).eq_or_lt with e|e
  · subst v
    exact ⟨_,_,T.wide_double hreg⟩
  obtain ⟨_,_,_,P,_⟩ := T.early hreg e A
  exact wideDoubled_of_double ⟨_,_,P.double⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.later_exit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.forces_wide
