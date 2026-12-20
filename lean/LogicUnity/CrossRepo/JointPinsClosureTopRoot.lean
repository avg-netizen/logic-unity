import LogicUnity.CrossRepo.JointPinsClosureRootFinish
import LogicUnity.CrossRepo.JointPinsClosureShieldedFinal
import LogicUnity.CrossRepo.JointPinsClosureShieldedPass
import LogicUnity.CrossRepo.JointPinsClosureWideUnique

/-!
# The last moving input reaches the entire obstruction endpoint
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

/-- The only remaining case if the last input admits no exit. -/
structure TopRoot (q d a p t δ b r u w j k : Ω) : Prop extends
    ControlledBase hreg q d a p t t δ b r u w t j where
  earlier : EarlierRoots hreg q d a p t t δ b r u w t j
  end_motion : Motion (o) k d j
  room : k < t
  covers : Reach j t

theorem ShieldedWindow.forced_top (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (N : ∀ j l k, ¬ShieldedExit hreg q d a p c t δ b r u w v j l k) :
    c = t ∧ v = t ∧ ∃ j k, TopRoot hreg q d a p t δ b r u w j k := by
  obtain ⟨j,g,V,⟨k,M⟩,J,A⟩ := D.last_motion hreg
  rcases g.eq_or_lt with rfl|G
  · exact (N _ _ _ (D.same_exit hreg J)).elim
  have L : ¬Step j := fun Y => N _ _ _ (D.step_last hreg A M G V Y J)
  have B := A.base hreg D V G L ⟨_,M⟩
  obtain ⟨l,X,R⟩ := B.top_reach hreg
  have Q : ¬(l < t ∨ k = l) := fun h => N _ _ _ (B.exit_of_end hreg A M J X R h)
  have H : Reach j l := R.1
  have K := B.capped hreg H
  have Z := le_of_not_gt (mt Or.inl Q)
  have W := (D.upper hreg).antisymm (Z.trans K)
  have Y := D.band.high.antisymm ((Z.trans K).trans D.inside)
  have E := (K.trans (D.upper hreg)).antisymm Z
  have U := (le_of_not_gt ((D.stuck.immediate hreg M).2 X)).lt_of_ne (mt Or.inr Q)
  subst l v c
  exact ⟨rfl,rfl,_,_,B,A,M,U,H⟩

open JointPinsClosureOverlapWide

theorem ProperBand.forced_top (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorWideDoubles q d t δ)
    (N : ¬WideDoubled d t δ) :
    c = t ∧ ∃ b r u w j k, TopRoot hreg q d a p t δ b r u w j k := by
  obtain ⟨b,r,u,w,v,D,A⟩ := B.greatest_window hreg U M J (B.unique_inputs hreg U M K)
    (fun H => N (wideDoubled_of_double (.of_passable H)))
  obtain ⟨E,_,j,k,T⟩ := D.forced_top hreg fun _ _ _ T => N (T.forces_wide hreg A)
  exact ⟨E,_,_,_,_,_,_,T⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.forced_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.forced_top
