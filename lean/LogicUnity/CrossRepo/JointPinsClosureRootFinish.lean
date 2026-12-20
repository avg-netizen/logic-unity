import LogicUnity.CrossRepo.JointPinsClosureRootEnd

/-!
# A greatest moving input exits unless it reaches the whole endpoint beyond one step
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
variable (D : ControlledBase hreg q d a p c t δ b r u w v j)
include D

theorem ControlledBase.exit_of_end
    (A : EarlierRoots hreg q d a p c t δ b r u w v j)
    (M : Motion (o) k d j) (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j)
    (g : j < l) (R : IsGreatest {z | Reach j z} l)
    (X : l < t ∨ k = l) : ShieldedExit hreg q d a p c t δ b r u w v j l k := by
  have V := D.capped hreg (show Reach j l from R.1)
  have H := D.stuck.immediate hreg M
  have K := le_of_not_gt (H.2 g)
  have U := A.lifts hreg D.toShieldedWindow D.within
  have G := D.roof.lt
  have Z := D.free hreg D.active G D.within
  have P := D.end_test hreg U g R
  have Y := P.level D.motion.1 (G.le.trans g.le)
  have E := D.within.trans D.inside
  have L := D.band.pre_guard hreg
    (D.band.pair_guard hreg D.first D.unique M (D.start hreg) G E (D.reached hreg))
    (D.start hreg) G.le E M.hi.le
  refine ⟨D.toShieldedWindow,G.le,M,D.within,fun N => J _ N,Y,?_,?_,?_,K,.inr V⟩
  · intro z h p
    rcases lt_or_ge z j with m|m
    · obtain ⟨_,b,T⟩ := A.cover hreg D.toShieldedWindow Z D.within h m
      exact T.pair (b.trans g).le
    refine ⟨_,p.le,le_rfl,P,?_⟩
    intro n x y i e s r t' b
    have w := m.trans_eq r.symm
    rcases X with Q|rfl
    · exact D.quiet hreg R Q e s w t' b
    exact D.narrow_quiet hreg R.1 H e s w t'
  · intro z _
    obtain ⟨F,W,I⟩ := L
    exact ⟨F,fun _ m => (W _ m).trans K,fun _ H _ _ P m =>
      I _ H _ _ P (m.trans (min_le_right _ _))⟩
  intro z h b m
  rcases lt_or_ge z j with r|r
  · exact (A.stop hreg D.toShieldedWindow Z D.within b r
      (g.trans m).le (.inl (g.trans m))).pass hreg
  rcases X with Q|rfl
  · exact D.past_end hreg R Q H g Z r m
  exact D.past_step hreg M Z r

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.exit_of_end
