import LogicUnity.CrossRepo.JointPinsClosureShieldedLift

/-!
# The greatest moving limit with cofinal fixed levels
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

def HasShields (q d a p c t δ b r j : Ω) :=
  ∃ w, ShieldedInput hreg q d a p c t δ b r j w

theorem ProperBand.greatest_shield (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : UniqueInputs hreg d a c)
    (J : LeastObstructionBound δ) (M : Motion (o) p d a)
    (L : LayerEnd a b) (N : Motion (o) r d b) (k : b ≤ c) :
    ∃ u, IsGreatest {z | HasShields hreg q d a p c t δ b r z} u := by
  let T := {z | HasShields hreg q d a p c t δ b r z}
  have C' : c ∈ upperBounds T := by
    rintro z ⟨_,H⟩
    exact H.low
  obtain ⟨u,V,G⟩ := (@wellFounded_lt Ω _ _).has_min (upperBounds T) ⟨_,C'⟩
  refine ⟨u,?_,V⟩
  by_contra D
  have H : b ∈ T := ⟨_,B.first_shielded hreg U K J M L N k⟩
  have s := (V H).lt_of_ne fun e => D (e ▸ H)
  have Z (z) (g : z < u) : ∃ w, z < w ∧ w < u ∧ HasShields hreg q d a p c t δ b r w := by
    have Y : ¬∀ w ∈ T, w ≤ z := fun y => G _ (show z ∈ upperBounds T from fun w => y w) g
    push Not at Y
    obtain ⟨w,W,h⟩ := Y
    exact ⟨w,h,(V W).lt_of_ne (fun e => D (e ▸ W)),W⟩
  obtain ⟨_,l,g,_⟩ := Z _ s
  have h := (le_of_not_gt ((U.immediate hreg N).2 l)).trans_lt g
  refine D (B.shielded_sup hreg U K J M L N h (le_of_not_gt (G _ C')) ?_ ?_)
  · intro z g
    obtain ⟨_,i,y,_,D⟩ := Z _ g
    exact ⟨_,i,y,_,D.motion⟩
  intro z g
  obtain ⟨_,i,y,_,D⟩ := Z _ g
  obtain ⟨_,x',a',l',T'⟩ := D.shields _ i
  exact ⟨_,x',a',l'.trans y,T'⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.greatest_shield
