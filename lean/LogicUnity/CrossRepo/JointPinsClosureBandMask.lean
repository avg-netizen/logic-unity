import LogicUnity.CrossRepo.JointPinsClosureOverlapReflection
import LogicUnity.CrossRepo.JointPinsClosureBandSpacing

/-!
# Finite support control at a later input, a last input, or a finite tail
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

theorem ProperBand.pair (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (K : PriorDoubles q d t δ) (N : AnyMotion (o) d v)
    (k : v ≤ c) (g : a < u) (l : u < v) (R : Reach u v) :
    ∃ w j, Overlap hreg q d a p c t δ u w v j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨j,N⟩ := N
  obtain ⟨w,H⟩ := exists_covBy_of_noMaxOrder u
  exact ⟨_,_,B,U,K,M,pull_reach hreg N R (M.1.trans g) H,N,l,k,R.param g⟩

theorem ProperBand.spaced (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (K : PriorDoubles q d t δ) : SpacedInputs hreg d a c := by
  intro u v j N k g l R
  obtain ⟨_,_,D⟩ := B.pair hreg U M K N k g l R
  exact fun p h => D.empty hreg p h

theorem ProperBand.guard_finite (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
     (P : PriorDoubles q d t δ) (N : Motion (o) w d u)
    (L : LayerEnd a u) (k : u ≤ c) (V : FiniteLayer u v) (Z : v ≤ c) :
    InputGuard d a u w v := by
  refine B.guard hreg M N L.lt k ⟨∅,by simp,?_⟩
  intro F I s f H _ _ m Y fa l R
  rcases lt_trichotomy (f a) u with h|h|h
  · exact ((L.all _ h).resolve_left fa.not_gt).no_reach fa l R
  · rw [h] at R l
    obtain ⟨s',H'⟩ := Y
    have D : Overlap hreg q d a p c t δ u w (f u) s' :=
      ⟨B,U,P,M,N,H',l,m.trans Z,R.param L.lt⟩
    exact D.no_final_layer hreg R L
  exact (V.lower h.le (l.le.trans m)).no_reach h l R

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.guard_finite

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.pair
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.spaced
