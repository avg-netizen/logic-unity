import LogicUnity.CrossRepo.JointPinsClosureShieldedTop
import LogicUnity.CrossRepo.JointPinsClosureOverlapLength

/-!
# A gap forces an isolated reachable pair no farther than the first limit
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

theorem ShieldedInterval.doubled
    (D : ShieldedInterval hreg q d a p c t δ b r u w t) :
    Doubled d t δ := by
  have T := D.end_passage hreg rfl
  refine ⟨u,w,(D.motion.1.le),T.restart,?_,fun _ _ _ e h v _ j =>
    D.quiet_end hreg rfl e h v j⟩
  intro z g h R
  obtain rfl := D.end_gap hreg rfl g h R
  exact ⟨T,D.step,fun _ j => D.no_age hreg j⟩

theorem ProperBand.overlap_of_failure (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorDoubles q d t δ)
    (N : ¬Doubled d t δ) :
    ∃ u w v l, Overlap hreg q d a p c t δ u w v l ∧ Reach u v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Z : ¬SeparatedInputs hreg d a c := by
    intro H
    obtain ⟨_,_,_,_,_,D⟩ := B.separated_top hreg U M J H (fun E => N (.of_passable E))
    exact N (D.doubled hreg)
  unfold SeparatedInputs at Z
  push Not at Z
  obtain ⟨u,v,⟨l,Y⟩,k,g,h,R,_⟩ := Z
  obtain ⟨w,S'⟩ := exists_covBy_of_noMaxOrder u
  exact ⟨_,_,_,_,⟨B,U,K,M,pull_reach hreg Y R (M.1.trans g) S',Y,h,k,R.param g⟩,R⟩

theorem overlap_in_gap (gap : S < C) :
    ∃ q d a p c t δ u w v l, δ ≤ S ∧ LeastObstructionBound δ ∧ ¬Doubled d t δ ∧
      Overlap hreg q d a p c t δ u w v l ∧ Reach u v ∧
      (FiniteLayer u v ∨ LayerEnd u v) ∧ v < t := by
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := V.minimal.first_undoubled hreg V.base e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨_,_,_,_,D,R⟩ := B.overlap_of_failure hreg U M J K N
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,h,J,N,D,R,D.length hreg R,D.before_top hreg⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedInterval.doubled
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.overlap_of_failure
#print axioms LogicUnity.CrossRepo.JointPinsClosure.overlap_in_gap
