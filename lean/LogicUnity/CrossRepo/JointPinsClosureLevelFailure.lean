import LogicUnity.CrossRepo.JointPinsClosureInnerPassage

/-!
# The first failure of activated levels occurs immediately before the endpoint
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

theorem level_failure_in_gap (gap : S < C) :
    ∃ q d a p t δ b r u w v s x y, δ ≤ S ∧ PriorPassages LevelActions q d t δ ∧
      CappedEnd hreg q d a p t t δ b r u w v ∧
      Passage d a v t δ ∧ LevelActions a w ∧ Age a w v ∧ InnerSteps a v ∧
      w < s ∧ Motion a s x y ∧ y ⋖ s ∧ s ⋖ v ∧ Age a s v ∧
      ∀ t b c, Motion a t b c → t < s → PrefixLevel a t := by
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := V.minimal.first_unpassed hreg V.base LevelActions e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨b,r,u,w,v,D,rfl,R,T,A,H,Y⟩ := B.level_pass hreg U M J K N
  obtain ⟨s,x,y,Z⟩ := level_exception hreg T A D.level Y
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,K,D,R,T,A,H,Z⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.level_failure_in_gap
