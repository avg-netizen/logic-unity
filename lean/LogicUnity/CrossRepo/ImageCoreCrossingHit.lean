import LogicUnity.CrossRepo.ImageCoreCrossingLimit

/-!
# First crossings are attained at the loss limit
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T

theorem FirstLossCrossing.at_limit (H : FirstLossCrossing reg r d) :
    ∃ x y, r ≤ x ∧ x < d ∧ Fact [x,y,d] 1 := by
  let S := {z | d ≤ z ∧ ∃ x y, r ≤ x ∧ x < d ∧ Fact [x,y,z] 1}
  have E : S.Nonempty := by
    obtain ⟨x,y,z,u,v,t,h⟩ := H.hit
    exact ⟨z,t,x,y,u,v,h⟩
  let z := wellFounded_lt.min S E
  have M : z ∈ S := wellFounded_lt.min_mem S E
  obtain ⟨dz,x,y,k,l,h⟩ := M
  obtain ⟨b,q,B,bx,_,yq,e,R,U⟩ := H.zone reg k l dz h
  have J : CrossingZone reg r b q d := ⟨H,B,R,U,e⟩
  have C : ClearBelow r d z := fun a c w j p g m t =>
    wellFounded_lt.not_lt_min S (show w ∈ S from ⟨g,a,c,j,p,t⟩) m
  exact ⟨x,y,k,l,J.to_limit reg C bx ((lt_crest reg y).trans_le yq) dz h⟩

theorem UnitLoss.core_of_no_limit_roof (s : NextCut D r) (u : UnitLoss reg T r)
    (K : ∀ d, r < d → d ≤ P → LossLimit reg d →
      ∀ x y, r ≤ x → x < d → ¬Fact [x,y,d] 1) : PosCoreI P := by
  by_contra v
  obtain ⟨d,H⟩ := u.first_crossing reg s v
  obtain ⟨x,y,h,k,m⟩ := H.at_limit reg
  exact K d H.past H.upper H.supply x y h k m

#print axioms FirstLossCrossing.at_limit
#print axioms UnitLoss.core_of_no_limit_roof

end LogicUnity.CrossRepo.ImageCoreCofinalLift
