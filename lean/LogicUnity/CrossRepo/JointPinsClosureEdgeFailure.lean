import LogicUnity.CrossRepo.JointPinsClosureEdgeException

/-!
# A gap forces an adjacent interval between the failed action and the last moving input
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

theorem edge_failure_in_gap (gap : S < C) :
    ∃ q d a p t δ b r u w s x y k, δ ≤ S ∧ PriorPassages EdgeActions q d t δ ∧
      CappedEnd hreg q d a p t t δ b r u w w ∧
      Passage d a w t δ ∧ InnerSteps a w ∧ EdgeActions a k ∧
      Motion a s x y ∧ y ⋖ s ∧ s ⋖ k ∧ k ⋖ u ∧ Age a s k ∧ PrefixLevel a k ∧
      ∃ z, b ≤ z ∧ z < s ∧ AnyMotion (o) d z ∧ Age a z k := by
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := V.minimal.first_unpassed hreg V.base EdgeActions e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨b,r,u,w,v,D,rfl,R,T,A,_,Y⟩ := B.edge_pass hreg U M J K N
  unfold EdgeActions at Y
  push Not at Y
  obtain ⟨s,x,y,k,P,i,j,Z,_⟩ := Y
  have F := D.base
  obtain ⟨e,f,g,L,W⟩ :=
    B.edge_exception hreg U K M F.layer F.next ⟨_,F.motion⟩ F.low F.step P i j Z
  obtain rfl := le_antisymm A.le (((L.next g).next F.step).blocks A le_rfl)
  have J' : EdgeActions a k := by
    intro s' x' y' k' P' i' j' Z'
    obtain ⟨_,_,g',_⟩ :=
      B.edge_exception hreg U K M F.layer F.next ⟨_,F.motion⟩ F.low F.step P' i' (j'.trans j) Z'
    exact g'.2 j' g.lt
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,K,D,R,T,J',P,e,f,g,Z,L,W⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.edge_failure_in_gap
