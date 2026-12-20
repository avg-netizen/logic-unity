import LogicUnity.CrossRepo.JointPinsClosureClusterSkip
import LogicUnity.CrossRepo.JointPinsClosureInfiniteGap

/-!
# A strict gap forces an internal cofinal family which copies of the anchor must skip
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

open JointPinsClosureOverlapWide

theorem ProperBand.inner_cluster_of_failure (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorWideDoubles q d t δ)
    (N : ¬WideDoubled d t δ) :
    ∃ b r u w v j l, InnerCluster hreg q d a p c t δ b r u w v j l ∧
      ∀ z, HasShields hreg q d a p c t δ b r z → z ≤ u := by
  obtain ⟨b,r,u,w,v,D,A⟩ := B.greatest_window hreg U M J (B.unique_inputs hreg U M K)
    (fun H => N (wideDoubled_of_double (.of_passable H)))
  obtain ⟨j,l,T⟩ := D.cluster hreg fun _ _ _ T => N (T.forces_wide hreg A)
  exact ⟨_,_,_,_,_,_,_,T,A⟩

theorem inner_cluster_in_gap (gap : S < C) :
    ∃ q d a p c t δ b r u w v j l k, δ ≤ S ∧ LeastObstructionBound δ ∧
      ¬WideDoubled d t δ ∧ InnerCluster hreg q d a p c t δ b r u w v j l ∧
      u < j ∧ j < l ∧ l < v ∧ Reach j l ∧ ReachCofinal l l ∧
      (∀ z, u < z → z < l → ¬ReachCofinal z z) ∧
      l ⋖ k ∧ Reach l k ∧ InputRigid (o) l ∧ Avoids hreg d a p u w v k ∧
      (∀ z, j < z → z < l → InnerControl j z) ∧
      ∀ z, HasShields hreg q d a p c t δ b r z → z ≤ u := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := first_unwide hreg V.minimal V.base e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨b,r,u,w,v,j,l,D,A⟩ := B.inner_cluster_of_failure hreg U M J K N
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder l
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,J,N,D,D.roof.lt,D.lt,D.upper_lt hreg,
    D.inside_reach,D.cofinal,D.first_cofinal,H,D.cofinal.advance D.lt H,D.rigid hreg,
    D.past hreg H,fun _ => D.inner_before hreg,A⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.inner_cluster_of_failure
#print axioms LogicUnity.CrossRepo.JointPinsClosure.inner_cluster_in_gap
