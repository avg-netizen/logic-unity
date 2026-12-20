import LogicUnity.CrossRepo.JointPinsClosureWindowCluster
import LogicUnity.CrossRepo.JointPinsClosureWideUnique
import LogicUnity.CrossRepo.JointPinsClosureShieldedDouble

/-!
# A first wider failure forces accumulation of movers in a single reachable interval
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

open JointPinsClosureOverlapWide

theorem ProperBand.cluster_of_failure (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorWideDoubles q d t δ)
    (N : ¬WideDoubled d t δ) :
    ∃ b r u w v j, FirstCluster hreg q d a p c t δ b r u w v j ∧
      ∀ z, HasShields hreg q d a p c t δ b r z → z ≤ u := by
  obtain ⟨b,r,u,w,v,D,A⟩ := B.greatest_window hreg U M J (B.unique_inputs hreg U M K)
    (fun H => N (wideDoubled_of_double (.of_passable H)))
  rcases D.exit_or_accum hreg with ⟨u',w',V⟩|⟨j,s,T,L⟩
  · exfalso
    apply N
    rcases (V.upper hreg).eq_or_lt with g|g
    · subst v
      exact ⟨_,_,V.wide_double hreg⟩
    obtain ⟨_,_,_,P,_⟩ := V.early hreg g A
    exact wideDoubled_of_double ⟨_,_,P.double⟩
  exact ⟨_,_,_,_,_,_,⟨D,s,T,L⟩,A⟩

theorem FirstCluster.overlap (D : FirstCluster hreg q d a p c t δ b r u w v j)
    (K : PriorWideDoubles q d t δ) (H : j ⋖ k) :
    WideOverlap hreg q d a p c t δ u w j k := by
  obtain ⟨_,M⟩ := D.moving hreg
  exact ⟨D.band,D.stuck,K,D.first,D.motion,M.trim H,D.lt hreg,D.within.trans D.inside,
    (D.reached hreg).param (D.start hreg)⟩

theorem FirstCluster.levels (D : FirstCluster hreg q d a p c t δ b r u w v j)
    (K : PriorWideDoubles q d t δ) (L : k < j) :
    ∃ z, k < z ∧ z < j ∧ PrefixLevel u z := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨w',H⟩ := exists_covBy_of_noMaxOrder j
  obtain ⟨x,h,b,_,M⟩ := D.acc.2 _ (max_lt (D.lt hreg) L)
  obtain ⟨g,y⟩ := max_lt_iff.mp h
  obtain ⟨z,s,t,T⟩ := wide_levels hreg (D.overlap hreg K H) (D.reached hreg) M g b
  exact ⟨_,(y.trans M.hi).trans_le s,t,T⟩

theorem first_cluster_in_gap (gap : S < C) :
    ∃ q d a p c t δ b r u w v j k l, δ ≤ S ∧ LeastObstructionBound δ ∧
      ¬WideDoubled d t δ ∧ FirstCluster hreg q d a p c t δ b r u w v j ∧
      WideOverlap hreg q d a p c t δ u w j k ∧
      j ⋖ k ∧ k ⋖ l ∧ Reach u j ∧ Reach j k ∧ (∀ z, Reach j z → z ≤ l) ∧
      (∀ z < j, ∃ x, z < x ∧ x < j ∧ PrefixLevel u x) ∧
      ∀ z, u < z → z < j → ¬Step z → AnyMotion (o) d z := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := first_unwide hreg V.minimal V.base e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨b,r,x,w,z,y,D,_⟩ := B.cluster_of_failure hreg U M J K N
  obtain ⟨k,Q⟩ := exists_covBy_of_noMaxOrder y
  obtain ⟨l,H⟩ := exists_covBy_of_noMaxOrder k
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,J,N,D,D.overlap hreg K Q,Q,H,D.reached hreg,
    D.step_up hreg Q,fun _ => D.two_cap hreg Q H,fun _ => D.levels hreg K,
    fun _ g k => (D.earlier hreg g.le k).2.2 g⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.cluster_of_failure
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstCluster.overlap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstCluster.levels
#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_cluster_in_gap
