import LogicUnity.CrossRepo.DotJointPinsReachLimitCeilingTest
import LogicUnity.CrossRepo.DotJointPinsReachLimitHorizonCover

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitAdaptiveCover
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitLocalCover DotJointPinsReachLimitHorizonCover
open DotJointPinsReachLimitLocalOriginCap DotJointPinsReachLimitCeilingTest
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {z d p q r t δ j u v l : Ω} {n i : ℕ} {x y : ℕ → Ω}

def AdaptiveCover (z d p u j t δ : Ω) :=
  ChainCover d p u j δ ∨
    ∃ a l, FiniteLayer a u ∧ u ≤ l ∧ l < j ∧ Reach a l ∧
      AnchoredBefore d p l j ∧ SourceRow z d a t δ

theorem AdaptiveCover.ceiling (T : AdaptiveCover z d p u j t δ) :
    ∃ l, u ≤ l ∧ l < j ∧ AnchoredBefore d p l j := by
  rcases T with ⟨l,L,J,W,_⟩|⟨a,l,F,L,J,R,W,Row⟩
  · exact ⟨l,L,J,W⟩
  exact ⟨l,L,J,W⟩

theorem AdaptiveCover.next (T : AdaptiveCover z d p u j t δ)
    (K : u ⋖ v) (V : v < j) (P : p ≤ u) : AdaptiveCover z d p v j t δ := by
  rcases T with T|⟨a,l,F,L,J,R,W,Row⟩
  · exact .inl (T.next K V P)
  rcases le_or_gt v l with H|H
  · exact .inr ⟨a,l,F.next K,H,J,R,W,Row⟩
  have E := L.antisymm (K.le_of_lt H)
  have W' : AnchoredBefore d p u j := E.symm ▸ W
  exact .inl ((ChainCover.self W' (E.trans_lt J)).next K V P)

include hreg in
theorem AdaptiveCover.fixed_or_escape
    (U : QuietObstruction q d t δ) (e : E n x y) (V : y n < δ)
    (H : j ≤ y n) (s : i < n) (T : AdaptiveCover (o) d r (x i) j t δ)
    (Stop : ChainStop d r (x i) (y n)) (dr : d ≤ r) (rX : r ≤ x i)
    (Xj : x i < j) (B : j ≤ t) (Y : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d) (P : LocalMarker d r n x y) :
    x i = y i ∨ SourceEscape (o) d j n x y i := by
  rcases T with Old|⟨a,l,F,L,Lj,R,Anc,Row⟩
  · exact .inl (chain_cover_fixed_local hreg U e V H s Old Stop dr rX Xj B M P)
  rcases anchored_horizon_fixed_or_escape hreg U e V H s F L R Lj Anc Row Stop dr rX Y M P
    with Eq|Esc
  · exact .inl Eq
  obtain ⟨b,H,P,N⟩ := Esc.unmarked
  exact .inr ⟨Esc.step,Esc.active,b,H.trans (F.le.trans Xj.le),P,N⟩

#print axioms AdaptiveCover.ceiling
#print axioms AdaptiveCover.next
#print axioms AdaptiveCover.fixed_or_escape
end LogicUnity.CrossRepo.DotJointPinsReachLimitAdaptiveCover
