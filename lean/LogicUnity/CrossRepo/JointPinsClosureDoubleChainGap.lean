import LogicUnity.CrossRepo.JointPinsClosureDoubleChain

/-!
# Cofinal ordinary failures together with a reachable overlapping pair and a moving limit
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

open JointPinsClosureTopChain

theorem double_chain_in_gap (gap : S < C) :
    ∃ q d a p c t δ u w v l, δ ≤ S ∧ LeastObstructionBound δ ∧
      QuietObstruction q d t δ ∧ ¬Doubled d t δ ∧
      Overlap hreg q d a p c t δ u w v l ∧ Reach u v ∧
      ((FiniteLayer u v ∧ IsGreatest {z | Reach v z} v) ∨
        (LayerEnd u v ∧ IsGreatest {z | Reach v z} l)) ∧
      (∀ j < u, ∃ z s, j < z ∧ z < u ∧ Motion (o) s d z ∧ z ⋖ s ∧ s < u ∧ Reach z s) ∧
      ∀ j < d, ∃ q' d' a' p' b' r' u' w' z, j < q' ∧ q' < d' ∧ w' < z ∧ z < d ∧
        QuietRegion q t δ q' ∧ QuietRegion q t δ z ∧
        PriorPassages (fun _ _ => True) q' d' t δ ∧ ¬Passable (fun _ _ => True) d' t δ ∧
        ShieldedInterval hreg q' d' a' p' t t δ b' r' u' w' t ∧ TopPassage d' a' u' w' t δ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,g,J,N,D,R,F,_⟩ := overlap_in_gap hreg gap
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,g,J,D.stuck,N,D,R,?_,?_,fun _ => D.earlier hreg J N⟩
  · exact F.imp (fun A => ⟨A,D.finite_top hreg A⟩) (fun A => ⟨A,D.second_top hreg A⟩)
  intro j h
  obtain ⟨_,_,m,s,M,W,V,H,_⟩ := D.cofinal_copy hreg R h (F := ∅) (by simp)
  exact ⟨_,_,m,s,M,W,V,H⟩

include hreg in
theorem high_output_above_boundary
    (U : JointPinsClosureStuckLimit.QuietBoundary q d t δ)
    (K : MinimalMixed t δ) (e : E n x y)
    (h : t < x n) (V : y n < δ) (s : i < n)
    (g : q < x i) (m : x i < y i) (b : y i ≤ t) : d < x i :=
  K.above_quiet hreg U.base e h V s g m b U.at_start (U.limit.reach hreg U.lt.le).2

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.double_chain_in_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.high_output_above_boundary
