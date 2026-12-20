import LogicUnity.CrossRepo.JointPinsClosureSecondExact
import LogicUnity.CrossRepo.JointPinsClosureWindowCut

/-!
# A first wide failure needs movement beyond both stationary successors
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
variable (D : SecondCluster hreg q d a p c t δ b r u w v j)
include D

open JointPinsClosureOverlapWide

theorem SecondCluster.block_two (H : j ⋖ k) (G : k ⋖ l)
    (g : u ≤ z') (h : z' < l) : BlockThrough d u z' l := by
  classical
  rcases lt_or_ge z' j with p|p
  · exact (D.earlier hreg g p).1.through h
  let B : Finset Ω := {u,j,k,l}
  refine ⟨B,?_,?_⟩
  · intro z m
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [g.trans h.le,H.le.trans G.le,G.le,le_rfl]
  intro F I s f P _ Y
  have Q := D.lock hreg H G P (I (by simp [B])) (I (by simp [B])) (I (by simp [B]))
    (I (by simp [B])) Y
  rcases p.eq_or_lt with rfl|p
  · exact Q.1
  have Z := le_antisymm (G.le_of_lt h) (le_of_not_gt (H.2 p))
  exact Z.symm ▸ Q.2.1

theorem SecondCluster.to_two (H : j ⋖ k) (G : k ⋖ l)
    (g : u ≤ z') (h : z' < l) (N : ¬Step z') : AnyMotion (o) d z' := by
  rcases g.eq_or_lt with rfl|g
  · exact ⟨_,D.motion⟩
  rcases (G.le_of_lt h).eq_or_lt with rfl|h
  · exact (N ⟨_,H⟩).elim
  rcases (H.le_of_lt h).eq_or_lt with rfl|h
  · exact D.moving hreg
  exact (D.earlier hreg g.le h).2.2 g N

theorem SecondCluster.exit (H : j ⋖ k) (G : k ⋖ l)
    (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j) :
    ShieldedExit hreg q d a p c t δ b r u w v j l k := by
  obtain ⟨_,M⟩ := D.moving hreg
  exact D.later_exit hreg (D.lt hreg) (M.trim H) J G.le (D.inside_two hreg H G)
    (D.level_two hreg H G) (fun _ => D.block_two hreg H G) (fun _ => D.to_two hreg H G)

theorem SecondCluster.beyond (H : j ⋖ k) (G : k ⋖ l)
    (A : ∀ z, HasShields hreg q d a p c t δ b r z → z ≤ u) (N : ¬WideDoubled d t δ) :
    ∃ z, l < z ∧ z ≤ v ∧ AnyMotion (o) d z := by
  by_contra! B
  apply N
  refine (D.exit hreg H G ?_).forces_wide hreg A
  intro z M V
  exact le_of_not_gt fun h => D.stationary hreg H G h
    (le_of_not_gt fun y => B _ y V M) M

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.block_two
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.to_two
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.exit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.beyond
