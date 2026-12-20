import LogicUnity.CrossRepo.JointPinsClosureInfiniteFailure

/-!
# The first unbounded finite reach ends one step past its first limit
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
variable (D : InfiniteBase hreg q d a p c t δ b r u w v j)
include D

theorem InfiniteBase.limit_above : ∃ k ≤ v, LayerEnd j k := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  apply layer_end
  intro V
  obtain ⟨n,T⟩ := V.resolve_left D.within.not_gt
  obtain ⟨l,G⟩ := exists_covBy_of_noMaxOrder v
  exact G.lt.not_ge (D.capped hreg ((D.spans (n+1)).at_steps ⟨_,T,G⟩))

theorem InfiniteBase.to_limit (L : LayerEnd j k) : Reach j k := by
  refine JointPinsCoreHardWalls.reach_right_limit L.lt (fun _ => L.limit hreg) ?_
  intro z g h
  obtain ⟨n,T⟩ := (L.all _ h).resolve_left g.not_gt
  exact (D.spans _).at_steps T

theorem InfiniteBase.lift_limit (L : LayerEnd j k) : LiftableRoof j k := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨y,H⟩ := exists_covBy_of_noMaxOrder j
  obtain ⟨_,p,t⟩ := L.limit hreg L.lt
  have Y := (le_of_not_gt (H.2 p)).trans_lt t
  refine ⟨L.lt,?_,fun _ g h => ((L.all _ h).resolve_left g.not_gt).no_reach g h⟩
  intro n x z e T i s B
  exact D.fixed_row hreg H e (Y.trans_eq T.symm) (T.symm ▸ D.to_limit hreg L)
    (fun _ g => L.all _ (g.trans_eq T)) s B

theorem InfiniteBase.limit_step (L : LayerEnd j k) (H : k ⋖ l) : Reach k l :=
  (next_iff H).mpr ((D.lift_limit hreg L).recurrent (D.to_limit hreg L)
    (fun _ => L.limit hreg))

theorem InfiniteBase.exact_reach (L : LayerEnd j k) (H : k ⋖ l) :
    IsGreatest {z | Reach j z} l := by
  classical
  have R := D.to_limit hreg L
  have V := D.limit_step hreg L H
  refine ⟨JointPinsCoreHardWalls.reach_trans R V,?_⟩
  intro z Z
  by_contra! h
  let F : Finset Ω := {u,j,k,l}
  have U : u ∈ F := by simp [F]
  have J : j ∈ F := by simp [F]
  have K : k ∈ F := by simp [F]
  have B : l ∈ F := by simp [F]
  have P := L.lt.trans (H.lt.trans h)
  obtain ⟨f,A⟩ := E.respond (show Reach j z from Z) F (by
    intro x m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [D.roof.lt.trans P,P,H.lt.trans h,h])
  have Y : Reach (f j) (f k) := A.keep _ _ _ R (fun _ _ => ⟨J,K⟩)
  have Y' : Reach (f k) (f l) := A.keep _ _ _ V (fun _ _ => ⟨K,B⟩)
  have g := (A.fix _ U D.roof.lt).symm.trans_lt (A.mono _ U _ J D.roof.lt)
  exact (D.finite.lower (A.bound _ K).le).stops
    (no_step_of_reach Y' (A.mono _ K _ B H.lt)) g (A.mono _ J _ K L.lt) Y

theorem InfiniteBase.exact_limit (L : LayerEnd j k) (H : k ⋖ l) :
    IsGreatest {z | Reach k z} l :=
  ⟨D.limit_step hreg L H,fun _ R => (D.exact_reach hreg L H).2
    (JointPinsCoreHardWalls.reach_trans (D.to_limit hreg L) R)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.limit_above
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.to_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.lift_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.limit_step
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.exact_reach
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InfiniteBase.exact_limit
