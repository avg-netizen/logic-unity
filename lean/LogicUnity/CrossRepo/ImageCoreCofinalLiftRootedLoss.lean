import LogicUnity.CrossRepo.ImageCoreCofinalLiftLeading

/-!
# Rooted linked obstructions at the positive core

Any mixed loss, and any obstruction to moving the first coordinate
in high signed diagrams, has a linked leading obstruction starting
exactly at D. In the absence of contact this is itself a mixed loss.
Only such rooted diagrams must be tested.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

structure RootedFailure (d : Ω) (H : Finset Ω) : Prop where
  root : d ∈ H
  high : ∀ x ∈ H, d ≤ x
  linked : Linked H
  failure : ¬ClearLift d H

theorem rooted_of_loss (k : HighLoss D F G) : ∃ H, RootedFailure D H := by
  obtain ⟨T,i,u⟩ := (high_loss_iff reg).mp ⟨_,_,k⟩
  let A := T.filter (· < D)
  let H := T.filter (D ≤ ·)
  have low (x) (j : x ∈ A) := (Finset.mem_filter.mp j).2
  have high (x) (j : x ∈ H) := (Finset.mem_filter.mp j).2
  have e : A ∪ H = T := by ext x; simp [A,H,← and_or_left,lt_or_ge x D]
  have start : D ∈ H := Finset.mem_filter.mpr ⟨i,le_rfl⟩
  obtain ⟨L,R,w,r,t,c,n⟩ := leading_component start high
  refine ⟨L,r,fun _ j => high _ (w.symm ▸ Finset.mem_union_left R j),t,?_⟩
  intro v
  obtain ⟨f,p,s,m,_⟩ := v.leading reg low (by rw [← w];exact high) c n
    ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg))
  rw [← w] at p s
  rw [e] at p
  exact (m _ r).2.not_ge (u f ⟨p,s⟩)

theorem rooted_of_marked (k : Marked reg D) : ∃ H, RootedFailure D H := by
  obtain ⟨b,l,G,i,h,u⟩ := k
  obtain ⟨L,R,w,r,t,c,n⟩ := leading_component i h
  refine ⟨L,r,fun _ j => h _ (w.symm ▸ Finset.mem_union_left R j),t,?_⟩
  intro v
  obtain ⟨f,_,s,m,p⟩ := v.leading reg (F:=∅) (by simp) (by rw [← w];exact h) c n l
  subst G
  apply (m _ r).2.not_ge
  apply u _ (copy_param s (botI_le _ _))
  intro x j
  rcases Finset.mem_union.mp j with a|a
  · exact (m _ a).1
  exact (l.trans_le (h _ j)).trans_eq (p _ a).symm

theorem RootedFailure.six (k : RootedFailure D H) :
    ∃ L ⊆ H, L.card ≤ 6 ∧ ∀ P, ¬ForestDiagram L P := by
  by_contra! no
  obtain ⟨_,v⟩ := forest_iff_six.mpr no
  exact k.failure (v.clearLift reg k.high)

theorem RootedFailure.loss (k : RootedFailure D H) (w : ¬Contact D) : ∃ F, HighLoss D F H := by
  by_contra! no
  exact k.failure ((clearLift_iff_of_no_mark reg (mt (mark_two_iff_contact reg).mp w) k.high).mpr
    (lift_of_no_loss k.high no))

theorem high_loss_iff_rooted (w : ¬Contact D) :
    (∃ F G, HighLoss D F G) ↔ ∃ F H, D ∈ H ∧ Linked H ∧ HighLoss D F H := by
  constructor
  · rintro ⟨_,_,k⟩
    obtain ⟨H,v⟩ := rooted_of_loss reg k
    obtain ⟨F,t⟩ := v.loss reg w
    exact ⟨F,H,v.root,v.linked,t⟩
  rintro ⟨_,_,_,_,k⟩
  exact ⟨_,_,k⟩

theorem move_first_of_rooted
    (t : ∀ H : Finset Ω, D ∈ H → (∀ x ∈ H, D ≤ x) → Linked H → ClearLift D H) :
    MoveFirst reg := by
  apply (move_first_iff reg).mpr
  intro k
  obtain ⟨H,v⟩ := rooted_of_marked reg k
  exact v.failure (t _ v.root v.high v.linked)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.rooted_of_loss
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.rooted_of_marked
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.high_loss_iff_rooted
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.move_first_of_rooted
