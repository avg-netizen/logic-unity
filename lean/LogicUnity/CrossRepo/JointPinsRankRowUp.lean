import LogicUnity.CrossRepo.JointPinsRankRowAnswers

/-!
# From pointwise rows to a response in the presentation

Use one sample which sees every entry, every image of the proposed
response, and both signs of every row they form.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

universe u

namespace Hierarchy

namespace RowLos

open GenLos JointPins
open CompletionLos (Keeps)

universe v w z

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
  {X : Type v} {D : Type w} [SemilatticeSup D] [OrderBot D]
  {P : Type z} [LinearOrder P]
  (G : Pres Ω X D P)

variable [WellFoundedLT P] {n : ℕ} {x y : ℕ → P}

theorem up (h : point G n x y) : Shape n x y ∧
    ∀ F : Finset P, (∀ p ∈ F, p < y n) →
      ∃ r, Response n x y (point G) (point G) F r := by
  refine ⟨shaped G h,fun F l => ?_⟩
  obtain ⟨r,w⟩ := lift_answers G h l
  obtain ⟨s,⟨f,z,e⟩,k,t⟩ := finite_sample G (table n x y F r) w
  obtain ⟨a,b⟩ := covers n x y F r
  have c (p) (hp : p ∈ F) : G.val p s ∈ F.image (G.val · s) := Finset.mem_image_of_mem _ hp
  refine ⟨r,?_,?_,?_,?_,?_⟩
  · intro p u q v i
    apply (k _ (b p u).2 _ (b q v).2).mpr
    dsimp only
    rw [e p u,e q v]
    exact z.mono _ (c _ u) _ (c _ v) ((k _ (b p u).1 _ (b q v).1).mp i)
  · intro p u i
    refine k.inj (b p u).2 (b p u).1 ?_
    rw [e p u]
    exact z.fix _ (c _ u) ((k _ (b p u).1 _ (entries a 0 (Nat.zero_le _)).1).mp i)
  · intro i u v
    refine k.inj (b _ v).2 (entries a i u).1 ?_
    rw [e _ v]
    exact z.pin i u (c _ v)
  · intro p u
    apply (k _ (b p u).2 _ (entries a n le_rfl).1).mpr
    dsimp only
    rw [e p u]
    exact z.bound _ (c _ u)
  intro m u v old sub
  have p := (t m u v (fun i w => ⟨(b _ (sub i w).1).1,(b _ (sub i w).2).1⟩)).mp old
  have d := z.keep m _ _ p (fun i w => ⟨c _ (sub i w).1,c _ (sub i w).2⟩)
  exact (t m _ _ (fun i w => ⟨(b _ (sub i w).1).2,(b _ (sub i w).2).2⟩)).mpr
    (d.congr (fun i w => (e _ (sub i w).1).symm) (fun i w => (e _ (sub i w).2).symm))

end RowLos

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.up
