import LogicUnity.CrossRepo.SubtleOmegaMeasurable

/-!
# Initial segments below a normal measure

For each earlier position choose a large set deciding membership
in the proposed code. Two later positions in the diagonal have
identical codes.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

universe u

namespace Hierarchy

namespace Coloring

open Cardinal SubtleOmega

theorem small {X : Type u} [LinearOrder X] (M : NormalMeasure X) (c : X) :
    #(Set (Set.Iio c)) < #X := by
  classical
  by_contra! m
  obtain ⟨f⟩ := m
  let B := fun a : X => {x | ∃ v : a < c, (⟨a,v⟩ : Set.Iio c) ∈ f x}
  have p (a : X) : ∃ T ∈ M.U, ∀ x ∈ T, ∀ y ∈ T, (x ∈ B a ↔ y ∈ B a) := by
    rcases M.U.mem_or_compl_mem (B a) with e|e
    · exact ⟨_,e,fun _ l _ r => iff_of_true l r⟩
    exact ⟨_,e,fun _ l _ r => iff_of_false l r⟩
  choose T h t using p
  obtain ⟨x,u,q⟩ := M.above (M.diag T h) c
  obtain ⟨y,v,w⟩ := M.above (M.diag T h) x
  refine w.ne (f.injective ?_)
  ext i
  have s := t i.val _ (u _ (i.prop.trans q)) _ (v _ (i.prop.trans (q.trans w)))
  exact ⟨fun k => (s.mp ⟨i.prop,k⟩).choose_spec,fun k => (s.mpr ⟨i.prop,k⟩).choose_spec⟩

end Coloring

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Coloring.small
