import LogicUnity.CrossRepo.JointPinsWellorderGraphs

/-!
# The bounded graph construction is an embedding algebra

Point actions, critical points and application are derived operations.
The left distributive identity follows by testing both sides on the
images of the same bounded graph.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA

universe v w
variable {κ : Type v} [LinearOrder κ] [WellFoundedLT κ] {M : Type w}

namespace Horizon
variable {H : Horizon κ M} {i j : κ} {d a b : M}
variable {f g : H.Arrow} {k : M → M}

noncomputable def dot (f g : H.Arrow) : H.Arrow :=
  ⟨(product_exists f g).choose,(product_exists f g).choose_spec.logical,
    (product_exists f g).choose_spec.moves⟩

theorem represented (f g : H.Arrow) : Product f g (dot f g).val := (product_exists f g).choose_spec

theorem index_dot (f g : H.Arrow) (i : κ) :
    index (dot f g) (index f i) = index f (index g i) := by
  apply H.point.injective
  rw [point_index,(represented f g).on_point]

theorem fixed_below (f g : H.Arrow) (l : i < index f (firstMove g)) :
    index (dot f g) i = i := by
  obtain ⟨a,r⟩ := code g (firstMove g)
  have h : H.Fixes (H.point (firstMove g)) a := by
    rintro _ ⟨j,rfl⟩ b
    rw [r _ b,←point_index,earlier g ((H.ordinal ..).mp b)]
  have t := (Logical.fixes f.prop.1 _ _).mp h
  rw [←point_index] at t
  have w := (H.ordinal ..).mpr l
  apply H.point.injective
  rw [point_index,←represented f g _ a r _ w]
  exact t _ ⟨i,rfl⟩ w

theorem first_dot (f g : H.Arrow) : firstMove (dot f g) = index f (firstMove g) := by
  refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
  · intro l
    have h := earlier _ l
    rw [index_dot] at h
    exact ((index_strict f (first_lt g)).ne' h)
  intro l
  exact (first_lt (dot f g)).ne' (fixed_below f g l)

theorem ld (f g h : H.Arrow) : dot f (dot g h) = dot (dot f g) (dot f h) := by
  apply Subtype.ext
  funext x
  obtain ⟨i,u⟩ := covers f x
  have l : H.inside x (H.point (index f (index g i))) :=
    H.increasing ((index_strict f).monotone (index_strict g).le_apply) u
  obtain ⟨a,r⟩ := code h i
  have p := represented f (dot g h) _ _ (represented g h i a r)
  have q := represented (dot f g) (dot f h) _ _ (represented f h i a r)
  rw [index_dot,(represented f g).intertwine] at q
  exact (p x l).symm.trans (q x l)

noncomputable def algebra (H : Horizon κ M) : EmbeddingAlgebra κ where
  A := H.Arrow
  app := dot
  act := index
  crit := firstMove
  ld := ld
  act_strictMono := index_strict
  crit_lt := fun f => first_lt f
  crit_fix := fun f _ => earlier f
  crit_app := first_dot
  act_app := index_dot

end Horizon

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.index_dot
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.first_dot
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.ld
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.algebra
