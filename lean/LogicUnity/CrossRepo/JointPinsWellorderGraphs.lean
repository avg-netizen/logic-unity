import LogicUnity.CrossRepo.JointPinsWellorderHorizon

/-!
# Gluing images of bounded graph codes

For each level i and code c representing g on that level,
f(c) represents the new map on level f(i). Agreement is transferred
on overlaps. Each finite tuple lies in one such level, where the
transfer tests prove elementarity of the new map.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA

universe v w
variable {κ : Type v} [LinearOrder κ] [WellFoundedLT κ] {M : Type w}

namespace Horizon
variable {H : Horizon κ M} {i j : κ} {d a b : M}
variable {f g : H.Arrow} {k : M → M}

def Product (f g : H.Arrow) (k : M → M) :=
  ∀ i a, H.Represents i a g.val → H.Represents (index f i) (f.val a) k

theorem covers (f : H.Arrow) (x : M) : ∃ i, H.inside x (H.point (index f i)) := by
  obtain ⟨i,v⟩ := H.exhaustive x
  exact ⟨i,H.increasing (index_strict f).le_apply v⟩

omit [WellFoundedLT κ] in
theorem overlap (f : H.Arrow) (h : H.Represents i a g.val) (v : H.Represents j b g.val)
    (x : M) (u : H.inside x (H.point (index f i))) (w : H.inside x (H.point (index f j))) :
    H.eval (f.val a) x = H.eval (f.val b) x := by
  have l : H.Same (H.point (min i j)) a b := fun y t =>
    (h y (H.increasing (min_le_left ..) t)).trans
      (v y (H.increasing (min_le_right ..) t)).symm
  have t := (Logical.same f.prop.1 _ _ _).mp l
  rw [←point_index] at t
  apply t
  rcases min_choice i j with e|e
  · rwa [e]
  rwa [e]

theorem product_exists (f g : H.Arrow) : ∃ k, Product f g k := by
  choose i u using covers f
  choose a v using fun x => code g (i x)
  refine ⟨fun x => H.eval (f.val (a x)) x,?_⟩
  intro j b h x w
  exact overlap f h (v x) x w (u x)

theorem Product.unique {l : M → M} (p : Product f g k) (q : Product f g l) : k = l := by
  funext x
  obtain ⟨i,u⟩ := covers f x
  obtain ⟨a,r⟩ := code g i
  exact (p i a r x u).symm.trans (q i a r x u)

omit [WellFoundedLT κ] in
theorem Product.intertwine (p : Product f g k) (x : M) :
    k (f.val x) = f.val (g.val x) := by
  obtain ⟨i,u⟩ := H.exhaustive x
  obtain ⟨a,r⟩ := code g i
  have w : H.inside (f.val x) (H.point (index f i)) := by
    rw [point_index]
    exact (Logical.member f.prop.1 _ _).mp u
  rw [←p i a r _ w,Logical.value f.prop.1,r x u]

theorem Product.logical (p : Product f g k) : H.Logical k := by
  intro ι fin R r v
  haveI : Nonempty κ := ⟨firstMove f⟩
  choose m t using fun i => covers f (v i)
  obtain ⟨j,u⟩ := (Set.finite_range m).bddAbove
  have w (i : ι) : H.inside (v i) (H.point (index f j)) :=
    H.increasing ((index_strict f).monotone (u (Set.mem_range_self i))) (t i)
  obtain ⟨a,c⟩ := code g j
  have h : H.Pass R (H.point j) a := by
    intro q l
    have e : H.eval a ∘ q = g.val ∘ q := funext fun i => c _ (l i)
    rw [e]
    exact g.prop.1 r _
  have q := (Logical.pass f.prop.1 r _ _).mp h
  rw [←point_index] at q
  have e : H.eval (f.val a) ∘ v = k ∘ v := funext fun i => p _ _ c _ (w i)
  rw [←e]
  exact q _ w

omit [WellFoundedLT κ] in
theorem Product.on_point (p : Product f g k) (i : κ) :
    k (H.point (index f i)) = H.point (index f (index g i)) := by
  rw [point_index,point_index,point_index,p.intertwine]

theorem Product.moves (p : Product f g k) : H.Moves k := by
  refine ⟨index f (firstMove g),?_⟩
  rw [p.on_point]
  exact H.point.injective.ne ((index_strict f (first_lt g)).ne')

end Horizon

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.product_exists
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Product.logical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Product.moves
