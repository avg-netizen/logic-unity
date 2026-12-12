import Mathlib.Order.Filter.Map

/-! Two elementary reductions used in the sharp finite normal-factor bound. -/
namespace LogicUnity.TrackA.NormalFactorBound

open Filter

variable {X Y A B : Type*}

/-- If a decoded coordinate is injective in the output, another decoded
coordinate is a ground function of that first coordinate on the chart. -/
theorem dependent_of_injective_decoder [Nonempty B] (S : Set X)
    (f : X → Y) (p : X → A) (q : X → B)
    (i : Y → A) (j : Y → B)
    (hp : ∀ x ∈ S, i (f x) = p x)
    (hq : ∀ x ∈ S, j (f x) = q x)
    (hi : Set.InjOn i (f '' S)) :
    ∃ k : A → B, ∀ x ∈ S, k (p x) = q x := by
  classical
  let k (a : A) : B :=
    if h : ∃ x ∈ S, p x = a then q (Classical.choose h) else Classical.arbitrary B
  refine ⟨k,?_⟩
  intro x hx
  have e : ∃ z ∈ S, p z = p x := ⟨x,hx,rfl⟩
  let z := Classical.choose e
  have hz : z ∈ S ∧ p z = p x := Classical.choose_spec e
  have same : f z = f x := hi ⟨z,hz.1,rfl⟩ ⟨x,hx,rfl⟩
    ((hp z hz.1).trans (hz.2.trans (hp x hx).symm))
  rw [show k (p x) = q z from dif_pos e,← hq z hz.1,same,hq x hx]

/-- Canonical coordinate supports with identical equality patterns give
identical maps into a rigid common image, modulo the source filter. -/
theorem same_kernel_same_factor [Nonempty Y] (W : Filter X) (D : Filter Y)
    (f g : X → Y) (S : Set X) (full : ∀ᶠ x in W, x ∈ S)
    (same : ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y)
    (fmap : W.map f = D) (gmap : W.map g = D)
    (rigid : ∀ h : Y → Y, D.map h = D → ∀ᶠ y in D, h y = y) :
    ∀ᶠ x in W, f x = g x := by
  classical
  let h (a : Y) : Y :=
    if e : ∃ x ∈ S, f x = a then g (Classical.choose e) else Classical.arbitrary Y
  have cg : h ∘ f =ᶠ[W] g := by
    apply full.mono
    intro x hx
    have e : ∃ y ∈ S, f y = f x := ⟨x,hx,rfl⟩
    have hr := Classical.choose_spec e
    change h (f x) = g x
    rw [show h (f x) = g (Classical.choose e) from dif_pos e]
    exact same _ hr.1 x hx hr.2
  have hmap : D.map h = D := calc
    D.map h = (W.map f).map h := by rw [fmap]
    _ = W.map (h ∘ f) := Filter.map_map
    _ = W.map g := Filter.map_congr cg
    _ = D := gmap
  have r : ∀ᶠ x in W, h (f x) = f x := by
    change ∀ᶠ y in W.map f, h y = y
    rw [fmap]
    exact rigid h hmap
  exact (r.and cg).mono (fun _ e => e.1.symm.trans e.2)

end LogicUnity.TrackA.NormalFactorBound
