import Mathlib.Order.Filter.Map

/-! A canonical support presents exactly the pushforward's RK class. -/
namespace LogicUnity.TrackA.SupportQuotient

open Filter

variable {X Y Z : Type*}

theorem factor_on_chart [Nonempty Z] (S : Set X) (f : X → Y) (g : X → Z)
    (same : ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y) :
    ∃ h : Y → Z, ∀ x ∈ S, h (f x) = g x := by
  classical
  let h (u : Y) : Z :=
    if p : ∃ x ∈ S, f x = u then g (Classical.choose p) else Classical.arbitrary Z
  refine ⟨h,?_⟩
  intro x hx
  have e : ∃ y ∈ S, f y = f x := ⟨x,hx,rfl⟩
  have p := Classical.choose_spec e
  rw [show h (f x) = g (Classical.choose e) from dif_pos e]
  exact same _ p.1 x hx p.2

/-- If two coordinates on a large chart have identical equality tests,
their pushforwards are mutual images and the maps invert modulo them. -/
theorem same_kernel_mutual_images [Nonempty Y] [Nonempty Z]
    (W : Filter X) (S : Set X) (full : ∀ᶠ x in W, x ∈ S) (f : X → Y) (g : X → Z)
    (same : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y) :
    ∃ (h : Y → Z) (k : Z → Y), (W.map f).map h = W.map g ∧
      (W.map g).map k = W.map f ∧
      (∀ᶠ y in W.map f, k (h y)=y) ∧ (∀ᶠ z in W.map g, h (k z)=z) := by
  obtain ⟨h,h₀⟩ := factor_on_chart S f g (fun x hx y hy => (same x hx y hy).mp)
  obtain ⟨k,k₀⟩ := factor_on_chart S g f (fun x hx y hy => (same x hx y hy).mpr)
  refine ⟨h,k,?_,?_,?_,?_⟩
  · rw [Filter.map_map]
    exact Filter.map_congr (full.mono h₀)
  · rw [Filter.map_map]
    exact Filter.map_congr (full.mono k₀)
  · change ∀ᶠ x in W, k (h (f x)) = f x
    exact full.mono (fun x hx => by rw [h₀ x hx,k₀ x hx])
  · change ∀ᶠ x in W, h (k (g x)) = g x
    exact full.mono (fun x hx => by rw [k₀ x hx,h₀ x hx])

end LogicUnity.TrackA.SupportQuotient
