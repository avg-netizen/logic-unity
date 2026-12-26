import LogicUnity.CrossRepo.RoadFoothillBaseOne

/-!
# Codes that are seen for ever give one collapse, whatever else a rule does

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled patterns, or on the systems E and I.

`persistent`: a rule `z = y + lab x y`, for `y` in a class `E` of powers of `ω`; here the label may depend on `y` in any way. Suppose that there are codes `cd v`, for
`v = 0` and for the limits `v` of `E` beyond `cd 0`, below the next limit of `E`, and that **each of them shows the same label `lb v` at every later `y`**, with
`lb v` strictly growing. Then the closed terms of one collapse have values below each `α ∈ E` that reaches everything.

This is `Label.label_rule` with the one hypothesis on `y` made visible: only the codes have to be seen for ever, and they have to keep their label.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsPersist
open Ordinal RoadFoothillBase.Label RoadFoothillBase.Jump
abbrev O := Ordinal.{0}

/-- `v` is a point of `E` and a limit of points of `E`. -/
def LimE (E : Set O) (v : O) : Prop := v ∈ E ∧ ∀ u < v, ∃ g ∈ E, u < g ∧ g < v

/-- `cd v` shows the label `lb v` at every later point of `E`. -/
def Seen (E : Set O) (lab : O → O → O) (cd lb : O → O) (v : O) : Prop := ∀ y ∈ E, cd v < y → lab (cd v) y = lb v

theorem persistent {E : Set O} (hE : E ⊆ RoadFoothillBase.Label.Pow) (lab : O → O → O) (hl : ∀ x y, lab x y ≤ x) (cd lb : O → O)
    (seen : ∀ v, v = 0 ∨ (LimE E v ∧ cd 0 < v) → Seen E lab cd lb v)
    (grow : ∀ v w, v = 0 ∨ (LimE E v ∧ cd 0 < v) → LimE E w → cd 0 < w → v < w → lb v < lb w)
    (cd2 : ∀ v, v = 0 ∨ (LimE E v ∧ cd 0 < v) → v ≤ cd v)
    (cd3 : ∀ v κ, v = 0 ∨ (LimE E v ∧ cd 0 < v) → LimE E κ → cd 0 < κ → v < κ → cd v < κ)
    {R : O → O → Prop} (h : ResP (Gr E fun x y => y + lab x y) R)
    (big : ∀ m, ∃ μ > m, μ ∈ E ∧ ∀ β, μ ≤ β → R μ β) {α : O} (hα : ∀ β, α ≤ β → R α β) (αE : α ∈ E) (hc : cd 0 < α) :
    ∃ v : C true → O, (∀ t, v t < α) ∧ ∀ s t, CLt s t → v s < v t := by
  have pos : ∀ μ ∈ E, (0 : O) < μ := fun μ hμ => by obtain ⟨a, -, rfl⟩ := hE hμ; exact opow_pos _ omega0_pos
  let lt : O → O → Prop := fun a b => ∃ v w, a = cd v ∧ b = cd w ∧ lb v < lb w ∧ Seen E lab cd lb v ∧ Seen E lab cd lb w
  have H : Rule (Gr E fun x y => y + lab x y) lt :=
    { low := fun _ _ _ h => h.1
      up := fun _ _ _ h => h.2.2 ▸ le_self_add
      total := fun _ _ _ _ h1 h2 => ⟨_, h2, h1.2.1, rfl⟩
      next := fun x y z x' y' z' h1 h2 l => by
        rw [h1.2.2]; exact pow_add (hE h2.2.1) l ((hl x y).trans_lt (h1.1.trans l))
      shows := fun a b y z z' l h1 h2 => by
        obtain ⟨v, w, rfl, rfl, k, sv, sw⟩ := l
        rw [h1.2.2, h2.2.2]; show y + lab (cd v) y < y + lab (cd w) y
        rw [sv y h1.2.1 h1.1, sw y h2.2.1 h2.1]; exact (add_lt_add_iff_left y).2 k }
  have L : ∀ v, Lim (Gr E fun x y => y + lab x y) v → LimE E v := fun v ⟨⟨x, z, h1⟩, h2⟩ => ⟨h1.2.1, fun u hu => by
    obtain ⟨g, x', z', k1, k2, k3⟩ := h2 u hu
    exact ⟨g, k3.2.1, k1, k2⟩⟩
  refine closed (m₀ := 0) (cd := cd) H h (fun m => ?_) (fun m => zero_le)
    (fun v w h1 h2 h3 h4 => ?_) (fun v h1 => cd2 v (h1.imp_right (And.imp_left (L v))))
    (fun v κ h1 h2 => cd3 v κ (h1.imp_right (And.imp_left (L v))) (L κ h2)) hα ⟨0, _, pos α αE, αE, rfl⟩ hc
  · obtain ⟨μ, h1, h2, h3⟩ := big m
    exact ⟨μ, h1, ⟨0, _, pos μ h2, h2, rfl⟩, h3⟩
  · have hv := h1.imp_right (And.imp_left (L v))
    exact ⟨v, w, rfl, rfl, grow v w hv (L w h2) h3 h4, seen v hv, seen w (.inr ⟨L w h2, h3⟩)⟩

#print axioms persistent
end LogicUnity.CrossRepo.RoadFoothillsPersist
