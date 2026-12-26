import LogicUnity.CrossRepo.RoadFoothillBaseTwoRule

/-!
# Points that stop exactly at a later power of their own reach occur over every rule that ties the powers of a block

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled patterns, or on the systems E and I.

`D` is a class of powers of `ω`. A rule `z = y + lab x y`, `y` a power, *ties blocks* (`Tying`) if a point `y` of `D` shows a mark, and shows each power `x < y`
of the last block before it as the label `x`; a power is shown nowhere else. What the rule does at other points `x` is free.

* `tie`: let `α ∈ D` reach everything, and let the block of `α` contain a second power. Then beyond every point below `α` there are `c < α` in `D`, the next point `e`
  of `D`, and a power `q` with `c < q < e`, such that `c` reaches `e + q` and not `e + q + 1`, and `q` does not even reach `q + 1`.
* `tying_two`: the rule with two sorts of labels ties blocks, for every `D`. `tying_bare`: so does the rule that shows nothing but this.

So such points say nothing about how many labels are new, and nothing about the size of the least point that reaches everything.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsTies
open Ordinal RoadFoothillBase RoadFoothillBase.Label RoadFoothillBase.Jump
abbrev O := Ordinal.{0}

/-- The rule `z = y + lab x y`, for `x < y`, `y` a power. -/
def Ru (lab : O → O → O) (x y z : O) : Prop := x < y ∧ y ∈ Label.Pow ∧ z = y + lab x y

structure Tying (D : Set O) (lab : O → O → O) : Prop where
  pow : D ⊆ Label.Pow
  zero : ∀ y, lab 0 y = 0
  mark : ∀ y ∈ D, lab 1 y = 1
  mark' : ∀ y, y ∉ D → lab 1 y = 0
  own : ∀ x y, x ∈ Label.Pow → y ∈ D → Gap D x y → lab x y = x
  only : ∀ x y, x ∈ Label.Pow → 0 < lab x y → Gap D x y

variable {D : Set O} {lab : O → O → O} {R : O → O → Prop}

/-- `c` reaches a later power of its block, shown at the next point of `D`. -/
def Hit (D : Set O) (R : O → O → Prop) (c e q : O) : Prop := c ∈ D ∧ e ∈ D ∧ Gap D c e ∧ q ∈ Label.Pow ∧ c < q ∧ q < e ∧ R c (e + q)

/-- If `c` reaches one point more, some smaller `c'` does the same. -/
theorem down (T : Tying D lab) (h : ResP (Ru lab) R) {β c e q : O} (hβ : β < c) (H : Hit D R c e q) (k : R c (e + q + 1)) :
    ∃ c' e' q', β < c' ∧ c' < c ∧ Hit D R c' e' q' := by
  obtain ⟨hc, he, g, hq, cq, qe, hr⟩ := H
  have c0 : 0 < c := pow_pos' (T.pow hc)
  have c1 : 1 < c := pow_gt_one (T.pow hc)
  have hcP := T.pow hc
  have heP := T.pow he
  have ce : c < e := cq.trans qe
  have q1 : 1 < q := pow_gt_one hq
  have l1 : e + q < e + q + 1 := lt_add_one _
  have l2 : e < e + q := lt_add_of_pos_right _ (pow_pos' hq)
  have c1e : c + 1 < e := pow_add heP ce (pow_gt_one heP)
  have l3 : e < e + c := lt_add_of_pos_right _ c0
  have l4 : e + c < e + q := (add_lt_add_iff_left e).2 cq
  let z : Fin 10 → O := ![0, 1, β, c, c + 1, q, e, e + 1, e + q, e + c]
  obtain ⟨w, ⟨w1, w2, w3⟩, w4, w5⟩ := ((h c _).1 k).2 (Fin 10) z fun a => by
    fin_cases a
    exacts [(zero_le.trans_lt l2).trans l1, (c1.trans ce).trans (l2.trans l1), (hβ.trans ce).trans (l2.trans l1), ce.trans (l2.trans l1),
      c1e.trans (l2.trans l1), qe.trans (l2.trans l1), l2.trans l1, ((add_lt_add_iff_left e).2 q1).trans l1, l1, l4.trans l1]
  have e0 : w 0 = 0 := w5 0 c0
  have e1 : w 1 = 1 := w5 1 c1
  have e2 : w 2 = β := w5 2 hβ
  have pw : ∀ i, z i ∈ Label.Pow → w i ∈ Label.Pow := fun i hi => ((w2 0 i i).1 ⟨pow_pos' hi, hi, by show z i = z i + lab 0 (z i); rw [T.zero, add_zero]⟩).2.1
  have mk : ∀ i j, z i ∈ D → z j = z i + 1 → w i ∈ D := fun i j hi hj => by
    have a := (w2 1 i j).1 ⟨pow_gt_one (T.pow hi), T.pow hi, by show z j = z i + lab 1 (z i); rw [T.mark _ hi, hj]⟩
    by_contra hn
    have a3 := a.2.2
    rw [e1, T.mark' _ hn, add_zero] at a3
    exact absurd ((w1 i j).1 (by rw [hj]; exact lt_add_one _)) (by rw [a3]; exact lt_irrefl _)
  have hc' : w 3 ∈ D := mk 3 4 hc rfl
  have he' : w 6 ∈ D := mk 6 7 he rfl
  have hq' : w 5 ∈ Label.Pow := pw 5 hq
  have cq' : w 3 < w 5 := (w1 3 5).1 cq
  have qe' : w 5 < w 6 := (w1 5 6).1 qe
  have v := (w2 5 6 8).1 ⟨qe, heP, by show e + q = e + lab q e; rw [T.own q e hq he (gap_mono g cq.le le_rfl)]⟩
  have g3 : Gap D (w 3) (w 6) := by
    have u := (w2 3 6 9).1 ⟨ce, heP, by show e + c = e + lab c e; rw [T.own c e hcP he g]⟩
    have a : w 6 < w 9 := (w1 6 9).1 l3
    rw [u.2.2] at a
    exact T.only _ _ (T.pow hc') ((lt_add_iff_pos_right _).1 a)
  refine ⟨w 3, w 6, w 5, by rw [← e2]; exact (w1 2 3).1 hβ, w4 3, hc', he', g3, hq', cq', qe', ?_⟩
  have := (w3 3 8).1 hr
  rwa [v.2.2, T.own _ _ hq' he' (gap_mono g3 cq'.le le_rfl)] at this

/-- **Ties occur everywhere below a point that reaches everything**, whatever else the rule shows. -/
theorem tie (T : Tying D lab) (h : ResP (Ru lab) R) {α : O} (hα : ∀ β, α ≤ β → R α β) (hD : α ∈ D)
    (long : ∃ e ∈ D, ∃ q ∈ Label.Pow, Gap D α e ∧ α < q ∧ q < e) {β : O} (hβ : β < α) :
    ∃ c e q, β < c ∧ c < α ∧ Hit D R c e q ∧ ¬ R c (e + q + 1) ∧ ¬ R q (q + 1) := by
  obtain ⟨e₀, he₀, q₀, hq₀, g₀, l₀, l₁⟩ := long
  obtain ⟨c, ⟨hc, e, q, H⟩, hmin⟩ := (wellFounded_lt (α := O)).has_min {c | β < c ∧ ∃ e q, Hit D R c e q}
    ⟨α, hβ, e₀, q₀, hD, he₀, g₀, hq₀, l₀, l₁, hα _ ((l₀.trans l₁).le.trans le_self_add)⟩
  have no : ∀ {e q}, Hit D R c e q → ¬ R c (e + q + 1) := fun H k => by
    obtain ⟨c', e', q', a1, a2, a3⟩ := down T h hc H k
    exact hmin c' ⟨a1, e', q', a3⟩ a2
  have cα : c < α := by
    rcases lt_trichotomy c α with l | l | l
    · exact l
    · refine absurd (hα _ ?_) (l ▸ no H)
      exact ((l ▸ H.2.2.2.2.1.trans H.2.2.2.2.2.1 : α < e).le.trans le_self_add).trans le_self_add
    · exact absurd l (hmin α ⟨hβ, e₀, q₀, hD, he₀, g₀, hq₀, l₀, l₁, hα _ ((l₀.trans l₁).le.trans le_self_add)⟩)
  refine ⟨c, e, q, hc, cα, H, no H, fun k => ?_⟩
  -- a power between `c` and `q` would be hit, too
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  have q0 := pow_pos' h4
  obtain ⟨w, ⟨w1, w2, -⟩, w4, w5⟩ := ((h q _).1 k).2 (Fin 3) ![0, c, q] fun a => by
    fin_cases a
    exacts [q0.trans (lt_add_one _), h5.trans (lt_add_one _), lt_add_one _]
  have e0 : w 0 = 0 := w5 0 q0
  have e1 : w 1 = c := w5 1 h5
  have hP : w 2 ∈ Label.Pow := ((w2 0 2 2).1 ⟨q0, h4, by show q = q + lab 0 q; rw [T.zero, add_zero]⟩).2.1
  have cw : c < w 2 := by rw [← e1]; exact (w1 1 2).1 h5
  have l : e + w 2 < e + q := (add_lt_add_iff_left e).2 (w4 2)
  have ce : c ≤ e := (h5.trans h6).le
  have k1 : R c (e + w 2) := h.mid h7 (ce.trans le_self_add) l.le
  have k2 : R c (e + w 2 + 1) := h.mid h7 ((ce.trans le_self_add).trans le_self_add) (Order.add_one_le_of_lt l)
  exact no ⟨h1, h2, h3, hP, cw, (w4 2).trans h6, k1⟩ k2

/-- The rule with two sorts of labels ties blocks. -/
theorem tying_two (hD : D ⊆ Label.Pow) : Tying D (Label.lab D) where
  pow := hD
  zero := lab_zero
  mark := lab_one
  mark' := lab_one'
  own _ _ hx hy g := lab_pow hx hy g
  only x y hx h := by
    by_contra g
    rw [Label.lab, if_neg (fun e : x = 1 => one_nmem (e ▸ hx)), if_pos hx, if_neg fun k => g k.2] at h
    exact lt_irrefl _ h

open Classical in
/-- Nothing is shown but the marks of `D` and the powers of the last block. -/
noncomputable def bare (D : Set O) (x y : O) : O := if x = 1 then (if y ∈ D then 1 else 0) else if x ∈ Label.Pow ∧ y ∈ D ∧ Gap D x y then x else 0

theorem tying_bare (hD : D ⊆ Label.Pow) : Tying D (bare D) where
  pow := hD
  zero y := by
    simp [bare]
  mark y h := by simp [bare, h]
  mark' y h := by simp [bare, h]
  own x y hx hy g := by rw [bare, if_neg (fun e : x = 1 => one_nmem (e ▸ hx)), if_pos ⟨hx, hy, g⟩]
  only x y hx h := by
    by_contra g
    rw [bare, if_neg (fun e : x = 1 => one_nmem (e ▸ hx)), if_neg fun k => g k.2.2] at h
    exact lt_irrefl _ h

#print axioms tie
#print axioms tying_two
#print axioms tying_bare
end LogicUnity.CrossRepo.RoadFoothillsTies
