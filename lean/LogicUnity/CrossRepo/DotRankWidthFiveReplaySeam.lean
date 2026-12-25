import LogicUnity.CrossRepo.RawBLPWellFormed

namespace LogicUnity.CrossRepo.DotRankWidthFiveSeam

open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed

abbrev R := Row × ℕ

def High (p : ℕ) (z : Row) : Prop := ∀ x ∈ z, p ≤ x
def Low (p : ℕ) (z : Row) : Prop := ∀ x ∈ z, x < p

/-- Fixed low columns and no movement of high addresses below the seam. -/
structure Seam (p : ℕ) (t : R) : Prop where
  low : ∀ x, x < p → apEntry t.1 t.2 x = some x
  high : ∀ x y, p ≤ x → apEntry t.1 t.2 x = some y → p ≤ y

inductive OptRel {α β : Type} (rel : α → β → Prop) : Option α → Option β → Prop
  | none : OptRel rel none none
  | some {x y} : rel x y → OptRel rel (some x) (some y)

theorem optMapRel {α β γ δ : Type} {rel : α → β → Prop} {rel' : γ → δ → Prop}
    {f : α → Option γ} {g : β → Option δ}
    {A : List α} {B : List β}
    (h : List.Forall₂ rel A B) (q : ∀ x y, rel x y → OptRel rel' (f x) (g y)) :
    OptRel (List.Forall₂ rel') (optMap f A) (optMap g B) := by
  induction h with
  | nil => exact .some .nil
  | @cons x y xs ys e _ ih =>
    have he := q x y e
    cases hx : f x with
    | none =>
      cases hy : g y with
      | none => simpa [optMap,hx,hy] using
          (OptRel.none : OptRel (List.Forall₂ rel') none none)
      | some v => rw [hx,hy] at he; cases he
    | some u =>
      cases hy : g y with
      | none => rw [hx,hy] at he; cases he
      | some v =>
        rw [hx,hy] at he
        cases he with
        | some e' =>
          cases hxs : optMap f xs with
          | none =>
            cases hys : optMap g ys with
            | none => simpa [optMap,hx,hy,hxs,hys] using
                (OptRel.none : OptRel (List.Forall₂ rel') none none)
            | some vs => rw [hxs,hys] at ih; cases ih
          | some us =>
            cases hys : optMap g ys with
            | none => rw [hxs,hys] at ih; cases ih
            | some vs =>
              rw [hxs,hys] at ih
              cases ih with
              | some e'' => simpa [optMap,hx,hy,hxs,hys] using OptRel.some (.cons e' e'')

private theorem optMap_fixed_prefix {f : ℕ → Option ℕ} {H : Row}
    (ok : ∀ x ∈ H, f x = some x) (z : Row) :
    optMap f (H ++ z) = (optMap f z).map (H ++ ·) := by
  induction H with
  | nil => simp
  | cons h H ih =>
    have a := ok h (by simp)
    have b := ih (fun x hx => ok x (by simp [hx]))
    simp only [List.cons_append, optMap, a, b]
    cases optMap f z <;> rfl

theorem ap_fixed_prefix {p : ℕ} {t : R} (m : Seam p t) {H : Row}
    (lo : Low p H) (z : Row) :
    ap (H ++ z) t.1 t.2 = (ap z t.1 t.2).map (H ++ ·) := by
  unfold ap
  split
  · rfl
  · exact optMap_fixed_prefix (fun x hx => m.low x (lo x hx)) z

private theorem map_high_aux {p : ℕ} {f : ℕ → Option ℕ}
    (pres : ∀ x y, p ≤ x → f x = some y → p ≤ y)
    {z Z : Row} (rel : List.Forall₂ (fun a b => f a = some b) z Z)
    (hi : High p z) : High p Z := by
  induction rel with
  | nil => intro y hy; simp at hy
  | @cons x y xs ys e _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact pres x w (hi x (by simp)) e
    · exact ih (fun a ha => hi a (List.mem_cons_of_mem _ ha)) w hw

theorem ap_high {p : ℕ} {t : R} (m : Seam p t) {z Z : Row}
    (hi : High p z) (h : ap z t.1 t.2 = some Z) : High p Z :=
  map_high_aux m.high (ap_rel h) hi

/-- Two literal rows with a common ordered high part. The low
prefix and its step can differ, but are fixed under high copies. -/
inductive Decoration (p : ℕ) : R → R → Prop
  | shape {A B z : Row} {l k : ℕ}
      (a : Low p A) (b : Low p B) (hi : High p z) :
      Decoration p (A ++ z,l) (B ++ z,k)

def img (t r : R) : Option R := (ap r.1 t.1 t.2).map (fun s => (s,r.2))

theorem Decoration.remap {p : ℕ} {t r s : R} (h : Decoration p r s)
    (m : Seam p t) : OptRel (Decoration p) (img t r) (img t s) := by
  cases h with
  | @shape A B z l k a b hi =>
    unfold img
    simp only [ap_fixed_prefix m a,ap_fixed_prefix m b]
    cases e : ap z t.1 t.2 with
    | none => exact .none
    | some Z => exact .some (.shape a b (ap_high m hi e))

theorem decorated_span {p : ℕ} {t : R} {A B : Pat}
    (h : List.Forall₂ (Decoration p) A B) (m : Seam p t) :
    OptRel (List.Forall₂ (Decoration p)) (optMap (img t) A) (optMap (img t) B) :=
  optMapRel h (fun _ _ r => r.remap m)

#print axioms optMapRel
#print axioms ap_fixed_prefix
#print axioms Decoration.remap
#print axioms decorated_span
end LogicUnity.CrossRepo.DotRankWidthFiveSeam
