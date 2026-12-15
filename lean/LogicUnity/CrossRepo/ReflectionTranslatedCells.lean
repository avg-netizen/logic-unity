import LogicUnity.CrossRepo.ReflectionRightClosedCells

namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TranslatedCells
open Ordinal Order TaggedSumGame RightClosedCells
abbrev O := Ordinal.{0}

/-- Translation by an arbitrary fixed left prefix preserves the exclusive
right endpoint; ordinal subtraction gives the actual inverse. -/
noncomputable def shiftEquiv (d u : O) : Set.Iio u ≃ Set.Ico d (d+u) :=
  Equiv.ofBijective
    (fun x => ⟨d+x.val,le_self_add,(isNormal_add_right d).strictMono x.prop⟩)
    ⟨by
      intro a b h
      apply Subtype.ext
      exact (isNormal_add_right d).strictMono.injective (congrArg Subtype.val h),
    by
      intro z
      have sub : d+(z.val-d) = z.val := Ordinal.add_sub_cancel_of_le z.prop.1
      have cut : z.val-d<u := by
        apply (isNormal_add_right d).strictMono.lt_iff_lt.mp
        rw [sub]
        exact z.prop.2
      exact ⟨⟨z.val-d,cut⟩,Subtype.ext sub⟩⟩

theorem shift_lt_iff (d u : O) (x y : Set.Iio u) :
    shiftEquiv d u x < shiftEquiv d u y ↔ x<y :=
  (isNormal_add_right d).strictMono.lt_iff_lt

noncomputable def translatedEquiv {d w a : O} (wp : 0<w) (lim : IsSuccLimit a) :
    Blocks w a ≃ Set.Ico d (d+w*a) :=
  (blocksEquiv wp lim).trans (shiftEquiv d (w*a))

theorem translated_lt_iff {d w a : O} (wp : 0<w) (lim : IsSuccLimit a) {x y : Blocks w a} :
    translatedEquiv (d := d) wp lim x < translatedEquiv wp lim y ↔ x<y :=
  (shift_lt_iff d (w*a) _ _).trans (evaluate_lt_iff wp).symm

/-- For an exact interval chart it suffices to show no nonempty row
leaves its cell, and to check the native relation separately inside
a single cell. These hypotheses apply to positive rows; the result
preserves absence of a row as well. -/
noncomputable def translatedRows {d w a : O} (wp : 0<w) (lim : IsSuccLimit a)
    (localRows : ℕ → List (Set.Iic w) → ℕ → Prop)
    (native : List (Set.Ico d (d+w*a)) → ℕ → Prop)
    (nil : ∀ l, ¬ native [] l)
    (noCross : ∀ (x : Blocks w a) (xs : List (Blocks w a)) l,
      native ((x::xs).map (translatedEquiv (d := d) wp lim)) l →
        ∀ y ∈ xs, y.idx=x.idx)
    (inside : ∀ (x : Blocks w a) (xs : List (Blocks w a)) l,
      (∀ y ∈ xs, y.idx=x.idx) →
      (native ((x::xs).map (translatedEquiv (d := d) wp lim)) l ↔
        localRows (limitTag x.idx) (x.pos::xs.map Cell.pos) l)) :
    RowIso (X := Blocks w a) (sumRows localRows) native where
  equiv := translatedEquiv wp lim
  order _ _ := (translated_lt_iff wp lim).symm
  rows xs l := by
    cases xs with
    | nil => exact ⟨False.elim,fun n => (nil l n).elim⟩
    | cons x xs =>
      constructor
      · rintro ⟨same,loc⟩
        exact (inside x xs l same).mpr loc
      · intro n
        have same := noCross x xs l n
        exact ⟨same,(inside x xs l same).mp n⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TranslatedCells

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TranslatedCells.translatedRows
