-- Origin: logic-unity, module LogicUnity.CrossRepo.RnWilken2007SkolemHull; 31 of 881 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.RnAdditiveComponents
import Proofs.N61.IV6LimitClosure

/-! # RnWilken2007SkolemHull

8 of the 59 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnWilken2007SkolemHull:
`lh1`, `rowOne_lh1`, `rowOne_iff_le_lh1`, `boundedReach_iff_not_unbounded`.
-/

namespace LogicUnity.CrossRepo.RnWilken2007SkolemHull

open Classical Ordinal Set

open Order (IsSuccLimit)

open Proofs.N27 Proofs.N61

open LogicUnity.CrossRepo.RnKappaIndex (Laws Closed Wall Min1 IsLh BoundedReach root exists_isLh wall_of_isLh)

open LogicUnity.CrossRepo.RnAdditiveComponents (addR1_laws addR1_closed additive_rowOne_eq_of_zero_or_not_principal)

open scoped Ordinal

private abbrev Rows := OriginalProblems.Patterns.Rows

private abbrev presents := OriginalProblems.Patterns.presents

section Section3

variable {R : Rows}

/-- `lh1 R α` is the greatest `β` with `R 1 α β` when `BoundedReach (R 1) α`, and `α` otherwise. -/
noncomputable def lh1 (R : Rows) (α : Ordinal.{0}) : Ordinal.{0} :=
  if h : ∃ H, IsLh (R 1) α H then Classical.choose h else α

theorem isLh_lh1 (hR : presents (· ≤ 1) true R) {α : Ordinal.{0}} (hb : BoundedReach (R 1) α) :
    IsLh (R 1) α (lh1 R α) := by
  have hex : ∃ H, IsLh (R 1) α H := exists_isLh (addR1_laws hR) (addR1_closed hR) hb
  simpa [lh1, hex] using Classical.choose_spec hex

theorem rowOne_lh1 (hR : presents (· ≤ 1) true R) {α : Ordinal.{0}} (hb : BoundedReach (R 1) α) :
    R 1 α (lh1 R α) :=
  (isLh_lh1 hR hb).1

theorem le_lh1_of_rowOne (hR : presents (· ≤ 1) true R) {α β : Ordinal.{0}}
    (hb : BoundedReach (R 1) α) (h : R 1 α β) : β ≤ lh1 R α :=
  (isLh_lh1 hR hb).2 h

theorem rowOne_iff_le_lh1 (hR : presents (· ≤ 1) true R) {α β : Ordinal.{0}}
    (hb : BoundedReach (R 1) α) : R 1 α β ↔ α ≤ β ∧ β ≤ lh1 R α := by
  constructor
  · intro h; exact ⟨(addR1_laws hR).le h, le_lh1_of_rowOne hR hb h⟩
  · rintro ⟨h1, h2⟩; exact (addR1_laws hR).between (rowOne_lh1 hR hb) h1 h2

theorem boundedReach_iff_not_unbounded (hR : presents (· ≤ 1) true R) (α : Ordinal.{0}) :
    BoundedReach (R 1) α ↔ ¬ unboundedRowOne R α := by
  constructor
  · rintro ⟨b, hab, hnb⟩ hu; exact hnb (hu b hab.le)
  · intro hnu
    change ¬ ∀ c, α ≤ c → R 1 α c at hnu
    push Not at hnu
    obtain ⟨b, hab, hnb⟩ := hnu
    rcases hab.eq_or_lt with rfl | hlt
    · exact (hnb ((addR1_laws hR).refl α)).elim
    · exact ⟨b, hlt, hnb⟩

end Section3

end LogicUnity.CrossRepo.RnWilken2007SkolemHull
