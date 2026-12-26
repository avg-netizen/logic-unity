-- Origin: logic-unity, module LogicUnity.CrossRepo.RnKruskalCover; 10 of 453 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.Notation
import LogicUnity.CrossRepo.RnCorrespondenceCap

/-! # RnKruskalCover

3 of the 44 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnKruskalCover:
`pat`, `CodeCovers`, `codeCovers_of`.
-/

namespace LogicUnity.CrossRepo.RnKruskalCover

open Ordinal

open OriginalProblems.Patterns

open LogicUnity.CrossRepo.RnCorrespondenceCap (Pat2 PCov)

/-- The finite order-two pattern of an original code. -/
def pat (c : ℕ) : Pat2 := ⟨size c, fun k i j => rel c k i j⟩

/-- `c` covers into `d`: Carlson's covering of finite patterns (pure case). -/
def CodeCovers (c d : ℕ) : Prop := ∃ h, PCov (pat c) (pat d) h

theorem codeCovers_of {c d : ℕ} (g : ℕ → ℕ) (hg : ∀ i < size c, g i < size d)
    (hmono : ∀ i j, i < j → j < size c → g i < g j)
    (hrel : ∀ r, (r = 1 ∨ r = 2) → ∀ i < size c, ∀ j < size c, rel c r i j →
      rel d r (g i) (g j)) : CodeCovers c d :=
  ⟨fun i => ⟨g i, hg i i.2⟩, fun a b hab => Fin.mk_lt_mk.mpr (hmono a b hab b.2),
    fun r hr i j h => hrel r hr i i.2 j j.2 h⟩

end LogicUnity.CrossRepo.RnKruskalCover
