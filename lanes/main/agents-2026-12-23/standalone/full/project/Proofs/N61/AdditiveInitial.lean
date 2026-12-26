-- Origin: logic-lineages, module Proofs.N61.AdditiveInitial; 8 of 74 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.EpsilonBoundary

/-! # AdditiveInitial

2 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`epsilon_gt_additiveCut`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open scoped Ordinal

noncomputable abbrev AdditiveCut : Ord := (ω : Ord)^(ω^ω)

theorem epsilon_gt_additiveCut {a : Ord} (h : (ω : Ord)^a=a) : AdditiveCut<a := by
  have hPos := epsilon_pos h
  have f := (isNormal_opow one_lt_omega0).strictMono
  have h1 : 1<a := by simpa only [opow_zero,h] using (f hPos)
  have h2 : ω<a := by simpa only [opow_one,h] using (f h1)
  have h3 : ω^ω<a := by simpa only [h] using (f h2)
  simpa only [h] using (f h3)

end Proofs.N61
