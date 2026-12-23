# definitions-3: computing with names in plain statements, and a page for readers

## 1. Corrections to apply later (audit 18)

Not applied here, because the lane `recheck` is reading the compiled files. Both are docstrings; no definition or statement changes.

- `RoadCrossRootPlainMain.lean`, line 9: "the six rules and the calls" should read "the five rules and the calls".
- `RoadCrossRootPlainMainTrees.lean`, lines 153-155, docstring of `Word.cutData`: the last sentence "(After an `mk` only the same cut can be used again.)" should read "(A cut that an `mk` has used can
  be used again in the word formed by this `mk`, and in words formed from it by `cat` with a word to the right or by `cap`; not if that word stands to the right in a `cat`.)"

The same correction is made in `EXPOSITION.md`, B.4. Checked by reading: `Word.cutData` and `Word.newStarts` have the clauses of `Wd.dS` and `Wd.dep`; the examples of audit 18 are in `audit-18/scratch/VacPlain.lean`.
