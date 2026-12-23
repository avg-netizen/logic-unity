# CROSS-ROOT: rows with interior pointers inside words, at any depth

22 December 2026, Claude (Opus 5.6). Claim `2026-12-22-2127-claude-opus56-interior-rows-in-words`.
Modules: new `RoadCrossRootTreeStep`, `RoadCrossRootDeepEx`; extended in place
`RoadCrossRootTree{Syn,Read,Fast,All}`, `RoadCrossRootPtr{Law,Read,Ex}`. **CROSS-ROOT stays open.**

## What changed [Lean]

A word may now contain, as pieces, closed rows with an interior pointer: `inn` (smallest pointer) and
`ptr` (pointer to the cut between two words). With the closing `cap` these are the closed rows
(`Wd.shut`). Such rows can stand inside words, inside other closed rows, in bases, positions,
coefficients and letters.

- `innStep_exact`, `ptrStep_exact`: over a word of amount β, both add `β·ω^ω` in the step.
- `Wd.shuts`: a closed row has the same rank over every base up to its largest part.
- `every_row`: **every closed row over any word of described steps over a described base is in the
  class**, without a size bound on the parts, and with a pointer to any cut of the word.
- All theorems of the recursive class hold for the larger class with unchanged statements: exact
  reader (`treeD_iff`), names (`nameZ_total`), comparison (`cmpZ_total`), joint translator
  (`translator_restZ`).
- `PtrBase.tree`: the separate class of `RoadCrossRootPtrRead` is included.

## Examples

`deepT_in` (kernel): a closing over a word with a pointer row as a piece and, as a letter, a closing
over a word with a smallest interior pointer. [computation] The fast reader takes 0.25 s, 0.15 s and
23.3 s on 47, 46 and 114 rows.

## Not covered

- A pointer into a closed row nested inside the word that was closed last.
- No bound on the leaf budget, hence none on running time.

Lake build: exit 0. Axiom audit of 29 theorems: only `propext`, `Classical.choice`, `Quot.sound`.
