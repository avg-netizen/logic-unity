# CROSS-ROOT: literal leaves, sources and cuts are never shorter than the computed cost

Modules `RoadCrossRootUniqWay`, `UniqLean`, `UniqExpo`, `UniqMix`, `UniqSrc` (sources in `scratch/`), after `../shortest-tape/`. Everything is [Lean]
unless marked. Lengths are numbers of rows. Result: `longLits : LongLits`, with no hypothesis, so `canonS` is shortest in the whole recursive class.

## 1. Readings of the parser (`UniqWay`, `UniqLean`, `UniqExpo`)
- `flat_len`: along a path from a root to a tape of the same rank the number of rows does not decrease (such a path has no successor call; `M` and limit
  calls do not shorten a tape).
- `cone_len`, `pathLeaf_short`: if `pathLeaf epsStep n U = some A`, there is a block `X` with at most as many rows as `U` that the parser *without*
  leaves reads as the same `A`. (`X` is the first digit of the name; its initial node lies in the cone of the same chain root, and `U` is reached
  from `X`.) `U = X` is not claimed.
- Pure blocks: `Script.process` copies the exponent of an inner loop into both parts of a selection, so counting its letters proves nothing (for 32530
  of the 40320 pure words with 8 rows the count is too large [computation]). The lean script `leanR` leaves out an exponent that is absorbed afterwards:
  `leanR_eval` (same value in every `Flow`, every interpretation), `leanR_wt` (at most as many letters as the word), `score_short`.
- `expo_fit`: if the leaf reader fits, every reading `A` of `expo` fits: `nN f ≤ rows` if `A` has the value of the notation `f`, and `3+wN eC f ≤ rows` if
  the value of `A` lies in `[ε_f, ε_(f+1))`. `read_fit`: this holds for `pathLeaf epsStep n`, every budget.
- `cut_short : smallG n X = some f → nN f.1 ≤ X.length`; `eps_short`: the same for `expo … = some (.ep f .z)` with `cD (.low f)`.

## 2. Leaves that `describe` reads (`UniqMix`)
- `mixed_len (p : Mixed) (h : p.legal) : (blkW (form p)).length ≤ (p.rows epsStep).length`, by `leanE_len` (compiling with `leanR`), `leanE_tidy` (same
  normal form) and `tidy_len` (`tidy` does not lengthen the plain tape).
- `describe_short`, `leaf_short : leafG n U = some D → cD D ≤ U.length`.

## 3. Sources (`UniqSrc`)
- `coef_lt`: the coefficient of an admitted move has smaller rank than the move. `form_mv`: the form of an admitted move is the move of the forms.
- `sO_form (p) (h : p.lv4.isSome = true) : sO (form p.term) = some p`; `src_len`: `cE (form p.term) ≤ (Src.im4 epsStep p).length`.

## 4. Result
- `longLits : LongLits`; `Tr.long : t.Long` for every tree.
- `canonS_shortest (h : canonS P = some Q) (h' : TreeIn P') (hx : HasRankRaw P x) (hy : HasRankRaw P' x) : Q.length ≤ P'.length`.
- `tapeS_shortest (ok : D.Ok) (h : Att D)`: `tapeS D` is in the class, reads `D`, has `cD D` rows, and every tree with description `D` has at least as many.

## Not covered
- Only tapes of the class (`TreeIn`). Whether a tape outside it with the same rank can be shorter is open; nothing is claimed.
- `blkW` is a lower bound for legal Mixed tapes; it is not claimed that it is itself a Mixed tape.
- Nothing about uniqueness of the shortest tape, other measures of size (entries, dyadic charts), or running time.

## Searches before the proofs [computation]
- 499 readable cuts with at most 5 rows (budget 8): none short; none needs `pathLeaf`. Of the 413 with 5 rows, 293 are not pure although their rank is
  small, which refuted the first plan (small rank implies pure).
- All 46233 pure words with 1 to 8 rows: none short.
- 516 admitted moves of 26 sources: `sO` returns the source itself each time.

## Checks
Official build and audit: see `scratch/build-summary.log`. 23 theorems audited (`scratch/Audit.lean`): at most propext, Classical.choice, Quot.sound.
