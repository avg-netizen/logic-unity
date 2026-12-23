# CROSS-ROOT: the normal form of a tape, computed from its rows (23 December 2026)

Modules `RoadCrossRootWqo{Canon,Fac,Step,Parse,Normal,Fine,NormalEx}` (additive; nothing else changed). Everything is [Lean] unless marked.
**CROSS-ROOT itself stays open.** Markers and amounts are not computed here: a tape can have a normal form without having a described tree.

## 1. Canonical words (`WqoCanon`, commit 42f3a53)
`Co.canon`: `cat` bracketed to the right, neighbouring placed blocks joined, neighbouring groups of rows to one cut joined.
**`Co.Rw_canon`: `Rw a b ↔ a.canon = b.canon`** for all `a`, `b`, without `Ok`. `Rw` is decidable (instance), `canon_canon`: idempotent.
`reading_canon`: words with amounts have the same rows at a slot above 4 exactly if the canonical forms of `e.nf j`, `e'.nf j` are equal.

## 2. Reading a word (`WqoStep`, `WqoParse`)
- `stepOf j T` finds the code of a step (`none` for ε, or stage and rows of position and coefficient). `stepOf_iff` (`4 < j`): it answers `some s` exactly
  if `s.Ok` (the coefficient is not empty and starts with a row to its root) and `T = s.step j`.
- `Co.Good c j`: `c.Ok j`, and every step has a code. `Co.chk_iff`: decided by `chk`.
- `Co.pw j S`: one pass for the marks, one pass that builds the pieces, then a check. `Co.pw_word` (`4 < j`): for good `e` it returns `some e.canon`
  on `e.den j`. `Co.pw_iff`: `pw j S = some d ↔ d.Good j ∧ d.den j = S ∧ d.canon = d`.

## 3. Letters (`WqoFac`)
A canonical word joins a letter and the closings after it to one block. `fac X` cuts a block into its smallest factors from the rows alone:
`fac_product`: `fac (product X Y) = fac X ++ fac Y`; `fac_prod`: the product of the factors is `X`. So the letter is seen again.

## 4. The normal form (`WqoNormal`, commit 343b5a2)
`nfT U : Fm`. `peelT U` gives the shortest non-empty bottom such that the rest of the tape is a good word, and that word in canonical form (`peel_some`,
`peel_none`). The bottom is opened if it is a `stub`, otherwise kept literally. The same is done for the two parts of every step and for the factors of all placed blocks.
- **`Tr.nf_tape`: if `s.desc = some D`, then `s.nf = nfT s.rows`.** `Tr.nf` is computed along the tree. It uses rows only for literal bottoms,
  for the letters of `sm`/`ovr`, for the fixed blocks of closings, and for `put` letters that `fac` cuts further.
- `Tr.nf_iff`: two described trees have the same form exactly if they have the same rows.
- `nf_rows`: `(nfT U).rows = U` for every tape; `nf_inj`.
- `work_le`: **`work U ≤ U.length ^ 3`**. `work` counts the rows handed to the word reader `pw`, over all suffixes tried and all recursive calls. It does not count the
  steps inside `pw` (two passes, list look-ups, the comparison at the end), `stepOf` or `fac`. `kids_tot`: the tapes of the recursive calls of one level together
  have fewer rows than the tape.

For the agent on `fast-reader`: `peelT`, `Co.steps`, `stepOf`, `Co.facs`, `fac` give the structure; `peel_app` and `nf_over` say how a word over a tape changes it. The bottom of
`nfT` can be shorter than the bottom of a described tree: a literal leaf is opened if it ends with a good word.

## 5. An order on tapes (`WqoFine`)
`covF U V := covT U V && formLe U V`; `formLe` decides whether the normal form of `U` embeds in that of `V` as a finite tree with the gap condition (`emb_iff`; rows of literal bottoms, `stub`s,
steps with stage and parts, factors; the bracketing and the cuts of words are not compared). `covF_refl_iff`: reflexive exactly on `TreeBase`; `covF_trans`, `covF_antisymm`, `covF_wqo`, `covF_rank`.
`covF_strict`: strictly finer than `covT` (`mixT`, `rowThree`). `formLe_wqo`: `formLe` alone is a well-quasi-order on all tapes, but `form_not_ranks`: it is not monotone
for the ranks (`capT`, `rowThree`), also not together with `rowsLe`. So the rank part of `covF` comes only from `cov`.
`subL_eq`: the list embedding `subL` equals an early match without branching.

## 6. Runs [computation], interpreter
Work and length for eleven example trees: `rowThree` 415 rows for a tape of 74, `bigT` 1530 for 170, `letT` 510 for 54, `stub rowTwo` 1711 for 54 (no word at the end, so all suffixes
are tried). All eleven together took about 3 s with loading. Checked by the kernel in `WqoNormalEx`: `top_three`, `top_letter`, `top_leaf`, `work_three`.
A run of `cov` and `rowsLe` on all pairs of nine trees was stopped after 170 s; the cause was not separated (`cov` can use the exact search, `subL` branches).

## Not covered
- Markers and amounts: whether a tape has a described tree (this is `fast-reader`).
- A bound on elementary steps of the whole program. The bound is on rows handed to `pw`.
- `covF` with a rank proof that does not use `cov`.

Checks: `scratch/build-summary.log`. Audits: `scratch/Wqo{Canon,Normal,Fine}Axioms.lean`, 7 + 31 + 20 theorems, at most `propext`, `Classical.choice`, `Quot.sound`.
