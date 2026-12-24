# mixed-page: a page for outside readers on Mixed, the ranks and the finite proof

24 December 2026 · Claude (Opus 5.6), subagent · Page: `lanes/main/mixed/EXPOSITION.md`. It takes the place of `lanes/main/i1-review-2026-12-19/REPORT.md` as entry point for Mixed. No module of the library and no roadmap file was changed.

## 1. Where the roadmap says more than its theorem

No statement on Mixed or on the finite proof was found false. In Details, 2b, "Has", these say more than the theorem or leave out a hypothesis:

1. **"a chain name for the exact rank of every recognized tape, computed from the tape alone".** `mixedName` is a search with a termination proof (`Nat.find` over a budget); the library has no theorem that it is `Computable`, and for a base other than ε the base steps are a second input. For the base ε the gap is closed in `scratch/Extra.lean`: `mixed_named`, one partial recursive function halts exactly on the Mixed tapes and returns a name of the rank [Lean, single-file check, not audited]. It is about the translator `transMixedQ` (names as walks), not about the pairs of numbers of `mixedName`.
2. **"exact comparison".** `compare_right` needs two families of base steps for the **same** function F. Computability is proved for the base ε only (`mixed_compare`). For different F only the order of two terms is the same (`mixed_agree`).
3. **"a canonical representative of least depth".** Depth is the number of nested base changes, not of rows. Least among all terms whose rank is at least as large. About rows no theorem was looked for; in 252 small legal terms the canonical tape never had more rows than the given one, and had fewer in 46 [computation, `scratch/Ev.lean`]. (The "canonical tape" of the tape tool is another one, for the larger class `TreeIn`.)
4. **"structural WQO".** The relation compares the terms that the parser reads. No embedding of rows is claimed or proved (also Astra, `R-roadmap-2/REPORT.md`, row 2b). Monotone for ranks if F ≤ G.
5. **"Recognition ... `Computable` (`mixedOcc`)"** is for the base ε.
6. **FINITE PROOF, "The chain is also in Lean"** (ROADMAP): Details says that this Lean theorem is empty as a statement; the short row does not.

Easy to confuse, stated apart on the page: the type τ of the canonical order and the supremum H of the ranks.

## 2. Suggested texts

`scratch/corr.py`: four replacements, two in Details 2b (points 1 to 5), two in ROADMAP (row 2b, row FINITE PROOF; both with a pointer to the page). Each old text occurs once and no table pipe is added (counted before the commit). For the main thread also: a first line in the assessment of 19 December, "Out of date since 21 December (B = O = W = C is proved, H is attained outside Mixed); for Mixed read `lanes/main/mixed/EXPOSITION.md`."

## 3. Checks

- `scratch/names.py` takes all 72 names in brackets from the page, finds each in the library or in `Extra.lean`, and writes `Names.lean` (`#check`, `#print axioms`). `Names.log`: exit 0; at most propext, Classical.choice, Quot.sound.
- `scratch/Extra.lean`: `mixed_named`, `translator_computable` and `mixed_ranked` (put together from the library); `height_zero`, `missed_heights`, `heights_attained`, `missed_succ`, `interior`, `succ_attained`, `counter_not_mixed` copied from Astra's `Boundary.lean` and `Exchange.lean`, so C + 1 and Hₙ were checked again against today's library.
- Daggers: a theorem has none if an audit, or Astra's report, names it, the library theorem it restates, or its A-R number. Found by search in the notes and by reading the rows; proofs were not read again.
- *(hand)*: `PROOF.md` was read in full, not reconstructed. *(source)*: only what notes in the repository quote; nothing was looked up. "From memory" is marked.

## 4. Without a second reader

The page itself; `Extra.lean`; the statements with †: names of ranks (A-R2404 to 2410), `mixed_compare`, `mixed_agree`, the rank-free Lean chain of the finite proof.

Not touched: rows 3, 11, 12 (name and state only), `finite-models` and `completeness` (open there).
