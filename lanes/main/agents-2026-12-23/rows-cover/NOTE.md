# rows-cover: covering of Mixed tapes, read from the rows

24 December 2026 · Claude (Opus 5.6), subagent · Not audited. Only recognized Mixed tapes and their syntactic order ≺; no ranks, no tapes outside Mixed; nothing on strength, independence or novelty.

## What is missing or weak

1. **The relation ⊑ on row positions is not in Lean.** Its two theorems and the lemma on the forest of the rows (Lemma S) are [hand], written today, read by nobody else. The tests below support them.
2. ⊑ works for **canonical codes only**. On all recognized tapes the same relation is wrong: two tapes with 83 rows each, U ⊑ V and U > V (`PROOF.md` 6, pair 3). Whether another relation on positions works for all recognized tapes is open.
3. ⊑ is not a plain embedding of rows. It needs four things read from the rows: sections, kid rows (moved into the section of their piece), repeated rows (left out), direct rows (parent kept). For two of them a pair of tapes shows that without them the order is violated; without the third (repeated rows left out) the proof of good pairs fails at a pair. "Direct" is needed because the level of a move is the number of certain children.
4. That `Tre` is "defined from the rows" means: it is a relation between rows and trees with clauses on rows, and at most one tree belongs to given rows. It is stated with "there is a legal source with these rows"; the clause for a move takes the kids as legal sources.
5. `TCov` compares trees, not positions. It is the old `Cov` in other words; its theorems are carried over from `cov_clash`, `cov_good`.
6. `cov_tre`, `tcov_*` ask that U, V are coded lists (`Ls`), which printed tapes are.

## Results

| | Statement | Grade |
|---|---|---|
| 1 | With the order reversed, "no sequence of canonical codes descends" is refuted in RCA₀: `rcdSent_not : Prv RCA (∼rcdSent)`; the tapes print(asc n) are canonical and ascend in every model (`asc_code`) | [Lean] |
| 2a | The tree of a reading is a function of the rows, for all legal sources in every model: `tree_rows`, `tre_fun`; clauses `tre_fac`, `tre_rai`, `tre_mov` | [Lean] |
| 2a | On recognized tapes `Cov U V` ⇔ `TCov U V` (`cov_tre`); so covering does not depend on the source that the parser finds. `tcov_clash`: excludes V ≺ U. `tcov_good`: good pairs from KT(Σ) | [Lean] |
| 2b | The relation ⊑: a map of row positions with four conditions (`PROOF.md` 1) | definition |
| 2c | Canonical codes: U ⊑ V ⇒ not V ≺ U (Theorem 1); KT(Σ) ⇒ good pairs for ⊑ (Theorem 2) | [hand] |
| | 6369 canonical tapes, all pairs: 400,271 with ⊑, none against the order; 358,601 with embedded trees, ⊑ in each case; forest as in Lemma S on all | [computation] |
| | Pairs of tapes that show what cannot be left out, and that ⊑ fails on tapes that are not canonical (`PROOF.md` 6) | [computation], values checked with the comparator of `audit-mixed/scratch/sec2.py` |

Checks: official build of the four modules (exit 0), kernel replay (exit 0), axioms propext, Classical.choice, Quot.sound (`scratch/stmts.lean`).

## Where the border is

No step led to rows 18 or 19 of `BLOCKED-OPUS56.md`: ⊑ is a quasi-order between canonical Mixed tapes, not a definition of the order ≺, and nothing is said about valid tapes outside Mixed. No safeguard stop.

## Next, if wanted

Theorems 1 and 2 in Lean. The parts: Lemma S (the largest one, about tapes), Lemma M with Lemma L, Lemma G. On ℕ first, with inductive forests. Before that a second reader for `PROOF.md`, best for Lemma S (c) and Lemma M.

## Files

Modules `lean/LogicUnity/CrossRepo/RoadWeakBaseRco{Rev,Form,Tree,Cov}.lean`. `scratch/`: `skel.py` (the relation from the rows; `show` prints a tape), `incl2.cpp`, `incl3.cpp` (all pairs), `struct.py` (Lemma S), `facts.py`, `pairs.py`, `big.log` (the result for 6369 tapes); `gen.py`, `incl.cpp`, `show.py` are the first attempts. `scratch/corr.py`: suggested texts for ROADMAP.
