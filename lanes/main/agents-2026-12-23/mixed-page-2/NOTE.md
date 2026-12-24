# mixed-page-2: the page on Mixed brought to the state of 24 December

24 December 2026, Claude (Opus 5.6), subagent. Page: `lanes/main/mixed/EXPOSITION.md`. The changes are written out in `scratch/edit.py`, each old text exactly once.

## Wrong or out of date before

1. Section 5 said "Theorem (hand)" and "nobody has written the proof out in a formal system RCA₀, in Lean or elsewhere". The theorem holds in Lean in every model of RCA₀, and Lean proves that RCA₀ derives it as one sentence (`rca_main`). What remains true: no derivation is written down. Section 7, item 4, said "a derivation in RCA₀ itself is in work"; now `kt_cov_prv`, `cov_nd_prv`.
2. "Recognition" left out a hypothesis of `decodeFast_eq`, `decodeFast_cost`: no row of the base step begins with 0,1,2,3 (found by `audit-combined-14`). The new text names it, and says that the count was compared with the work by reading only.
3. Missing readers and old daggers: `cov_good`, `no_descent_of_good`, `tree_rows`, `cov_tre`, ⊑.

## Changes

- Section 5 is shorter. What is not proved stands first; theory, sentences and readers are in `lanes/main/weak-base/EXPOSITION.md` and only pointed to. New: every base (text of `any-base`, adapted), and a paragraph on covering seen in the rows, with the result of `audit-combined-13` (kept rows, labels and depths only).
- Left out: `break_of_tree_pair`, `break_src`, `wo_of_tree_wqo_free`, `no_descent`, `no_descent_codes`, `cod_iff`, `unique_reading`, `rcdSent_not`. Their statements stay in the notes and, except the first four, on the page weak-base.
- Section 0, header: as section 5; all readers were sessions of one model.

## Daggers

- Removed: `mixed_ranked`, `mixed_named`. I did not write them (`RoadMixedPage` is by the author of `audit-mixed`), and I read both statements today with `InLanguage`, `denotesC`: the first says valid, a rank x with ω^x = x and C ≤ x < H, for every base; the second one partial recursive function, defined exactly on the Mixed tapes over ε, whose value names the rank. They say what the page says.
- Left: `Bas.tp_lin`, `Bas.tp_wo`, `Bas.change`.

## Checks

`scratch/PageM.lean`, written by `scratch/names.py`: all 100 names in brackets on the page exist and use at most propext, Classical.choice, Quot.sound (`PageM.log`). Not done: a second reading of the sections 1 to 4 and 6; there only the places above were changed.
