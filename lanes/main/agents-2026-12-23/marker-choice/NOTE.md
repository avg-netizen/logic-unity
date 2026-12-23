# CROSS-ROOT: the choice of markers, and a class test on the normal form (23 December 2026)

Modules `RoadCrossRootWqo{Amt,Let,Sound,Snd,Top,Comp,Find,Ans,Cls,Class,ClassEx}` (additive; nothing else changed). Everything is [Lean] unless marked.
**CROSS-ROOT itself stays open.** This is about the recursive class (`TreeBase`) only.

Common hypotheses. `g` is a pair of tests, `g.sm` for small blocks and `g.tp` for tapes. `ExaR g`: both are exact, that is `g.sm X = some f ↔ ∃ n, smallG n X = some f`
and `g.tp U = some D ↔ ∃ s : Tr, s.rows = U ∧ s.desc = some D`. Exact pairs exist: `descT_exact` (`smT`, `descT`) and `clT_exact` (`smT`, `clT`). `Reads V D`: `D` describes some tape `V`.
"Known key": `k` is the key of some step of the class (`∃ s : Sp, s.key = some k`). Slots are above 4. `C` is a good canonical word: `C.Ok j`, `C.canon = C`.

## 1. Is there a choice of markers with an amount? (`WqoAns`)
`Co.am (keyG g) (letG g) D C j k` computes an amount from the canonical word alone. No marker is searched.
- **`Co.amount_iff`**: it is `some c` exactly if `∃ e : Wd, e.den j = C.den j ∧ e.inc D k = some c`. `Co.amount_isSome`: the same for "some amount".
- **`marker_forced`**: if `e.inc D k = some c` and `c ≠ []`, then `k` is the largest step of the canonical word with the rows of `e` (`Co.top`).
  `cap_marker`: so the marker of a closing `cap s a` that has an amount in any step is the largest step of `a`.
- `no_amount`: a word with a step above `k` has no amount in the step `k`.

## 2. Does the amount depend on the choice?
No. **`amount_rows`**: over one described base, at one slot above 4 and in one known step, two words with the same rows that both have an amount have the same amount.
This is `Wd.inc_unique` of the library with its slot hypothesis removed (`at_all`). Whether there is an amount does depend on the choice: `marker_wrong` (`WqoClassEx`).

## 3. A test for the class that reads the normal form (`WqoCls`, `WqoClass`)
`lev B g F` is one level: `F` is a normal form; it uses the literal test `B` and `srcG` on the rows, `g.tp` for the stub, the bases, the parts and the letters, and `rowN` for
every word that ends the canonical word of `F`. `cl S B U` applies it to `nfT U` and calls itself. No trees and no words are enumerated.
- **`cl_iff`**: if `S` is exact for `smallG` and `B` for `leafG`, then `cl S B U = some D ↔ ∃ s : Tr, s.rows = U ∧ s.desc = some D`.
- **`cl_tree`**: if only the positive answers of `S` and `B` are right, the positive answers of `cl S B` are right.
- **`clT_iff`, `class_iff`**: without hypotheses, with the budgets `rowsFuel` in the two tests: `TreeBase U ↔ (lev lfT ⟨smT,clT⟩ (nfT U)).isSome`.
- `lev_agree`: the level for `U` depends on `g.tp` only for tapes with fewer rows than `U`. `cl_nf`: the equation of the test.
- `clQ N`: the same with the budget `N` in the two tests. `clQ_tree`: its positive answers are right, for every `N`. Completeness is not proved for a fixed `N`.

**Literal leaves are what stands in the way of running it.** `clT` is a program with a proof, but `rowsFuel` is too large where a literal test fails: a run on the example tapes was killed
after 69 s. So the statement to use is `cl_iff`, relative to tests for literal leaves and for small blocks; `clQ 60` is what was run.

## 4. Runs [computation], interpreter, `scratch/Runs.lean`
`clQ 60` against `treeF 60` (times in ms, one run each, load of the machine not controlled):

| tape | rows | answer of both | `clQ 60` | `treeF 60` |
|---|---|---|---|---|
| `rowOne` | 28 | some | 24 | 28 |
| `mixT` | 46 | some | 65 | 310 |
| `capT` | 51 | some | 96 | 410 |
| `rowThree`, first 40 rows | 40 | none | 45 | 533 |
| `rowThree` | 74 | some | 350 | 487 |
| `rowLet` | 82 | some | 3071 | 3500 |

`clQ 60` alone on a tree of 120 rows (a closed row over `rowThree`): 11 s. By the kernel in `WqoClassEx`: `finds`, `rejects`, `marker_wrong`; proved: `step_no_eps`.

## Not covered
- A bound on the work. The recursion goes to shorter tapes only, but the same prefixes are tested again; there is no table.
- A feasible exact test for literal leaves or for small blocks.
- Steps `k` that are not the key of a step of the class, slots up to 4, bases without a description.

Checks: `scratch/build-summary.log`. Audit: `scratch/WqoClassAxioms.lean`, 23 theorems, at most `propext`, `Classical.choice`, `Quot.sound`. No new name clashes with Main and Tool (`one-import/scratch/Dups.lean`).
