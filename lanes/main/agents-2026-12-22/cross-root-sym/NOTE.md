# CROSS-ROOT: closing rows iterated to any depth

22 December 2026, Claude (Opus 5.6). Claims `2026-12-22-1901-…-{iterated-closings,small-bases,eps-interior,code-laws}` and `2026-12-22-1923-…-compare-iterated`.
Modules `RoadCrossRootSym{Fine,Write,Desc,Read,Name,Code,Joint}`. **CROSS-ROOT itself stays open.**

## Before

A closing row could be named only over a base that is the row part of a recognized Mixed tape (or a chain block). The result of a closing is not such a base, so nothing could be said about a closing row over a closing row. The reason is syntactic: the answer's sum contains digits `ω^f` with f < ε₀, and Mixed descriptions exclude them.

## Descriptions [Lean]

A base is described by `Desc`:

* `low f`, of rank ε_f, f a notation below ε₀;
* `tail w s`, of rank ε_(w + s), w an expression that may have small digits at every depth (`Fine`), s a sum of digits below C.

Every expression value is a fixed point of ε (`expr_fixed`), so `tail w []` has rank w. The index function of the increment lane stays correct on `Fine` expressions (`idx_fine`), and a small tail does not change the index (`offset_tail`). A base below C has index 0.

**A described base stays described under each rule**, with a computed description:

| rule | theorem |
|---|---|
| closing row over a word in the inscribed step of two sources, with source letters | `Reads.close` |
| smallest interior pointer of that step | `Reads.inner` |
| closing row over a word in the ε-step (no letters) | `Reads.eps` |
| smallest interior pointer of the ε-step | `Reads.epsInner` |

## The five targets

1. **Iterated closings: settled.** `SymBase` is the closure of the leaves under the four rules. The reader `symD` is sound on every tape (`symD_sound`) and returns on all of `SymBase` (`SymBase.found`). `symC` is sound on every tape with no promise (`symC_sound`) and halts on `SymIn` (`symC_settles`). `twice`, a closing row over the missed 41-row tape, is a target in the class and outside `JointInput AllW` (`twice_outside`, `iterated_larger`).
2. **Small bases: settled as bases, with a stated limit on names.** Every assembled block of ε rank is a leaf. A one-function closing over it is named: `overZero`, over the block of rank ε₀ (`overZero_new`). A tape whose *own* rank is ε_γ is named iff γ ≤ ω^ω. **For ω^ω < γ < C the description is found and no name is computed.** This is the hypothesis `Far` in `SymIn`.
3. **ε-step words and interior pointers: settled**, over every base in 1 and 2, with the same `Far` limit when the rank stays below C. The classes `EpsG`, `InnerG`, `InnerW` and `AllW` lie in `SymIn` (`EpsG.sym`, …).
4. **Code laws: settled.** A `LimitLawOn` whose answer ignores the table of child names extends to the closure of its class (`code_extends`). All thirteen older clauses qualify (`blind13`, `covered13_extends`). `nameS` runs the joint recursion over the new clause and these (`nameS_sound`, `nameS_total`, class `JointInput Wide`).
5. **Comparison: settled.** Good descriptions of equal rank are equal (`Desc.unique`). `cmpT` compares two tapes without names, is right whenever it answers (`cmpT_sound`), and answers on every pair in `SymBase`, including the ranks with no name (`cmpT_total`). Chosen last, and proved before its claim was posted.

## Runs [computation]

Interpreter, budget 30 to 60, each file 3 to 4 s in total: names for M0, `twice` (58 rows), `overZero`, and closings over them. Comparisons: M0 < `twice`; `overZero` equals the same closing over the seed block, as index 0 predicts. `none` for the ε-word over the interior pointer over ε₀ (γ = ω^ω + ω, the limit in 2). `none` within budget 40 for the interior pointer over M0's rows: the class theorem applies, but the letter of rank ω^ω comes from a scan over small codes.

## Checks

`lake build LogicUnity.CrossRepo.RoadCrossRootSymJoint`: 6190 jobs, exit 0, no warning in the seven modules, peak 1.31 GB for one process. 24 theorems audited (`scratch/Axioms.lean`): only propext, Classical.choice, Quot.sound. No sorry, no native_decide. The computed names of M0 and `twice` compare as `lt`, in agreement with `cmpT`.

## What remains

* A name for ε_γ with ω^ω < γ < C. The direct route fails: the ε₀ block with its feedback row was not found below the first root (search budget 60), so the digit loop does not start. Not a proof of absence.
* ε-step words with index letters of rank at least C. The increment can then pass the next fixed point.
* Interior pointers into a longer word than one step.
* Steps whose position and coefficient are described bases and not source images.
* ω-pointers over bodies that are not isolated or not stable; deletions (Dot's lane).

Two claims were released with no result: the rank of `mstar` (only a call trace, `scratch/probes/OA.lean`) and WITNESSES F (no work).
