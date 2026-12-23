# CROSS-ROOT: general closings, a complete reader, names with no gap

22 December 2026, Claude (Opus 5.6). Claims `2026-12-22-1935-…-{deletion-clause,eps-letters,described-steps,inner-words,closure-compare}`, `2026-12-22-1955-…-{small-letters,stage-steps,letters-no-search,reader-no-scan,small-parts}`, and `…-names-everywhere`.
Modules `RoadCrossRootGen{Desc,Word,Stage,Syn,Name,Budget,Parse,Cut,Fast,Read,Ord,Joint,Exact}`. Dot's `DotCrossRootJunk*` (25 files) and `DotCrossRootGapAll` are filed unchanged from the inbox; both are used here. **CROSS-ROOT itself stays open.**

## The class [Lean]

A base of ε rank has a description (`Desc`): `low f` for ε_f with f < ε₀, or `idx c` for ε_c with c a good sum whose lead is an expression. Any good sum can be added to the index (`Desc.add_spec`).

A tree (`Syn`) is built from leaves (recognized Mixed tapes, assembled blocks of ε rank, source images) by putting over a described base:

* a word in the ε-step, or in the inscribed step **of any stage i** (`idxS_spec`, `head_rankS`), whose position and coefficient are **described trees** of expression rank, fine at stage i;
* with an open word, a closing row, or the smallest interior pointer over **any word**, which adds β·ω^ω (`inner_word`);
* words may contain letters: described trees of expression rank (≥ C), or any block read with a rank below ε₀ (`smallG_sound`).

`Syn.reads`: the rows of a described tree are a block of exactly the described rank.

## Results by target

1. **Deletions: settled for tapes that reach no transient call.** Dot's name for M-free tapes is a clause of the joint translator `nameT` (`nameT_sound`, `nameT_total` on `JointInput WideG`). `translator_rest`: a valid ranked tape is in the closure, or has a prime part outside `WideG`, and that part reaches a transient call. Tapes that do reach one are not covered in general.
2. **ε-words with letters of rank ≥ C: settled** (`Syn.eps` with `Wrd.put`).
3. **Steps with described position and coefficient: settled** when both ranks are expression values. `deep` (a closing whose position is a closing) is a target outside `JointInput SymIn` (`deep_outside`, `general_larger`).
4. **Interior pointers over longer words: settled**, for the smallest interior pointer.
5. **Comparison on the closure: settled on a stated class.** `cmpV` compares two tapes without names, is right whenever it answers (`cmpV_sound`), and answers on `OrdIn`: general closings, assembled blocks, M-free tapes, closed under isolated sums, ω-pointers and unary calls (`cmpV_total`). Tapes given only by a path are not in `OrdIn`.
6. **Letters of rank below ε₀: settled.** Letters of rank between ε₀ and C are not.
7. **Steps of every stage: settled**, with position, coefficient and letters fine at that stage.
8. **Blocks of rank ω^f without a search: settled.** `cutOf f` is computed by recursion on f (`cutOf_spec`) and equals the result of the old scan (`pickQ_cut`). The writer on it returns whatever the old one returned (`writeC_hits`).
9. **Reader without a scan: settled.** `readG_iff`, `deepG_iff`: the search returns D exactly when a tree with leaf budgets ≤ n, these rows and description D exists. It looks only at pieces of the tape. Larger budgets keep every reading (`leafG_mono`, `smallG_mono`). The leaf budget itself has no bound here.
10. **Positions or coefficients of rank below C: an exact obstruction, not a name.** `parts_of_describable`: over a described base of rank ≥ C, if a closing or interior row has the rank of *any* description, then its position and coefficient have expression values fine at that stage. So with either part below C the rank has no description (`small_parts_outside`), and new terms are needed.
11. **Names with no gap: settled.** With Dot's `name_total`, every described rank has a name (`nameC_total`); the hypothesis `Far` of the earlier clause is gone (`genC_settles`).

## Runs [computation]

Interpreter. Thirteen sample tapes of 10 to 62 rows, read from raw rows: twelve named in 0.04 to 2.2 s at budget 60, among them two whose rank or base lies in the former gap, and the two interior pointers that had no name while the letter scan was in place. One (`t3`, a stage-0 closing over a stage-1 closing) needs a larger budget than 60; it was named from its description at 80.

Limits seen: the fast reader and the complete one did not finish within 50 s on trees of 147 and 172 rows. The complete reader alone takes 0.1 to 28 s on the samples of 10 to 62 rows. One run of it over three altered tapes together did not finish within 50 s. The fast reader is unproved, but its answers are checked (`chk_sound`).

## Checks

`lake build` of the modules above: exit 0, no warnings in the thirteen `Gen` modules, peak 1.28 GB for one process (`scratch/build-summary.log`). 41 theorems audited (`scratch/Axioms.lean`): only propext, Classical.choice, Quot.sound. No sorry, no native_decide.

## What remains

* Prime tapes that reach a transient call and are not general closings.
* Closings with a part, or a letter, whose rank is not an expression value: below C, or like ε_(C+ω). `parts_of_describable` shows that descriptions must be extended for these.
* The uninscribed step of stage i ≥ 1 as the step of a word.
* Interior pointers other than the smallest.
* ω-pointers over bodies that are not isolated or not stable.
* A bound on the leaf budget, and so a proved bound on running time.
