# check-compare-gap: Gemini's refutation of `CompareC` and `CompareA`

24 December 2026, Claude (Opus 5.6), subagent. A trial at the user's request on one part of row 17 of the blocked list. No safeguard stopped it. Read: `GeminiCrossRootCompareGap`, `GeminiCrossRootCompareGap2`, and the memo of 24 December 03:14.

**Verdict: both refutations hold as stated [Lean].** They are literally about our `CompareC` and `CompareA`. They say that two given programs are silent on some tapes. They do not say that a comparison on `OrdC` or `OrdA` is impossible.

## 1. Over-claims and limits first
1. **"Resolves item 17" is too much.** Only the two sentences `CompareC`, `CompareA` are settled. Whether *some* program compares all pairs is open: for `OrdC` this is equivalent to `NamesC`, for `OrdA` to `NamesA` (`namesC_iff_comparesOn`, `namesA_iff_comparesOn`, by Gemini, read in N:check-gemini-1). The memo says so itself in its section 2; the header of the module does not.
2. **The reason is simpler than the question.** The question was about a tape with a name against one with a term. The counterexamples are tapes with *neither*. Such a tape is compared with nothing, not even with itself.
3. **Both sentences depend on the table `tabS`.** The library now has a larger table `tabU`. Nothing here says what the programs do with another table.
4. **Not settled:** for `cmpC`, whether a tape of `OrdC` with only a term and one with only a name are always compared. Gemini's mixed pair is for `cmpJ`, and its first tape is outside `OrdC`.
5. **Gemini's larger comparison `cmpExt`:** I read only its statements. By the memo it is not proved to answer on all pairs, nor to be computable in the sense of mathlib. I have not checked it further and do not suggest it for a page.
6. The second module proves the same two sentences with the same tape. One of the two is enough to cite.

## 2. What was checked (`scratch/CgGap.lean`, 0 errors, 0 warnings, only propext, Classical.choice, Quot.sound)
| Theorem | Content |
|---|---|
| `c_literal`, `a_literal` | the two sentences with the definitions written out; no hypotheses |
| `second` | the second module: same sentences, same tape |
| `c_tape` | the counterexample for `OrdC`: valid, in `OrdC`, 19 rows, with a rank; for every budget and every tape Q both programs give no answer on (P, Q) and (Q, P) |
| `a_tape` | the same for `newA`: valid, in `OrdA`, 24 rows, for `cmpJ` |
| `a_from_c` | the tape with 19 rows refutes `CompareA` too, so `newA` is not needed |
| `same_rank` | the tape `selfT 0` (15 rows) of `OrdK` has the same rank, and the program names it |
| `never_wrong` | on tapes with a rank every answer of both programs is right |
| `mixed` | `stubP` (12 rows, in `OrdW`, not in `OrdC`) against `selfT 0`: `cmpJ` gives no answer |

*Empty cases:* none. The tapes are valid, lie in the classes and have a rank below H. `CompareOn` asks for a budget f with an answer; the silence is proved for all f, so it is not a matter of a small budget.

*Wrong answer or no answer?* No answer. A wrong one is impossible by `never_wrong`.

*An actual run* gave nothing: in the interpreter of Lean even the control, the tape of 0 against itself, did not finish within 580 seconds. So the silence rests on the proof for all budgets, not on a run.

## 3. The tape with 19 rows
```
(0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (3,4,5,6)/1 (3,4,5,6,7)/2 (0,1,2,5,7,8)/3 (0,1,2,3,8,9)/3 (3,8,9,10)/1 (3,8,9,10,11)/2
(9,10,11,12)/1 (0,1,2,10,12,13)/3 (3,8,13,14)/1 (0,1,2,13,14,15)/3 (3,8,13,15,16)/2 (0,1,2,13,16,17)/3 (3,8,13,15,17,18)/3 (0,1,2,13,18,19)/3 (3,8,13,17,19,20)/3
```
It is the block of a product x·y. Here x is the least fixed point ζ₀ of a ↦ ε_a, and y is the rank of the tape `selfT 0`. Since x < y and y is an epsilon number, x·y = y.
* The program for names works with the ordinals that the table `tabS` generates. ζ₀ lies between ε_(ε₀) and C, and there the table has a gap. So the left factor gets no name, and neither does the product.
* The rank is not a rank of `OrdW`, so there is no term either.
* The rank itself has a name, by another tape. The program fails to read this tape; the ordinal is not the obstacle.

## 4. What is ruled out
Only this: `cmpC tabS` answers on all of `OrdC`, and `cmpJ tabS` on all of `OrdA`. Not ruled out: another program, or the same programs with another table. The three "bridges" in `GeminiCrossRootNamesBridge` that start from `CompareC` or `CompareA` now have a false hypothesis and say nothing; they should not be cited.

## 5. Old and new texts (suggestions; each old text occurs exactly once)
**`lanes/main/cross-root/EXPOSITION.md`, section 7**
Old: ``Does the comparison answer for all pairs of tapes of `OrdC` or `OrdA`, and is there a program that names all their tapes? Statements: `CompareC`, `CompareA`, `NamesC`, `NamesA`.``
New: ``Is there a program that names all tapes of `OrdC` or `OrdA`? Statements: `NamesC`, `NamesA`. This is the same as asking for a program that compares all pairs of their tapes [`namesC_iff_comparesOn`, `namesA_iff_comparesOn`, by Gemini, second reader N:check-gemini-1]. The two comparisons given here do not do it: a tape of `OrdC` with 19 rows gets no answer, not even against itself [`GeminiCrossRootCompareGap.not_compareC`, `not_compareA`, by Gemini, second reader N:check-compare-gap].``

**The same file, section 4, table, row `OrdC`**
Old: `if a tape that is both has its rank between theirs; not proved for all pairs |`
New: `if a tape that is both has its rank between theirs; not for all pairs |`

**The same file, appendix D, "The class OrdA"**
Old: ``it is not proved to answer for all pairs of tapes of `OrdA` [`cmpJ_iff` says when it does]``
New: ``it does not answer for all pairs of tapes of `OrdA` [`GeminiCrossRootCompareGap.not_compareA`; `cmpJ_iff` says when it does]``

**`lanes/main/cross-root/START-HERE.md`**
Old: ``- Does the comparison of ranks answer for all pairs of tapes of the two largest classes, `OrdC` and `OrdA`?``
New: ``- Is there a program that compares the ranks of all pairs of tapes of the two largest classes, `OrdC` and `OrdA`? The two programs given here do not answer for all pairs (`GeminiCrossRootCompareGap.not_compareC`, `not_compareA`, by Gemini, second reader N:check-compare-gap).``

**`lanes/main/cross-root/README.md`, line on open statements**
Old: `` `FourExact`, `CompareC`, `CompareA`, `RestDecided` ``
New: `` `FourExact`, `RestDecided` ``, and after the words on `BlocksAbove`: ``; `CompareC` and `CompareA` are refuted: `GeminiCrossRootCompareGap`, second reader N:check-compare-gap``

**`ROADMAP-DETAILS.md`, CROSS-ROOT, "Also open"**
Old: `which would need blocks for all epsilon numbers below H; the comparison for all their pairs; limit rows`
New: ``which would need blocks for all epsilon numbers below H, and which is the same as a program that compares all their pairs (the two programs given do not: `not_compareC`, `not_compareA`); limit rows``

**`ROADMAP.md`, row CROSS-ROOT:** no change needed; "halts exactly on the pairs `Comparable`" stays right.

**`PROVISIONAL-GEMINI.md`, row 17:** can be marked as checked, with the limits of section 1.

**`RoadCrossRootMainOpen.lean`:** the docstrings of `CompareC` and `CompareA` still say OPEN. I changed no module.
