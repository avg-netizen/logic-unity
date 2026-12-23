# Review of `cross-root/EXPOSITION.md`; `rowE` renamed

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-0449-claude-opus56-exposition-review`. No new mathematics in the library. **CROSS-ROOT itself stays open.**

`FIRST-READING.md`: what a first reader did not understand, and ten examples worked by hand. Line numbers there are those of the version before this review.

## Checks
- **Section 1.** The rules were programmed in Python from the words of the text alone (`rank_from_text.py`) and compared with the Lean function `rawStep` on 677 calls of random valid tapes: no difference (`gen.py`, `scratch/RuleTest.log`). 80 of the random tapes insert rows when completing;
  the calls used rule 2 157 times, rule 3 6, rule 4 19 (m = 1 or 2), rule 5 495. This is a test, not a proof. [computation]
- **Names.** Every bracketed name was looked up and its statement and the definitions behind it compared with the sentence (`stmts.py`).
- **Examples.** All run again with `tape.sh` (`examples.batch`, `examples.out`, `examples2.out`): no difference. C·ω, C·C, C^ω, before computed outside the tool, now with `--product` and `--power`: 14, 23, 15 rows as stated.

## Corrected statements
1. Copying: the text did not say that a row with a = 0 cannot be copied, nor which step a copied row has. Without the first, rule 2 cannot be applied by hand.
2. Completing was not defined, so the rank was not defined. Now it is.
3. "Isolated" had a "small condition"; now it is stated (`Shell`).
4. Descriptions of the second form: an exponent f that stands alone must be positive (`Pos`), so c is a limit. The text allowed c = C+1. In fact ε_(C+1) is the rank of a valid tape (C and an ε-jump) and of no tape of the class [Lean, `after_core` in `scratch/Extra.lean`, not in the library].
5. The rows after C in T_n belong to F_(n+1), not to F_n: the rank of T_n is `ceilingAt (stage F n)`, the first value of F_(n+1) above C.
6. "Attained" in the second form is now stated exactly (`Held`).
7. Section 6 said "we have no tapes for all" epsilon numbers from ε_(ε₀) to C. But every ordinal below H is the rank of a tape reached from some T_n (`named_iff`, existence). Corrected; `named_iff` is now stated in section 4.
8. The Veblen function "with coefficient q at position p" was not defined; now it is, after `TransfiniteVeblenCodeSem.Sec`.

## The points of `exposition/UNSURE.md`
1. Kept, reworded. A search for `Valid P → Ranked P` in `CrossRepo` finds only equivalences and theorems with further hypotheses.
2. Decided: completion and the condition `Shell` are written out.
3. Decided: each round doubles the rows after the second, all of rule 3; the text says so.
4. Kept as it was; whether a specialist would name these patterns differently was not checked (the definition is in the vendored `Alexander313`). The text says which two facts about C are used.
5. Decided: right, up to the missing definition (8 above) and the condition in 4 above.
6. The glosses of `hi`, `mk`, `ovr`, `sm` are gone; the names remain. The closing row is described by `closeAt`. The tree constructor `stub` is now mentioned.
7. The clause stays general and names `Tr.le`.
8. Reworded: the largest jump in the canonical form of the rows. "Exact tests" are left out.
9. The two older bounds (`reader_calls`, `totalE_calls`) are replaced by those for `treeB`; that every test is counted is marked as read off the program.
10. `Clear` is right as described. The five operations of `Assembled` are now listed (`joinBlocks`); its basic blocks are still only "certain blocks".
11. `Pure` is written out, `advance` described, `Covered` described by its main case. `GapT` and the products and powers of `BlkN` remain vague.
12. Said in the first line of section 6.
13. Reduced to "certain tapes that end with a row as in rule 4".
14. Kept: no proof of a lower bound among all valid tapes was found.

## `rowE`
Now `rowOrd` in `SameRank`, `SameLex`, `SameTwo`, `SameShort`, also in the derived names; `rowE` in `WqoEv` is unchanged. Commit 6dccdb5. Official build 6275 jobs, EXIT 0 (`scratch/build-summary.log`); `scratch/Both.lean` imports both sides together. Statements unchanged up to the name (compared by `sed` with the old files).

## Still hard to read
Leaves, amounts and canonical forms of words (section 2), the words on `nameN` and `nameP` (section 5), and the constant C, which is named by its source and not defined. The text has about 5400 words by `wc`, before 4400; the growth is the definition of completing, the Veblen functions, and `OrdP`.
