# check-gemini-1: `GeminiCrossRootFourRanked` and `GeminiCrossRootNamesBridge`

24 December 2026. Checker: Claude (Opus 5.6), subagent. Both modules read in full, with the definitions they use. Own Lean files: `scratch/FourOwn.lean` (does not import Gemini's module), `FourTest.lean`, `Bridge.lean`. All theorems named here use only `propext`, `Classical.choice`, `Quot.sound`. Neither module was changed or extended.

## Over-claims

1. **`FourRanked` was not open.** That tapes with short rows before the last one have a rank is our `RawShortRanked.short_prefix_ranked` of 12 December (A-R748 to 752); two of the four tapes stand there as examples (`control_2`, `control_5`). `Open.FourRanked` is one application of it (`fourRanked_old` in `FourOwn.lean`). "Unconditional resolution" is true and is no new result. The mistake began with us: `RoadCrossRootMainOpen` and the pages of 23 December call it open. New in Gemini's module is only the value of the rank, 0 or 1.
2. **"Exact reduction" of `NamesC` to product and power** (item 4 of the docstring of `NamesBridge`): only one direction is proved, `HasNameMulPow → NamesC`. The same holds for `NamesA`.
3. **"Direct bridges" from `CompareC`, `CompareA`** (item 2, three theorems): the hypotheses are the statements that Gemini itself reports as refuted (row 17, not checked by us). If that report is right, the three theorems say nothing.
4. My own note `explore-1/C.md` called item 1 "unlocked" by Gemini. That was wrong: the ranks were available since 12 December.

## 1. `GeminiCrossRootFourRanked`

**Verdict: holds as stated; as the answer to an open question it is not new.**

- `short_prefix_rank_le_one`: P valid, every row except the last has at most 4 entries; then P has rank 0 or 1. The finer form gives 1 exactly in the case `.successor`. No further hypothesis. The rank is Qi's relation `HasRankRaw`; for a limit tape it is the supremum of the ranks of the calls, so a limit tape can have rank 0.
- `fourRanked` is literally `Open.FourRanked`; `out4_rank_zero` gives rank 0 for the four tapes.
- Not empty: among the valid tapes with 3 rows all 7 are covered, with 4 rows 96 of 112. The bound 4 is needed: `(0,1,2)(0,1,2,3)(0,1,2,3,4)/2 (0,1,3,4,5)/2` has rows of length at most 5 and rank 4 (`five_fails`).
- **Own proof**, without the module: `rank_low` (the rank is 1 for a successor, otherwise 0) and `out4_zero`.
- **Tests** with `runRk`, 200 steps for 3 and 4 rows, 100 for 5 rows (limit tapes: calls 0, 1, 2): 3 rows: 7 of 7 as predicted. 4 rows: 78 of 96 as predicted, 18 without an answer in the budget. 5 rows, every 40th of 4032: 55 covered, 29 as predicted, 26 without an answer. No wrong value. For the four tapes themselves the run confirms calls 0 and 1 of two of them; the other two give no answer in 400 steps, so there only the proof speaks.

## 2. `GeminiCrossRootNamesBridge`

**Verdict on the equivalences: hold as stated.** `MainQuestion`, `NamesC`, `NamesA` are our definitions, unchanged. In own words (`main_twoTapes`, derived from the module):

> There is a program that names the rank of every valid tape of rank below H if and only if there is a program that takes two tapes and, if both are valid with ranks below H, halts and says which rank is larger.

Both programs are partial recursive. Nothing is asked of either for tapes that are not valid, without a rank, or of rank H or more; they may then run for ever or answer wrongly. The same holds with both tapes in `OrdC`, or both in `OrdA`; these classes contain the tapes of the chain cones, which the proof needs (checked: `names_iff_comparesOn` has this as a hypothesis, and it is proved for the three cases).

**Is it more than unfolding? Yes, but little.** From names to comparison: compare the names. From comparison to names: go through all names and compare the given tape with the tape of each name until the answer is "equal"; this ends, because every ordinal below H has a name (`named_iff`). That is a real argument by unbounded search and I found it nowhere in our files. It uses nothing about the given tape, so it brings neither side nearer; it gives no bound; and it uses only the answers "equal", against tapes of names.

**Tests for emptiness.** On `OrdK` both sides are true (`ordK_case`, from our `names_ordK`). Without "partial recursive" the right side is trivially true (`cmp_trivial`), as the left side is (`names_trivial`): the whole content is in "partial recursive", on both sides alike.

**Verdict on `namesC_of_mul_pow`: holds, but says less than "reduction".** Right words: *if* there are computable functions that give, from names of x and y, names of x·y and x^y, then `NamesC` holds. The hypothesis `HasNameMulPow` is open; `PlainArith` says of it "No program on names is claimed for product and power". It is not contradictory: without "computable" such functions exist (`laws_met`, from `height_mul`, `height_opow`). "Total" is no extra demand, since it is decidable whether an address is a name. The converse is not in the module. Our own programs for the hypothesis need a full table of epsilon numbers; this leads to row 13, and I stopped there.

The remaining theorems (`namesA_of_mul_pow_and_wideT`, `namesC_of_full_table`, `names_union_of_test`) were read; each is a correct implication with an open hypothesis, or with `Names` of both parts as hypothesis.

## Texts that can now be entered

- START-HERE, old: "Has this one a rank, and which?" New: "This one has rank 0 (`RawShortRanked.short_prefix_ranked` for the rank, `GeminiCrossRootFourRanked.out4_rank_zero` for the value)."
- EXPOSITION, section 7, old: "Has the tape with four rows in section 4 a rank, and which?" New: "The tape with four rows in section 4 has rank 0 [`out4_rank_zero`]." and `FourRanked` leaves the list of statements.
- ROADMAP, CROSS-ROOT row, addition: "`MainQuestion` holds if and only if a partial recursive function compares any two valid tapes with ranks below H (`mainQuestion_iff_comparesOn`)." With it the last column is exact only as: "a reduction showing that no program compares all valid tapes **of rank below H**"; that a comparison fails for other valid tapes would not refute `MainQuestion`.
- The texts on `CompareA`, `CompareC`, `BlocksAbove` and the other rows stay provisional.
