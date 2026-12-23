# The rank as worded in the exposition, in Lean

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-0505-claude-opus56-plain-rank`. Definitions and their agreement only; **CROSS-ROOT itself stays open.**

## `RoadCrossRootPlain`: section 1 of `cross-root/EXPOSITION.md`, line by line
`Valid`, `rename`, `copyRow`, `copy`, `met`, `complete`, `completeAll`, `expand`, `rule` (number of the first rule that applies), `PlainRank` (the five rules), `call`. Only `List`, `Option` and `Ordinal` functions are used, none of `Raw`.
`met` has a condition `y < x` that the text does not have; it makes the recursion end. On valid tapes it always holds (`met_valid`).

## `RoadCrossRootPlainRank`: agreement [Lean]
- **`valid_iff`** : `Valid P ↔ RawBLPWellFormed.Valid P`, for all tapes.
- **`copy_eq`** : `copy P = Raw.copied P` for valid P with more than two rows. With two rows the library answers `none` and the words of the text give a tape; rule 1 comes first, so this never matters.
- **`complete_eq`** : `complete P i = Raw.fullcomp P i` for valid P and a row i of odd length > 3. **`completeAll_eq`** : `(copy P).map completeAll = Raw.M P` for valid P with more than two rows.
- **`rule_eq`** : the number of the rule corresponds to `Raw.case P`, for valid P.
- **`call_eq`** : `call P i = rawStep P i` for valid P and every i.
- **`plainRank_iff`** : `PlainRank P x ↔ HasRankRaw P x` for valid P and every x.
- **`invalid_differs`** : `(0,1,2)(0,1,2,3)(0,1,2,4,5)` with step 1 in the last row is not valid; `PlainRank` gives 1, `HasRankRaw` gives 0. The library does not copy a row with an entry greater than b; on valid tapes no such entry occurs.

## Changes of the text
The definitions were written from the text and agreed at once; no rule was wrong. Two places were not exact:
1. The rules were stated without "P valid". Without it the statement is false (`invalid_differs`). Added.
2. Rule 5 said "every row of odd length". Meant are the rows of the copy; rows inserted on the way are not completed. Now stated.

Also added: citations in section 1; in section 4 `ordK_ranks`, `canon_all`, `OrdC`; at the end of section 2 a paragraph on the constant C, from the definitions in `Alexander313/Carlson/{Semantics,Patterns,Core}.lean`.

## Not covered
- That the words and the Lean lines say the same is for the reader to judge; it cannot be proved.
- Invalid tapes beyond the one example. Section 1 on sums, pointers, "stable" and "isolated" is not repeated in `Plain`.
- The paragraph on C was compared with the definitions by reading. That these are the definitions of Carlson's paper was not checked against the paper.
- The guide `cross-root/README.md` does not list the two modules yet: another agent has uncommitted changes in it.

## Checks
`build.sh`: 3381 jobs, EXIT 0 (`scratch/build-summary.log`). Audit of the compiled modules: 9 theorems, each with propext, Classical.choice, Quot.sound only (`scratch/Audit.lean`, `scratch/audit.log`).
Before the proof (`scratch/Diff.lean`, computation): no difference at calls 0 and 1 on 4144 valid tapes with four and five rows.
