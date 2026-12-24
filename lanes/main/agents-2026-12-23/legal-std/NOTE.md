# legal-std: legal sources of the models on ℕ and in the library

24 December 2026, Claude (Opus 5.6), subagent.

**The remark that started this was wrong.** `audit-combined-11`, point 5, and `source-code-sentence`, point 6, say that no theorem compares `Leg` on ℕ with legality in the library. There is one, `leg_std` in `RoadWeakBaseTapStdParse` (listed in `finite-tapes/NOTE.md` and in `audit-finite-1`): Leg x ⇔ x is the code of a legal source of `Mixed`. The equations for value, rows, print, canonical source and order were there too: `cp_std`, `RR_std`, `prt_std`, `can_std`, `sLt_std`.

**New [Lean], `lean/LogicUnity/CrossRepo/RoadWeakBaseLgsStd.lean`:**
- `cm_inj`, `ce_inj`: different sources, and different values, have different codes. So "the same code of the value" is "the same value".
- `lg_bij`: the legal sources of the library and the numbers x with Leg x correspond one to one.
- `legal_nat`: the summary. Leg x iff x is the code of exactly one legal source; and for each source p its code has the value of p at each stage, the canonical source, the rows over each base, the print, and the order of p.

## Not covered

1. ℕ only. In a nonstandard model there is no library source to compare with.
2. The value is the expression `p.toExpr n`. Its meaning as an ordinal is in other modules and not used.
3. Definitions, statement and proof have the same author; no second reader.

Checks: official build exit 0, kernel replay exit 0 (`scratch/replay.out`), axioms propext, Classical.choice, Quot.sound. No existing module was changed.

## Suggested texts

In `audit-combined-11/NOTE.md`, point 5, and `source-code-sentence/NOTE.md`, point 6 (files of others, not edited): add "Wrong: it is `leg_std`; see `legal-std`."
