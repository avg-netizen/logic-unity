# Second review of `cross-root/EXPOSITION.md` (23 December 2026)

First reading without the appendices: `FIRST-READING.md`. Then every table cell, containment and formula of sections 4, 5 and B.5, and the 17 older citations, were read against the Lean statements. No Lean module was changed.

## Corrected statements
- **Section 2, rank of a composite.** The text gave G(o + c) without a condition. `Plain.row_rank` with `Plain.row_isSome` needs, without a closing row, a word whose last part carries the jump and an amount c without a summand 1. The text now assumes a limit c and sends the reader to appendix B.6. The block of ε₂ was explained as a composite; the program reads it as a leaf. The example for composites is now S_1(C, C, ω).
- **`OrdW`** (sections 4 and 7): its programs run since `RoadCrossRootWqoY*` (`rdF_eq`). `OrdA` is added.
- **Section 5, natural sum**: it merges the two lists of parts (`ord_nsum`); "adding the lists" was not exact.
- **Introduction**: the names about Carlson's patterns are declared in `Alexander313.Carlson`, not in `lean/LogicUnity/`. Now said in B.10.
- **B.5**: the computed block for P = Q = C has 28 rows as a block and 31 as a tape. **B.7**: "well-formed" added.

## Table and containments
Every containment has a theorem. `TreeIn.ordZ` (recursive class in `OrdZ`) was not cited. For `OrdK` and `OrdC` closure rests on `height_add`, `height_mul`, `height_opow`, and the program for sums on `sumK_spec`; these were not cited either. Appendix D now has a table with the theorem for each cell.
Without a theorem of their own: the "no" of the recursive class under closure (it follows from `Desc.rank_eps`), and all entries that say that a program or a proof is missing.

## Examples
All tapes printed in the text were run again with `tape.sh` (`scratch/ex.py`, `ex2.py`; output `batch.log`). None differed. `scratch/plain.py` implements the definitions of section 1 from the text alone and agrees on them. The outputs for the zeta tape of appendix E need a rule that `tape.sh` does not have; there the printed name was compared with the theorem `zetaStep_is`.

## Rewritten
Introduction (what is proved, what is not), descriptions and trees in section 2, exponents in section 3, names, table and containments in section 4, section 5 with a paragraph and a table on how long a tape runs, sections 6 and 7. Main text without tables, examples and citations: 4547 words before, 4655 after, with the new paragraph on runs. `scratch/count.py` counts, and compares the citations with those of commit e5058ff: none lost, 31 added.

## Still hard to read
- Section 1, copying and completing: exact, but only an example makes them clear; appendix A has one.
- Section 2: "attained" stays a condition on terms whose reason is visible only in B.7.
- Section 4: `OrdC` and `OrdW` are described in the main text only roughly; the conditions for wider trees are named, not listed, also in appendix D (`Bl.ex` has them).
- Section 6 needs appendix E.
