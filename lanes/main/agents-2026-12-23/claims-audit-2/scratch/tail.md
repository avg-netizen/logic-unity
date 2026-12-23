## (e) Smaller points

- Numbers checked in the kernel (`scratch/Lens.lean`, exit 0): `selfT 0` 15 rows, `epsT` and `innT` 18, `stem ++ redundant` 13, `stem ++ zetaStep` 10, `T4` 4, `mixT` 46, `letT` 54.
  139 rows of `holeT` and 65 rows of the `canonG` example are in the library (`hole_len`, `outer_scan`).
- NOTE of `transient-chains`: "calls to the empty tape" should read "calls to `base`, the two-row tape of rank 0"; `base` has two rows.
- `redundant_fit`, `red_tree`, `tape_form`, `composite_named`, `products_named` give existence, not a program. The row says so for the last two and claims no program for the others.
- `GapT`, the test in `OrdK`, is not shown equal to `GapAssembly` (the NOTE of `joint-ordz` says so; the row says "all assembled terms", which is right as an inclusion, `gap_in`).
- Some paragraphs carry a time later than their commit (01:06, 01:15, 01:32, 01:36 and 01:40, committed 01:04, 01:14, 01:28, 01:35 and 01:34).

## (f) Not checked

- Proofs were not read; the compiled modules and the axiom lists stand for them. I read the statements, and the definitions where the wording depends on them.
- Measurements, interpreter runs and Python experiments ([computation]) were not repeated. [hand] and [conj] statements were not judged.
- Of the notes I checked the claims that the row repeats, and read the other cited statements without giving each a verdict. Gemini's and Dot's modules in the inbox were not checked; for
  `GeminiCrossRootAllPlain` I only compared its main statement with the one sentence in the row, which it supports.
- The paragraphs of 22 December were checked by the first audit and were read here only for sentences that are out of date.
- `lanes/main/BLOCKED-OPUS56.md` lists targets such as a decision of `RestK` and blocks for the epsilon numbers above C. Only the committed statements about them were read.
