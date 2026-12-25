#!/usr/bin/env python3
"""Page text of integrate-old (one new paragraph in PROVISIONAL-GEMINI.md).
texts.py          : checks that the old text occurs exactly once (nothing written)
texts.py --show   : prints the new text
texts.py --apply  : writes the page. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
P = R/'lanes/main/PROVISIONAL-GEMINI.md'
OLD = "## 3. Drafted texts that wait\n"
NEW = """**Three old deliveries of 16 December, filed on 24 December (N:integrate-old).** They did not compile; small repairs in proofs, no statement changed; standard axioms. No target uses them and no page cites them. For all three the summary in the header says more than the file holds; the filed copies say so. Only the lists of theorems were compared, nobody has read them as a second reader.

| Module | What is there | What the summary claims and the file does not have |
|---|---|---|
| `TransfiniteVeblenFundSys` | arithmetic on the codes below the large Veblen ordinal; for every good limit code a computable, strictly increasing sequence of codes with supremum its value | the Bachmann property and the `FundSys` instance |
| `Wilken2026FundSeq` | `fseq` after Wilken (2026), its values at sums, theta terms and five examples; statements on the Bachmann property, regularity and the Hardy hierarchy for abstract systems | that `fseq` is such a system |
| `HardyVisibilitySVO` | a `FundSys` with the Bachmann property up to the small Veblen ordinal; validity of the `InF5` tapes | domination, surjectivity, and Hardy visibility up to that ordinal |

"""
if __name__ == '__main__':
    s = P.read_text(); c = s.count(OLD); print('old text occurs', c, 'time(s);', 'already applied' if NEW in s else 'not yet applied')
    if '--show' in sys.argv: print(NEW)
    if '--apply' in sys.argv:
        if c != 1 or NEW in s: sys.exit('nothing written')
        P.write_text(s.replace(OLD, NEW + OLD)); print('written', P)
