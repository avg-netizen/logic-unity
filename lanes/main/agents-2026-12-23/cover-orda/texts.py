# texts.py [--apply]: page texts of cover-orda. Without --apply only a check that each old text occurs exactly once; --apply is for the main thread.
import sys
from pathlib import Path
R = Path(__file__).resolve().parents[4]
T = [
('lanes/main/weak-base/EXPOSITION.md', "It is not shown that so much is needed.",
 "It is not shown that so much is needed. A covering is also known for a larger class of tapes, `OrdA`, which contains all tapes reached by calls from the bases of the chain. The principle for it says more: on those tapes the covering is a linear order, and their ranks are all ordinals below an ordinal H > ϑ(Ω^ω) [`long_chain`, `bad_iff`, `svo_lt` in `RoadWeakBaseOrdACov.lean`, no second reader yet]. So it contains a well-order of type at least H, which ACA₀ does not prove from the principle for recognized tapes *(by hand, from two facts quoted from memory)*. It is not written here as a sentence of the language of RCA₀."),
('ROADMAP-DETAILS.md', "- *The case that covering needs.* RCA₀ derives",
 "- *The case that covering needs* (recognized tapes; the covering on `OrdA`, `covA_wqo`, is no such case: it contains a chain of type H, `long_chain`, `no_exact_map` [Lean, no second reader yet; strength by hand: N:cover-orda]). RCA₀ derives"),
]
bad = 0
for f, a, b in T:
    s = (R/f).read_text(); n = s.count(a); bad += n != 1
    print(n, f, a[:60])
if '--apply' in sys.argv and not bad:
    for f, a, b in T:
        p = R/f; p.write_text(p.read_text().replace(a, b))
sys.exit(bad)
