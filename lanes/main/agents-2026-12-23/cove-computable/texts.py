#!/usr/bin/env python3
"""Old and new page texts of cove-computable.
texts.py          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --apply  : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
ST, EX = 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/EXPOSITION.md'
PG, BL, S3 = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/stage-3/EXPOSITION.md'
N = 'N:cove-computable'
T = {}
DONE = []  # entered by the main thread
T['18'] = [
(BL, "and on the larger classes `OrdB` and `OrdE` (`covE_wqo`, `covE_rank`, our own, no second reader, N:wqo-larger). Open: such an order on all valid tapes |",
     f"and on the larger classes `OrdB` and `OrdE` (`covE_wqo`, `covE_rank`, our own, no second reader, N:wqo-larger). Both orders are partial recursive and halt on every pair of the class (`covA_partrec`, `covE_partrec`); they agree on all pairs in `OrdA` read with budget 3, all blocks among them (`agree`, `agree_blocks`; our own, no second reader, {N}). Open: such an order on all valid tapes; whether the two agree on all of `OrdA` |"),
(BL, "| the order on `OrdE`: is it `Computable`, and does it agree with the order on `OrdA` (`cove-computable`) | 18 | F | running since 16:22 |",
     f"| the order on `OrdE`: is it `Computable`, and does it agree with the order on `OrdA` (`cove-computable`) | 18 | F | no stop; yes, partial recursive and halting on `OrdE` (`covE_partrec`); it agrees with `covA` on a part of `OrdA` with all blocks (`agree`), on all of `OrdA` not proved, no difference found ({N}) |"),
(PG, "The 'two-sided obstruction' in the header has no theorem in the file; all valid tapes: open |",
     f"The 'two-sided obstruction' in the header has no theorem in the file; its test `covAF` with one budget for both tapes does not give the answer of `covA` (`fuel_matters`, N:cover-orda), the test `covAL` does ({N}); all valid tapes: open |"),
(EX, "in every infinite sequence of tapes of the class some tape is related to a later one [`covA_rank`, `covA_wqo`, by Gemini, second reader N:integrate-gemini-2; `covE_rank`, `covE_wqo`].",
     f"in every infinite sequence of tapes of the class some tape is related to a later one [`covA_rank`, `covA_wqo`, by Gemini, second reader N:integrate-gemini-2; `covE_rank`, `covE_wqo`]. Each tape is read with the least budget that gives a term; with one budget for both tapes the answer can change [`budget_mattersE`]. On `OrdA` the two orders agree for all blocks and for all tapes that are read as early as these [`agree_blocks`, `agree`]; whether they agree on all of `OrdA` is not known."),
(RD, "(`covE_wqo`, `covE_rank`, N:wqo-larger, no second reader yet;", f"(`covE_wqo`, `covE_rank`, N:wqo-larger, computed by a partial recursive function, `covE_partrec`, {N}, no second reader yet;"),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; ks = [x for x in a if x != '--apply'] or [k for k in T if k not in DONE]
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
