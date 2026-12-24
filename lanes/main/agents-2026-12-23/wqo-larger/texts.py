#!/usr/bin/env python3
"""Old and new page texts of wqo-larger. texts.py: checks that each old text occurs exactly once. texts.py --apply: writes the pages, for the main thread only."""
import pathlib, sys
R = pathlib.Path(__file__).resolve().parents[4]
RM, RD, BL = 'ROADMAP.md', 'ROADMAP-DETAILS.md', 'lanes/main/BLOCKED-OPUS56.md'
ST, EX = 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/EXPOSITION.md'
N = 'N:wqo-larger'
T, DONE = {}, []
T['18'] = [
(BL, "checked and filed, N:integrate-gemini-2). Open: such an order on all valid tapes |",
     f"checked and filed, N:integrate-gemini-2), and on the larger classes `OrdB` and `OrdE` (`covE_wqo`, `covE_rank`, our own, no second reader, {N}). Open: such an order on all valid tapes |"),
(BL, "| 18 | F | running since 15:57 |", f"| 18 | F | no stop; yes, on `OrdB` and `OrdE`, without hypotheses [Lean, {N}]; not proved `Computable` |"),
(ST, "beyond the class `OrdA` (on `OrdA`: `covA_wqo`,", f"beyond the class `OrdE` (on `OrdE`, which contains `OrdB`: `covE_wqo`, `covE_rank`, with a general condition for further operations, `WqoE.Mon` [Lean, {N}, no second reader yet]; on `OrdA`: `covA_wqo`,"),
(EX, "Whether there, too, tapes of equal rank cover each other is not stated.",
     f"Whether there, too, tapes of equal rank cover each other is not stated. Such a relation exists on two larger classes, `OrdB` and `OrdE`, too [`covE_rank`, `covE_wqo`, no second reader yet]: a word of steps after a block is compared as in Higman's lemma."),
(RM, "a WQO monotone for the rank beyond the class `OrdA`;", "a WQO monotone for the rank beyond the class `OrdE`;"),
(RD, "monotone for the rank beyond the class `OrdA` (`covA_wqo`,", f"monotone for the rank beyond the class `OrdE` (`covE_wqo`, `covE_rank`, {N}, no second reader yet; on `OrdA` `covA_wqo`,"),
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
