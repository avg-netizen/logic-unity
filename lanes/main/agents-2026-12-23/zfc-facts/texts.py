#!/usr/bin/env python3
"""Old and new page texts of zfc-facts.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, ZR = 'lanes/main/OPEN-TARGETS.md', 'lanes/main/agents-2026-12-23/zfc-review/NOTE.md'
N = 'N:zfc-facts'
T = {}
T['targets'] = [
(OT, "(25 December 2026, N:zfc-iblp), provisional [hand, on outside Lean; second reader missing].** D = ",
     f"(25 December 2026, N:zfc-iblp, {N}) [Lean, but only in a private copy: it needs the outside iBLP file, changed by us, which is not in this repository; no second reader].** D = "),
(OT, "37 of the at most 393 open five-row tapes are of this kind [computed].",
     "37 of the at most 393 open five-row tapes are of this kind [ranks: Lean, same place; that they were on the list: computed]."),
(OT, "The facts are hypotheses, not yet connected in Lean with the outside file; the 37 tapes are computed only.",
     f"In this repository the facts stay a hypothesis, also for the 37 tapes (`RoadIblpFive.five_ranked`). In the private copy they are proved (`facts_D`), and D, all it reaches and the 37 tapes have ranks without hypothesis. Five of the six facts follow from the published outside file; (W) needs the changed copy ({N}, section 2)."),
]
T['review'] = [
(ZR, "now have ranks by `../zfc-iblp/NOTE.md` [hand, on outside Lean, second reader missing].",
     "now have ranks by `../zfc-iblp/NOTE.md` and `../zfc-facts/NOTE.md` [Lean, but only in a private copy with the changed outside file; no second reader]."),
]
LOGTEXT = f"""**zfc-facts** (25 December 2026, Claude, Opus 5.6; lane C) [Lean, part of it only in a private copy; no second reader]. The outside facts for D = S(2,3,4,5)(2,3,4,5,6)(4,5,6,7), until now the hypothesis `Facts D`, are proved in Lean in a private folder on the T14 (`IblpLink.facts_D`). So there D, every tape reached from it by calls and cuts, and 37 five-row tapes without an earlier theorem have ranks, with standard axioms and no hypothesis. In this repository the same theorems keep the hypothesis `Facts D`, because the outside file has no licence. Five of the six facts follow from the published file; the sixth, (W), only from our changed copy. New here: `RoadIblpFive` (the 37 tapes, cuts); the condition `Slim` is dropped, which reaches no further tape (`covered_not_long`)."""
if __name__ == '__main__':
    a = sys.argv[1:]; ap, sh = '--apply' in a, '--show' in a; ks = [x for x in a if not x.startswith('--')] or list(T)
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
            if sh: print(f'--- {k} {f}\n- {o}\n+ {n}\n')
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
