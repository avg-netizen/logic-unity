#!/usr/bin/env python3
"""Old and new page texts of integrate-gemini-6.
texts.py          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --apply  : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
ST, EX = 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/EXPOSITION.md'
PG, BL, S3 = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/stage-3/EXPOSITION.md'
N = 'N:integrate-gemini-6'
T = {}
DONE = []  # entered by the main thread
T['drafts'] = [
(PG, "**Unfinished drafts of Gemini, 24 December** (claims still CLAIMED at 17:05 and no memo; not read, not filed, listed by title and status so that somebody can take them up; N:integrate-gemini-5).",
     f"**Unfinished drafts of Gemini, 24 December. The run is over (17:25), so these five are cut off for good** (claims still CLAIMED, no memo; not filed; only the header was compared with the list of theorems, {N}). Somebody else can take them up."),
(PG, "146 lines, does not compile (8 errors) |", "146 lines, does not compile (8 errors, the first in line 50: unknown name `Gen.Desc`) |"),
(PG, "2301 lines, does not compile: one error, an unsolved goal in line 2289 near the end |",
     "2301 lines, does not compile: one error, an unsolved goal in line 2289. **Not nearly finished:** neither `LiftOrd` nor the four `Red5` laws are stated as theorems; the file has lemmas for them |"),
(PG, "3982 lines, does not compile: two timeouts, lines 3561 and 3882, with the usual limit |",
     "3982 lines, does not compile: two timeouts, lines 3561 and 3882, with the usual limit. **Only one direction is there** (a copy gives a solution); that a solution gives a copy, and with it all consequences named in the header, is missing |"),
(PG, "5267 lines, does not compile (70 errors) |", "5267 lines, does not compile (70 errors, the first in line 815: unknown name `Primrec.nat_bit0.comp`) |"),
(PG, "3216 lines, does not compile (103 errors) |", "3216 lines, does not compile (more than 100 errors, the first in line 1272: recursion depth) |"),
]
T['21'] = [
(BL, "Open: two movers (a draft by Gemini lies in the inbox, not read);", f"Open: two movers (an unfinished draft by Gemini lies in the inbox; it has one of the two directions, does not compile, {N});"),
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
