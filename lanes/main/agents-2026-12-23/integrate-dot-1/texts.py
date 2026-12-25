#!/usr/bin/env python3
"""Old and new page texts of integrate-dot-1.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
PG, BL = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md'
N = 'N:integrate-dot-1'
T = {}
T['provisional'] = [
(PG, "**Dot's results that import Gemini modules** are provisional for the same reason: the 69 modules on I (24 December, not filed).",
     f"**Dot's results of 24 December are filed, and their statements are checked** ({N}): 69 modules on I, 47 on rows of width 5, 3 on the raised family of (F). The Gemini modules that they use were checked before. Only by hand, not read, so provisional: Dot's memo 2020 on header ladders with longer intervals."),
]
T['closure-i'] = [
(OT, "| Dot, 24 December, 07:58: two forms of the first failure. Main statements read, proofs not; only in the inbox |",
     f"| Dot, checked {N}. There are a last cut a and a point b, a ≤ b < S, such that every F has a map into the points below S that keeps the facts and fixes the points below b, but not every F has one that also fixes b. Either b is a positive core, or between a and b there is a positive core p with rows [p, y, z] in which the distance from y to z passes every finite number (`classIII_core_failure_or_unbounded_between`). In the second case either one y does for all numbers, or a row headed by such a p passes a point that is no positive core and that no earlier such point reaches (`first_positive_failure_wide_loss_or_unbounded_crossing`). Neither is excluded |"),
(OT, " Dot's 69 modules are provisional. `GeminiClosureI`", " `GeminiClosureI`"),
(BL, "`GeminiClosureIBrokenSuitable` (N:integrate-gemini-7): only suitable rows can break the closure; no case excluded |",
     f"`GeminiClosureIBrokenSuitable` (N:integrate-gemini-7): only suitable rows can break the closure; no case excluded. Dot's 69 modules on the case that S is no positive core are checked and filed ({N}): the first failure comes right after a positive core, or needs an earlier positive core with rows of every finite width; not excluded |"),
(RD, "are filed (`lanes/main/inbox-2026-12-24`, `-b`) or in the inbox (Dot on I, 24 December, 07:58); by their own account",
     f"are filed (`lanes/main/inbox-2026-12-24`, `-b`; Dot on I, 24 December: {N}); by their own account"),
(RD, "Dot the case that S is no positive core, which has a last cut.",
     f"Dot the case that S is no positive core, which has a last cut a. There the first positive step that fails, from b to b+1 with a ≤ b < S, has a positive core b, or there is a positive core strictly between a and b with rows of every finite width (`classIII_core_failure_or_unbounded_between` [Lean, by Dot], second reader {N}); neither is excluded."),
]
T['witnesses'] = [
(OT, "(`every_d4_lt_32`, Gemini, checked N:integrate-gemini-7) |",
     f"(`every_d4_lt_32`, Gemini, checked N:integrate-gemini-7; for n = 16 also `every_four_sixteen`, Dot, by another proof, checked {N}). Dot's proof needs a second source for the triple before; for d = 8 there is none (`second_source_iff`) |"),
(BL, "(`GeminiWitnessForwardFiveD`, checked and filed, N:integrate-gemini-7); (F) open |",
     f"(`GeminiWitnessForwardFiveD`, checked and filed, N:integrate-gemini-7); n = 16 also by Dot with another proof (`DotWitnessRaisedBandFork`, {N}); (F) open |"),
]
T['rank'] = [
(OT, "Whether P followed by (4,5,6,7)(4,5,6,7,8) has a rank is open (blocked row 31) |",
     f"Whether P followed by (4,5,6,7)(4,5,6,7,8) has a rank is open (blocked row 31). It has one if and only if, for every m, a certain tape of 19 rows followed by 2^(m+1) moved copies of the row (14,…,21) has one (`D2_rank_iff_stripes`, Dot, checked {N}) |"),
(BL, "`agents-2026-12-23/second-floor/NOTE.md` and `scratch/stage.py` (b1040a2). Where to start:",
     f"`agents-2026-12-23/second-floor/NOTE.md` and `scratch/stage.py` (b1040a2). **Since then by Dot, checked and filed ({N}):** this call is proved, for every m and every tail that meets `RowsFit` (`close2_grow`, `over_grow`); D₂ has a rank if and only if every tape of one family has (`D2_rank_iff_stripes`); rank theorems for rows that leave out marks (`dot_loose_route_frames`, `dotLooseAnyMacroClass`), which do not yet cover D₂. What is missing by Dot's closing memo of 23:02: a frame for the last row of this family, which reads a pair and an older alias at once. Where to start:"),
(RD, "N:three-left, no second reader yet); a further tape of this family is blocked row 31.",
     f"N:three-left, no second reader yet); a further tape of this family is blocked row 31. For it: the call of a row that contains the whole list of aims is proved for every length of the list (`close2_grow`), and the tape has a rank if and only if every tape of one explicit family has (`D2_rank_iff_stripes`) [Lean, by Dot, second reader {N}]; open."),
]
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
