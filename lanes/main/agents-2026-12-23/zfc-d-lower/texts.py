#!/usr/bin/env python3
"""Old and new page texts of zfc-d-lower.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, PG, BL = 'lanes/main/OPEN-TARGETS.md', 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md'
GN = 'lanes/main/agents-2026-12-23/integrate-gemini-9/NOTE.md'
N = 'N:zfc-d-lower'
T = {}
T['targets'] = [
(OT, "the encoding used here cannot give one [hand], because it never adds matrix rows.",
     f"the encoding used here cannot give one [hand], because it never adds matrix rows. For unprovability the height of the tree of calls is enough in place of the rank ({N}). Z₃ in place of Z₂: open, and harder, since it would give a single tape of height above the ordinal of Z₂ ({N}, by hand, with order types from an outside Lean project that was only read)."),
(OT, "The method stops at D.",
     f"The method stops at D. It gives upper bounds only: a covered tape has rank at most the height of its diagram (`rank_le_height` [Lean here, from `Facts D`]), and D and all tapes reached from it by calls have ranks below the height of the diagram D[2] ({N}). By an outside Lean project, read and not built, that height is the ordinal of Π²₁-CA₀, while the diagrams below D have the order type |Z₃|. So a rank of D does not give the well-order of these diagrams."),
]
T['gemini'] = [
(PG, "; `GeminiTrackAInvPullback` (rows 20, 28: 32 classes of words excluded from `Inv 0`, `Inv 1`, `Inv 2`, among them W 34, 98, 112, 114, 124 from `Inv 0`; memo done, statements compared, but **not verified by us**: our run was stopped at 16 GB).",
     f". The second one, `GeminiTrackAInvPullback` (rows 20, 28: further classes of words excluded from `Inv 0`, `Inv 1`, `Inv 2`, among them W 34, 98, 112, 114, 124 from `Inv 0`), was verified on the T14 and filed ({N}, section 6); it needs 11 to 14 GB with one thread."),
(PG, "**Two files of 25 December that are not in `lean/`** (copies in", "**One file of 25 December that is not in `lean/`, and one filed later** (copies in"),
(BL, "Gemini reports 32 more classes of words excluded (`GeminiTrackAInvPullback`); not verified here, it needs more than 16 GB |",
     f"More classes of words are excluded in `GeminiTrackAInvPullback` (checked and filed, {N}) |"),
(GN, "* **`GeminiTrackAInvPullback` is not verified here and not filed.**",
     f"* *Added later on 25 December: verified on the T14 and filed, {N}, section 6.* **`GeminiTrackAInvPullback` is not verified here and not filed.**"),
]
LOGTEXT = f"""**zfc-d-lower** (25 December 2026, Claude, Opus 5.6; lane C) [Lean here from `Facts D`; the parts on Z₂ and Z₃ by hand, on an outside Lean project that was read, not built]. Does a rank of D = S(2,3,4,5)(2,3,4,5,6)(4,5,6,7) give a lower bound by the ordinal of Z₃? No. The iBLP diagrams below D have that order type, but the covering bounds tapes from above: a covered tape has rank and height of calls at most the height of its diagram (`RoadIblpHeight`), and D and all tapes reached from it by calls have ranks below the height of D[2], which is the ordinal of Π²₁-CA₀. Z₃ with all true arithmetical sentences proves that D has a rank, and not that the diagrams below D are well-ordered. Whether Z₃ proves that all tapes have ranks stays open; a no by large heights would need a single tape of height above the ordinal of Z₂. Also filed: Gemini's `GeminiTrackAInvPullback`, built and replayed on the T14."""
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
